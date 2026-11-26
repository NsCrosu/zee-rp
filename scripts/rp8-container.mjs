// Axure RP 8 只读容器解包器：纯 Node 解析 ZIP 归档与 4096 字节链式分页 .rppkg。
//
// RP 8 的文件结构与 RP 9/11（0xAC 0xEF + LZ4 manifest + gzip 流）不同：
//   - 外层是标准 ZIP，包含 8.x.version、document.settings，以及按类型分目录存放的 .rppkg
//   - 每个 .rppkg 按 4096 字节分页：每页前 4B 页头 + 4084B 载荷 + 8B 页尾 (status, val)
//     · status === 1：后续还有页，val 是下一页号
//     · status === 2：当前流的末页，val 是本页有效字节数
//   - Page 0 是 item-infos 目录记录（本身就是 0xC351 格式），Page/Master 的 .rppkg 里还嵌套子分页容器
//     （页面本身与下属全部 PanelState 各自占一个子容器，内含 package / thumbnail / widgetinfo）
//   - 解出来的单条二进制记录与 RP 9/11 使用同一套 0xC351 + 字符串表 + tag payload 编码，可直接交给 parseRecord/parsePayload。
import { inflateRawSync } from 'node:zlib';

const RP8_PAGE_SIZE = 4096;
const RP8_PAGE_PAYLOAD = RP8_PAGE_SIZE - 12; // 4B 页头 + 8B 页尾
const ZIP_LOCAL_SIG = 0x04034b50;
const ZIP_CD_SIG = 0x02014b50;
const ZIP_EOCD_SIG = 0x06054b50;
const RECORD_MAGIC = 0xc351;

// 把标准 32 位十六进制 GUID 翻成 .NET Guid.ToByteArray() 字节序（与记录内 0x1e GUID 表、rp-read 的 manifest key 对齐）。
export function guidToNetKey(hex) {
  if (typeof hex !== 'string' || !/^[0-9a-f]{32}$/i.test(hex)) return null;
  const b = Buffer.from(hex, 'hex');
  return Buffer.concat([b.subarray(0, 4).reverse(), b.subarray(4, 6).reverse(), b.subarray(6, 8).reverse(), b.subarray(8)]).toString('hex');
}

function findEocd(buf) {
  if (!buf || buf.length < 22) return -1;
  const minOffset = Math.max(0, buf.length - 65557);
  for (let i = buf.length - 22; i >= minOffset; i--) {
    if (buf.readUInt32LE(i) === ZIP_EOCD_SIG && i + 22 + buf.readUInt16LE(i + 20) === buf.length) return i;
  }
  return -1;
}

function readZip64Extra(buf, extraStart, extraLen, compSize, uncompSize, localOffset) {
  let p = extraStart;
  const end = extraStart + extraLen;
  while (p + 4 <= end) {
    const headerId = buf.readUInt16LE(p);
    const dataSize = buf.readUInt16LE(p + 2);
    p += 4;
    if (p + dataSize > end) break;
    if (headerId === 0x0001) {
      let q = p;
      if (uncompSize === 0xffffffff && q + 8 <= p + dataSize) { uncompSize = Number(buf.readBigUInt64LE(q)); q += 8; }
      if (compSize === 0xffffffff && q + 8 <= p + dataSize) { compSize = Number(buf.readBigUInt64LE(q)); q += 8; }
      if (localOffset === 0xffffffff && q + 8 <= p + dataSize) { localOffset = Number(buf.readBigUInt64LE(q)); q += 8; }
      break;
    }
    p += dataSize;
  }
  return { compSize, uncompSize, localOffset };
}

export function parseZipDirectory(buf) {
  const eocd = findEocd(buf);
  if (eocd < 0) throw new Error('Not a valid ZIP archive: EOCD not found');
  const entryCount = buf.readUInt16LE(eocd + 10);
  const cdOffset = buf.readUInt32LE(eocd + 16);
  const entries = [];
  let p = cdOffset;
  for (let i = 0; i < entryCount; i++) {
    if (p + 46 > buf.length || buf.readUInt32LE(p) !== ZIP_CD_SIG) throw new Error(`Invalid ZIP central directory entry at ${p}`);
    const method = buf.readUInt16LE(p + 10);
    let compSize = buf.readUInt32LE(p + 20);
    let uncompSize = buf.readUInt32LE(p + 24);
    const nameLen = buf.readUInt16LE(p + 28);
    const extraLen = buf.readUInt16LE(p + 30);
    const commentLen = buf.readUInt16LE(p + 32);
    let localOffset = buf.readUInt32LE(p + 42);
    const name = buf.toString('utf8', p + 46, p + 46 + nameLen);
    if (compSize === 0xffffffff || uncompSize === 0xffffffff || localOffset === 0xffffffff) {
      ({ compSize, uncompSize, localOffset } = readZip64Extra(buf, p + 46 + nameLen, extraLen, compSize, uncompSize, localOffset));
    }
    p += 46 + nameLen + extraLen + commentLen;
    entries.push({ name, method, compSize, uncompSize, localOffset });
  }
  return entries;
}

export function inflateZipEntry(buf, entry) {
  const off = entry.localOffset;
  if (off + 30 > buf.length || buf.readUInt32LE(off) !== ZIP_LOCAL_SIG) {
    throw new Error(`Invalid ZIP local file header for ${entry.name}`);
  }
  const nameLen = buf.readUInt16LE(off + 26);
  const extraLen = buf.readUInt16LE(off + 28);
  const dataStart = off + 30 + nameLen + extraLen;
  const dataEnd = dataStart + entry.compSize;
  if (dataEnd > buf.length) throw new Error(`Truncated ZIP entry data for ${entry.name}`);
  const compressed = buf.subarray(dataStart, dataEnd);
  let data;
  if (entry.method === 0) data = compressed;
  else if (entry.method === 8) data = inflateRawSync(compressed);
  else throw new Error(`Unsupported ZIP compression method ${entry.method} for ${entry.name}`);
  if (data.length !== entry.uncompSize) throw new Error(`ZIP uncompressed size mismatch for ${entry.name}: ${data.length} != ${entry.uncompSize}`);
  return data;
}

// 仅扫描 ZIP 中央目录判断是不是 Axure RP 8，不解压大文件。
export function isRp8Zip(file) {
  if (!file || file.length < 22) return false;
  if (file[0] !== 0x50 || file[1] !== 0x4b || (file[2] !== 0x03 && file[2] !== 0x05)) return false;
  let entries;
  try { entries = parseZipDirectory(file); } catch { return false; }
  return entries.some(e => /^8\.\d+(?:\.\d+)*\.version$/i.test(e.name) || /^DesignDocument\/.+\.rppkg$/i.test(e.name));
}

export function readPagedStream(buf, firstPage, pageSize = RP8_PAGE_SIZE) {
  if (buf.length < pageSize || buf.length % pageSize !== 0) {
    throw new Error(`Invalid RP 8 paged store length: ${buf.length}`);
  }
  const pageCount = buf.length / pageSize;
  const chunks = [];
  const visited = new Set();
  let page = firstPage;
  while (true) {
    if (!Number.isInteger(page) || page < 0 || page >= pageCount) throw new Error(`RP 8 page index out of range: ${page}/${pageCount}`);
    if (visited.has(page)) throw new Error(`RP 8 paged stream cycle at page ${page}`);
    visited.add(page);
    const off = page * pageSize;
    const status = buf.readUInt32LE(off + pageSize - 8);
    const val = buf.readUInt32LE(off + pageSize - 4);
    if (status === 1) {
      chunks.push(buf.subarray(off + 4, off + pageSize - 8));
      page = val;
    } else if (status === 2) {
      if (val > RP8_PAGE_PAYLOAD) throw new Error(`RP 8 final page byte count out of range: ${val}`);
      chunks.push(buf.subarray(off + 4, off + 4 + val));
      break;
    } else {
      throw new Error(`Unexpected RP 8 page status ${status} at page ${page}`);
    }
  }
  return Buffer.concat(chunks);
}

const isBinaryRecord = buf => buf.length >= 32 && buf.readUInt32LE(20) === RECORD_MAGIC;
const isPagedContainer = buf => buf.length >= RP8_PAGE_SIZE && buf.length % RP8_PAGE_SIZE === 0 && buf.readUInt32LE(0) === 0 && buf.readUInt32LE(24) === RECORD_MAGIC;

// 解析 .rppkg 第 0 页的 item-infos 目录记录（独立解码，避免与 parse-payload 产生循环引用）。
function parseItemInfos(raw) {
  if (!isBinaryRecord(raw)) throw new Error('RP 8 directory page is not a 0xC351 record');
  const stringCount = raw.readUInt32LE(28);
  const strings = [];
  let p = 32;
  for (let i = 0; i < stringCount; i++) {
    const len = raw.readUInt32LE(p); p += 4;
    strings.push(raw.toString('utf8', p, p + len)); p += len;
  }
  const u32 = () => { const n = raw.readUInt32LE(p); p += 4; return n; };
  const readVal = () => {
    const tag = u32();
    switch (tag) {
      case 1: {
        const count = u32(), map = {};
        for (let i = 0; i < count; i++) { const k = readVal(); map[k] = readVal(); }
        return map;
      }
      case 2: {
        const count = u32(), items = [];
        for (let i = 0; i < count; i++) items.push(readVal());
        return items;
      }
      case 5: return u32();
      case 8: return strings[u32() - 1];
      case 0x19: return Boolean(raw[p++]);
      case 0x1a: case 0x1c: return null;
      case 0x1e: { const count = u32(); p += count * 16; return null; }
      default: throw new Error(`Unsupported tag 0x${tag.toString(16)} in RP 8 item-infos directory`);
    }
  };
  let rootMap = null;
  while (p < raw.length) {
    const v = readVal();
    if (v && typeof v === 'object' && !Array.isArray(v) && Array.isArray(v['item-infos'])) rootMap = v;
  }
  if (!rootMap) throw new Error('RP 8 directory page missing item-infos');
  return rootMap['item-infos'].map(item => ({
    name: item.name,
    id: item.id,
    firstPage: item['first-page'],
    length: item.Length,
  }));
}

function unpackNestedItem(buf, { zipEntry, guid, ownerGuid, ownerKey, isContainer, parseRecord }) {
  const items = parseItemInfos(readPagedStream(buf, 0));
  const key = guidToNetKey(guid);
  const path = ownerKey && key && ownerKey !== key ? `${ownerKey}/${key}` : (key ?? zipEntry);
  const parts = {};
  const records = [];
  for (const item of items) {
    parts[item.name] = item.firstPage;
    const stream = readPagedStream(buf, item.firstPage);
    if (isBinaryRecord(stream)) {
      const parsed = parseRecord(stream);
      records.push({
        raw: stream,
        ...parsed,
        rp8: {
          zipEntry,
          guid,
          key,
          ownerGuid,
          ownerKey,
          path,
          part: item.name,
          isPackageEntry: item.name === 'package',
          container: item.name === 'package' && isContainer,
          parts,
        },
      });
    } else if (isPagedContainer(stream)) {
      const childGuid = /^[0-9a-f]{32}$/i.test(item.name) ? item.name.toLowerCase() : guid;
      records.push(...unpackNestedItem(stream, { zipEntry, guid: childGuid, ownerGuid: guid, ownerKey: key, isContainer: false, parseRecord }));
    }
  }
  return records;
}

function unpackRppkg(buf, zipEntry, parseRecord) {
  const items = parseItemInfos(readPagedStream(buf, 0));
  const m = zipEntry.match(/([0-9a-f]{32})\.rppkg$/i);
  const ownerGuid = m ? m[1].toLowerCase() : null;
  const ownerKey = guidToNetKey(ownerGuid);
  const loaded = items.map(item => ({ item, stream: readPagedStream(buf, item.firstPage) }));
  const hasNestedContainers = loaded.some(({ stream }) => isPagedContainer(stream));

  if (!hasNestedContainers) {
    const parts = {};
    const records = [];
    for (const { item, stream } of loaded) {
      parts[item.name] = item.firstPage;
      if (isBinaryRecord(stream)) {
        const parsed = parseRecord(stream);
        records.push({
          raw: stream,
          ...parsed,
          rp8: {
            zipEntry,
            guid: ownerGuid,
            key: ownerKey,
            ownerGuid,
            ownerKey,
            path: ownerKey ?? zipEntry,
            part: item.name,
            isPackageEntry: item.name === 'package',
            container: false,
            parts,
          },
        });
      }
    }
    return records;
  }

  // Page / Master 的 .rppkg 把主包与下属全部 PanelState 各自装在嵌套分页子容器里。
  const isContainer = loaded.length > 1;
  const records = [];
  for (const { item, stream } of loaded) {
    const itemGuid = /^[0-9a-f]{32}$/i.test(item.name) ? item.name.toLowerCase() : ownerGuid;
    if (isPagedContainer(stream)) {
      records.push(...unpackNestedItem(stream, {
        zipEntry,
        guid: itemGuid,
        ownerGuid,
        ownerKey,
        isContainer: isContainer && itemGuid === ownerGuid,
        parseRecord,
      }));
    } else if (isBinaryRecord(stream)) {
      const parsed = parseRecord(stream);
      const itemKey = guidToNetKey(itemGuid);
      records.push({
        raw: stream,
        ...parsed,
        rp8: {
          zipEntry,
          guid: itemGuid,
          key: itemKey,
          ownerGuid,
          ownerKey,
          path: ownerKey && itemKey && ownerKey !== itemKey ? `${ownerKey}/${itemKey}` : (itemKey ?? zipEntry),
          part: item.name,
          isPackageEntry: item.name === 'package',
          container: false,
          parts: { [item.name]: item.firstPage },
        },
      });
    }
  }
  return records;
}

export function readRp8Records(file, parseRecord) {
  const entries = parseZipDirectory(file);
  const records = [];
  for (const entry of entries) {
    if (entry.name.endsWith('/')) continue;
    const data = inflateZipEntry(file, entry);
    if (entry.name.endsWith('.version')) {
      const parsed = parseRecord(data);
      records.push({ index: records.length, offset: null, compressedSize: entry.compSize, raw: data, ...parsed, rp8: { zipEntry: entry.name, part: 'version', isPackageEntry: false } });
    } else if (entry.name === 'document.settings' || isBinaryRecord(data)) {
      const parsed = parseRecord(data);
      records.push({ index: records.length, offset: null, compressedSize: entry.compSize, raw: data, ...parsed, rp8: { zipEntry: entry.name, part: 'settings', isPackageEntry: false } });
    } else if (entry.name.endsWith('.rppkg')) {
      for (const rec of unpackRppkg(data, entry.name, parseRecord)) {
        records.push({ index: records.length, offset: null, compressedSize: null, ...rec });
      }
    }
  }
  return records;
}
