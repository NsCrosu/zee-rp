// Axure RP 8 只读解析专项回归：自建最小合法 RP 8 ZIP + 4096B 分页 .rppkg 夹具，零外部二进制依赖。
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { deflateRawSync } from 'node:zlib';
import { detectFileVersion, readableVersions, resolveTargetVersion, supportedVersions, versionLabel } from '../scripts/version.mjs';
import { readManifest, readRecords, replaceRecord } from '../scripts/rp-records.mjs';
import { guidToNetKey, isRp8Zip, readPagedStream } from '../scripts/rp8-container.mjs';
import { encodePayload } from '../scripts/parse-payload.mjs';
import { formatRpSummary, readRp } from '../scripts/rp-read.mjs';
import { listCustomStyles, renameCustomStyle } from '../scripts/custom-styles.mjs';
import { extractAssets } from '../scripts/extract-assets.mjs';
import { EVENTS } from '../scripts/ix-actions.mjs';
import { callCommandTool } from '../scripts/mcp-tools.mjs';
import { exportPrototype } from '../scripts/authoring-workflow.mjs';
import { extractRpModel } from '../studio/sync-native.mjs';

// ---- 最小 0xC351 二进制记录 / 4096B 分页容器 / ZIP 构造器（测试专用） ----
function buildBinaryRecord(strings, roots) {
  const header = Buffer.alloc(32);
  header.writeUInt32LE(27, 0);
  header.writeUInt32LE(8, 4);
  header.writeUInt32LE(5, 12);
  header.writeUInt32LE(0xc351, 20);
  header.writeUInt32LE(31, 24);
  header.writeUInt32LE(strings.length, 28);
  const table = strings.flatMap(s => {
    const b = Buffer.from(s, 'utf8');
    const len = Buffer.alloc(4);
    len.writeUInt32LE(b.length);
    return [len, b];
  });
  return Buffer.concat([header, ...table, encodePayload(roots)]);
}

function makeBuilder(rootClassName = null) {
  const strings = rootClassName ? [rootClassName] : [];
  const guids = [];
  const s = text => {
    let i = strings.indexOf(text);
    if (i < 0) { i = strings.length; strings.push(text); }
    return { tag: 8, value: i + 1, text };
  };
  const si = text => s(text).value;
  const g = hex => {
    let i = guids.indexOf(hex);
    if (i < 0) { i = guids.length; guids.push(hex); }
    return i + 1;
  };
  const dict = obj => ({ tag: 1, entries: Object.entries(obj).map(([k, v]) => [s(k), v]) });
  const list = items => ({ tag: 2, items });
  const ref = id => ({ tag: 3, value: id });
  const bytes = buf => ({ tag: 4, value: buf.toString('base64') });
  const int = value => ({ tag: 5, value });
  const f64 = value => ({ tag: 6, value });
  const bool = value => ({ tag: 0x19, value: Boolean(value) });
  const guidRef = idx => ({ tag: 0x11, value: idx });
  const pair13 = (typeName, guidIdx) => ({ tag: 0x13, values: [si(typeName), guidIdx] });
  const obj = (id, className, body) => ({ tag: 9, id, classIndex: si(className), className, body });
  const finish = (rootId, pkgGuidIdx, objects) => {
    while (guids.length < Math.max(rootId, pkgGuidIdx, ...objects.map(o => o.id))) guids.push('0'.repeat(32));
    return buildBinaryRecord(strings, [
      { tag: 0x1e, values: guids },
      { tag: 0x1a },
      { tag: 0x0f, value: rootId },
      { tag: 0x12, value: pkgGuidIdx },
      ...objects,
      { tag: 0x1c },
    ]);
  };
  return { strings, guids, s, si, g, dict, list, ref, bytes, int, f64, bool, guidRef, pair13, obj, finish };
}

// 构造 4096 字节链式分页容器（Page 0 为 item-infos 目录，支持跨多页续接）。
function buildPagedContainer(items) {
  const PAGE = 4096;
  const PAYLOAD = PAGE - 12;
  const pages = [Buffer.alloc(PAGE)]; // 预留 Page 0
  const meta = [];

  for (let idx = 0; idx < items.length; idx++) {
    const { name, data } = items[idx];
    const firstPage = pages.length;
    let off = 0;
    while (true) {
      const pageBuf = Buffer.alloc(PAGE);
      pageBuf.writeUInt32LE(idx + 1, 0);
      const remain = data.length - off;
      if (remain > PAYLOAD) {
        data.copy(pageBuf, 4, off, off + PAYLOAD);
        pageBuf.writeUInt32LE(1, PAGE - 8);
        pageBuf.writeUInt32LE(pages.length + 1, PAGE - 4);
        pages.push(pageBuf);
        off += PAYLOAD;
      } else {
        data.copy(pageBuf, 4, off, off + remain);
        pageBuf.writeUInt32LE(2, PAGE - 8);
        pageBuf.writeUInt32LE(remain, PAGE - 4);
        pages.push(pageBuf);
        break;
      }
    }
    meta.push({ name, id: idx + 1, firstPage, length: data.length });
  }

  // 写 Page 0 的 item-infos 目录记录
  const b = makeBuilder();
  const dirRaw = buildBinaryRecord(b.strings, [
    { tag: 0x1e, values: ['0'.repeat(32)] },
    b.dict({
      'item-infos': b.list(meta.map(m => b.dict({
        name: b.s(m.name),
        id: b.int(m.id),
        'first-page': b.int(m.firstPage),
        Length: b.int(m.length),
      }))),
    }),
    { tag: 0x1c },
  ]);
  assert.ok(dirRaw.length <= PAYLOAD, 'test directory must fit in page 0');
  pages[0].writeUInt32LE(0, 0);
  dirRaw.copy(pages[0], 4);
  pages[0].writeUInt32LE(2, PAGE - 8);
  pages[0].writeUInt32LE(dirRaw.length, PAGE - 4);
  return Buffer.concat(pages);
}

// 构造最小合法 ZIP 归档（支持 method=0 Store 与 method=8 Deflate）。
function buildZip(entries) {
  const localParts = [];
  const cdParts = [];
  let offset = 0;

  for (const { name, data, method = 8 } of entries) {
    const nameBuf = Buffer.from(name, 'utf8');
    const comp = method === 8 ? deflateRawSync(data) : data;

    const local = Buffer.alloc(30);
    local.writeUInt32LE(0x04034b50, 0);
    local.writeUInt16LE(20, 4);
    local.writeUInt16LE(method, 8);
    local.writeUInt32LE(comp.length, 18);
    local.writeUInt32LE(data.length, 22);
    local.writeUInt16LE(nameBuf.length, 26);
    localParts.push(local, nameBuf, comp);

    const cd = Buffer.alloc(46);
    cd.writeUInt32LE(0x02014b50, 0);
    cd.writeUInt16LE(20, 4);
    cd.writeUInt16LE(20, 6);
    cd.writeUInt16LE(method, 10);
    cd.writeUInt32LE(comp.length, 20);
    cd.writeUInt32LE(data.length, 24);
    cd.writeUInt16LE(nameBuf.length, 28);
    cd.writeUInt32LE(offset, 42);
    cdParts.push(cd, nameBuf);

    offset += 30 + nameBuf.length + comp.length;
  }

  const cdBuf = Buffer.concat(cdParts);
  const eocd = Buffer.alloc(22);
  eocd.writeUInt32LE(0x06054b50, 0);
  eocd.writeUInt16LE(entries.length, 8);
  eocd.writeUInt16LE(entries.length, 10);
  eocd.writeUInt32LE(cdBuf.length, 12);
  eocd.writeUInt32LE(offset, 16);
  return Buffer.concat([...localParts, cdBuf, eocd]);
}

function makeRichTextBlock(b, runs, align = 0, lineSpacing = 20) {
  return b.dict({
    'attributed-string': b.dict({
      Paragraphs: b.list([
        b.dict({
          HorizontalAlignment: b.int(align),
          LineSpacing: b.f64(lineSpacing),
          Inlines: b.list(runs.map(r => b.dict({
            Type: b.s('Axure:AttributedString:AxRun'),
            Text: b.s(r.text),
            Family: b.s(r.family ?? 'PingFang SC'),
            Size: b.f64(r.size ?? 14),
            Weight: b.int(r.weight ?? 400),
            Color: b.int(r.color ?? 0xff112233),
          }))),
        }),
      ]),
    }),
  });
}

function makeStyle(b, id, { x, y, w, h, fill, extra = [] }) {
  const props = [];
  if (x !== undefined && y !== undefined) props.push(b.dict({ DOAName: b.int(3221225573), Value: b.dict({ X: b.f64(x), Y: b.f64(y) }) }));
  if (w !== undefined && h !== undefined) props.push(b.dict({ DOAName: b.int(3221225577), Value: b.dict({ Width: b.f64(w), Height: b.f64(h) }) }));
  if (fill !== undefined) props.push(b.dict({ DOAName: b.int(3221225479), Value: b.dict({ 'fill-type': b.s('solid'), 'fill-color': b.int(fill) }) }));
  props.push(...extra);
  return b.obj(id, 'Axure:Style', b.dict({ PropList: b.list(props) }));
}

function buildSyntheticRp8() {
  const docGuid = '11111111222233334444555566667777';
  const page1Guid = 'aaaaaaaa111122223333444455556666';
  const page2Guid = 'bbbbbbbb111122223333444455556666';
  const stateGuid = 'cccccccc111122223333444455556666';
  const masterGuid = 'dddddddd111122223333444455556666';
  const styleLibGuid = 'eeeeeeee111122223333444455556666';
  const customStyleGuid = 'ffffffff111122223333444455556666';
  const nullGuid = '0'.repeat(32);

  // 1. DesignDocument（包含页面文件夹、母版、全局变量、自定义样式，且填充长注释迫使跨越多个 4096B 分页）
  const dd = makeBuilder('Axure:DesignDocument');
  dd.g(nullGuid); // #1
  dd.g(guidToNetKey(docGuid)); // #2
  const gPage1 = dd.g(guidToNetKey(page1Guid));
  const gPage2 = dd.g(guidToNetKey(page2Guid));
  const gMaster = dd.g(guidToNetKey(masterGuid));
  const gLib = dd.g(guidToNetKey(styleLibGuid));
  const gCustStyle = dd.g(guidToNetKey(customStyleGuid));
  const ddRaw = dd.finish(1, 2, [
    dd.obj(1, 'Axure:DesignDocument', dd.dict({
      PackageInfos: dd.list([dd.ref(20), dd.ref(21), dd.ref(22)]),
      sitemap: dd.ref(30),
      mastermap: dd.ref(40),
      GlobalVariableSet: dd.ref(50),
      StyleSheet: dd.ref(60),
      PaddingNote: dd.s('RP8分页跨页测试填充_'.repeat(300)),
    })),
    dd.obj(20, 'Axure:PackageInfo', dd.dict({ 'package-id': dd.pair13('Axure:Page', gPage1), 'package-name': dd.s('公告首页') })),
    dd.obj(21, 'Axure:PackageInfo', dd.dict({ 'package-id': dd.pair13('Axure:Page', gPage2), 'package-name': dd.s('历史记录') })),
    dd.obj(22, 'Axure:MasterPackageInfo', dd.dict({ 'package-id': dd.pair13('Axure:Master', gMaster), 'package-name': dd.s('公共导航') })),
    // sitemap：首页在根，历史记录在「归档」文件夹下
    dd.obj(30, 'Axure:SiteTreeMap', dd.dict({
      'node-table': {
        tag: 1,
        entries: [
          [dd.ref(32), dd.pair13('Axure:Page', gPage1)],
          [dd.ref(33), dd.ref(35)],
          [dd.ref(34), dd.pair13('Axure:Page', gPage2)],
        ],
      },
      tree: dd.ref(31),
    })),
    dd.obj(31, 'Axure:Tree', dd.dict({ children: dd.list([dd.ref(32), dd.ref(33)]) })),
    dd.obj(32, 'Axure:Node', dd.dict({ children: dd.list([]) })),
    dd.obj(33, 'Axure:Node', dd.dict({ children: dd.list([dd.ref(34)]) })),
    dd.obj(34, 'Axure:Node', dd.dict({ children: dd.list([]) })),
    dd.obj(35, 'Axure:MasterTreeFolder', dd.dict({ name: dd.s('归档') })),
    // mastermap
    dd.obj(40, 'Axure:MasterTreeMap', dd.dict({
      'node-table': { tag: 1, entries: [[dd.ref(42), dd.pair13('Axure:Master', gMaster)]] },
      tree: dd.ref(41),
    })),
    dd.obj(41, 'Axure:Tree', dd.dict({ children: dd.list([dd.ref(42)]) })),
    dd.obj(42, 'Axure:Node', dd.dict({ children: dd.list([]) })),
    // GlobalVariableSet
    dd.obj(50, 'Axure:GlobalVariableSet', dd.dict({ 'global-variables': dd.list([dd.ref(51)]) })),
    dd.obj(51, 'Axure:GlobalVariable', dd.dict({ name: dd.s('DraftCount'), 'default-value': dd.s('3'), 'variable-id': dd.int(1) })),
    // StyleSheet.CustomStyles
    dd.obj(60, 'Axure:StyleSheet', dd.dict({ CustomStyles: dd.list([dd.ref(61)]) })),
    dd.obj(61, 'Axure:Style', dd.dict({
      LibraryId: dd.guidRef(gLib),
      LibraryName: dd.s('业务库'),
      Id: dd.guidRef(gCustStyle),
      'style-name': dd.s('品牌主按钮'),
      PropList: dd.list([]),
    })),
  ]);

  // 2. Page 1（带 VectorShape + 子 RichTextPanel + 交互 IsEnabled=false + ImageBox 无 Extension PNG/ICO + DynamicPanel）
  const pngBytes = Buffer.from('iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR42mP8z8BQDwAEhQGAhKmMIQAAAABJRU5ErkJggg==', 'base64');
  const icoBytes = Buffer.from([0x00, 0x00, 0x01, 0x00, 0x01, 0x00, 0x10, 0x10, 0x00, 0x00, 0x01, 0x00, 0x20, 0x00, 0x00, 0x00]);
  const p1 = makeBuilder('Axure:Page');
  p1.g(nullGuid); // #1
  p1.g(guidToNetKey(page1Guid)); // #2
  const gState = p1.g(guidToNetKey(stateGuid));
  const gNullSentinel = p1.g(nullGuid); // 空哨兵槽，用于 Condition
  const p1Raw = p1.finish(1, 2, [
    p1.obj(1, 'Axure:Page', p1.dict({ diagram: p1.ref(2) })),
    p1.obj(2, 'Axure:Diagram', p1.dict({ 'diagram-objects': p1.list([p1.ref(10), p1.ref(12), p1.ref(14), p1.ref(16)]) })),
    // VectorShape #10：文字在子对象 RichTextPanel #11，交互包含 1 个启用 Case + 1 个旧版 IsEnabled=false Case
    p1.obj(10, 'Axure:DiagramObject:VectorShape', p1.dict({
      'name-block': p1.dict({ text: p1.s('提交按钮') }),
      MyStyle: p1.ref(20),
      'diagram-objects': p1.list([p1.ref(11)]),
      InteractionMap: p1.ref(30),
    })),
    p1.obj(11, 'Axure:DiagramObject:RichTextPanel', p1.dict({
      'name-block': p1.dict({ text: p1.s('') }),
      IsContained: p1.bool(true),
      ContainedLocation: p1.dict({ X: p1.f64(4), Y: p1.f64(2) }),
      ContainedSize: p1.dict({ Width: p1.f64(192), Height: p1.f64(44) }),
      'rtf-block': makeRichTextBlock(p1, [{ text: '提交公告', family: 'Microsoft YaHei', size: 16, weight: 700, color: 0xffffffff }], 1, 24),
    })),
    makeStyle(p1, 20, { x: 10, y: 20, w: 200, h: 48, fill: 0xff2563eb }),
    // ImageBox #12（无 Extension 的 PNG）与 #14（无 Extension 的 ICO）
    p1.obj(12, 'Axure:DiagramObject:ImageBox', p1.dict({
      'name-block': p1.dict({ text: p1.s('封面图') }),
      MyStyle: p1.ref(21),
      'diagram-objects': p1.list([]),
    })),
    makeStyle(p1, 21, { x: 20, y: 90, w: 120, h: 80, extra: [p1.dict({ DOAName: p1.int(3221225493), Value: p1.dict({ Stream: p1.bytes(pngBytes) }) })] }),
    p1.obj(14, 'Axure:DiagramObject:ImageBox', p1.dict({
      'name-block': p1.dict({ text: p1.s('站点图标') }),
      MyStyle: p1.ref(22),
      'diagram-objects': p1.list([]),
    })),
    makeStyle(p1, 22, { x: 160, y: 90, w: 32, h: 32, extra: [p1.dict({ DOAName: p1.int(3221225493), Value: p1.dict({ Stream: p1.bytes(icoBytes) }) })] }),
    // DynamicPanel #16 -> PanelState stateGuid
    p1.obj(16, 'Axure:DiagramObject:DynamicPanel', p1.dict({
      'name-block': p1.dict({ text: p1.s('预览面板') }),
      MyStyle: p1.ref(23),
      'panel-diagrams': p1.list([p1.pair13('Axure:PanelState', gState)]),
    })),
    makeStyle(p1, 23, { x: 20, y: 200, w: 360, h: 180 }),
    // InteractionTreeMap #30
    p1.obj(30, 'Axure:InteractionTreeMap', p1.dict({
      'node-table': {
        tag: 1,
        entries: [
          [p1.ref(32), p1.ref(36)],
          [p1.ref(33), p1.ref(37)],
          [p1.ref(34), p1.ref(38)],
          [p1.ref(35), p1.ref(39)],
        ],
      },
      tree: p1.ref(31),
    })),
    p1.obj(31, 'Axure:Tree', p1.dict({ children: p1.list([p1.ref(32)]) })),
    p1.obj(32, 'Axure:Node', p1.dict({ children: p1.list([p1.ref(33), p1.ref(35)]) })),
    p1.obj(33, 'Axure:Node', p1.dict({ children: p1.list([p1.ref(34)]) })),
    p1.obj(34, 'Axure:Node', p1.dict({ children: p1.list([]) })),
    p1.obj(35, 'Axure:Node', p1.dict({ children: p1.list([]) })),
    p1.obj(36, 'Axure:InteractionEvent', p1.dict({ 'event-type': p1.int(EVENTS.OnClick) })),
    p1.obj(37, 'Axure:InteractionCase', p1.dict({ Description: p1.s('跳历史'), Condition: p1.ref(gNullSentinel), IsEnabled: p1.bool(true), IsNewIfGroup: p1.bool(true) })),
    p1.obj(38, 'Axure:InteractionLinkWindowAction', p1.dict({ 'link-type': p1.int(0), target: p1.ref(40) })),
    p1.obj(39, 'Axure:InteractionCase', p1.dict({ Description: p1.s('已禁用分支'), Condition: p1.ref(gNullSentinel), IsEnabled: p1.bool(false), IsNewIfGroup: p1.bool(false) })),
    p1.obj(40, 'Axure:LinkTarget', p1.dict({ 'target-type': p1.int(1), 'target-literal': p1.s('历史记录') })),
  ]);

  // 3. PanelState（嵌套在 Page 1 的 .rppkg 内）
  const ps = makeBuilder('Axure:PanelState');
  ps.g(nullGuid); // #1
  ps.g(guidToNetKey(stateGuid)); // #2
  const psRaw = ps.finish(1, 2, [
    ps.obj(1, 'Axure:PanelState', ps.dict({ diagram: ps.ref(2) })),
    ps.obj(2, 'Axure:PanelDiagram', ps.dict({ Name: ps.s('展开态'), 'diagram-objects': ps.list([ps.ref(10)]) })),
    ps.obj(10, 'Axure:DiagramObject:VectorShape', ps.dict({
      'name-block': ps.dict({ text: ps.s('面板提示') }),
      MyStyle: ps.ref(20),
      'diagram-objects': ps.list([ps.ref(11)]),
    })),
    ps.obj(11, 'Axure:DiagramObject:RichTextPanel', ps.dict({
      'name-block': ps.dict({ text: ps.s('') }),
      IsContained: ps.bool(true),
      'rtf-block': makeRichTextBlock(ps, [{ text: '面板内文案', size: 13 }]),
    })),
    makeStyle(ps, 20, { x: 12, y: 16, w: 160, h: 30 }),
  ]);

  // 4. Page 2（归档/历史记录）
  const p2 = makeBuilder('Axure:Page');
  p2.g(nullGuid);
  p2.g(guidToNetKey(page2Guid));
  const p2Raw = p2.finish(1, 2, [
    p2.obj(1, 'Axure:Page', p2.dict({ diagram: p2.ref(2) })),
    p2.obj(2, 'Axure:Diagram', p2.dict({ 'diagram-objects': p2.list([]) })),
  ]);

  // 5. Master（对象本体不带 name 字段，依赖 PackageInfos 还原「公共导航」）
  const ms = makeBuilder('Axure:Master');
  ms.g(nullGuid);
  ms.g(guidToNetKey(masterGuid));
  const msRaw = ms.finish(1, 2, [
    ms.obj(1, 'Axure:Master', ms.dict({ diagram: ms.ref(2) })),
    ms.obj(2, 'Axure:Diagram', ms.dict({ 'diagram-objects': ms.list([ms.ref(10)]) })),
    ms.obj(10, 'Axure:DiagramObject:VectorShape', ms.dict({
      'name-block': ms.dict({ text: ms.s('导航项') }),
      MyStyle: ms.ref(20),
      'diagram-objects': ms.list([ms.ref(11)]),
    })),
    ms.obj(11, 'Axure:DiagramObject:RichTextPanel', ms.dict({
      'name-block': ms.dict({ text: ms.s('') }),
      IsContained: ps.bool(true),
      'rtf-block': makeRichTextBlock(ms, [{ text: '首页导航' }]),
    })),
    makeStyle(ms, 20, { x: 0, y: 0, w: 100, h: 36 }),
  ]);

  // 6. document.settings
  const ds = makeBuilder('Axure:DocumentSettings');
  ds.g(nullGuid);
  const dsRaw = ds.finish(1, 1, [ds.obj(1, 'Axure:DocumentSettings', ds.dict({ IsMetric: ds.bool(false) }))]);

  // 打包嵌套 .rppkg 与 ZIP（混用 Store=0 和 Deflate=8 两种压缩方式）
  const ddPkg = buildPagedContainer([{ name: 'package', data: ddRaw }]);
  const page1SelfInner = buildPagedContainer([
    { name: 'thumbnail', data: Buffer.from([0xff, 0xd8, 0xff, 0xe0, 0x00, 0x10]) },
    { name: 'package', data: p1Raw },
  ]);
  const panelStateInner = buildPagedContainer([{ name: 'package', data: psRaw }]);
  const page1Pkg = buildPagedContainer([
    { name: page1Guid, data: page1SelfInner },
    { name: stateGuid, data: panelStateInner },
  ]);
  const page2Pkg = buildPagedContainer([{ name: page2Guid, data: buildPagedContainer([{ name: 'package', data: p2Raw }]) }]);
  const masterPkg = buildPagedContainer([{ name: masterGuid, data: buildPagedContainer([{ name: 'package', data: msRaw }]) }]);

  return buildZip([
    { name: '8.0.0.3303.version', data: Buffer.from('<BreakingChanges><Change><Version>8.0.5.0</Version></Change></BreakingChanges>', 'utf8'), method: 0 },
    { name: 'document.settings', data: dsRaw, method: 8 },
    { name: `DesignDocument/77/${docGuid}/${docGuid}.rppkg`, data: ddPkg, method: 8 },
    { name: `Page/66/${page1Guid}/${page1Guid}.rppkg`, data: page1Pkg, method: 8 },
    { name: `Page/66/${page2Guid}/${page2Guid}.rppkg`, data: page2Pkg, method: 0 },
    { name: `Master/66/${masterGuid}/${masterGuid}.rppkg`, data: masterPkg, method: 8 },
  ]);
}

describe('Axure RP 8 只读解析适配', () => {
  const rp8Buf = buildSyntheticRp8();

  it('版本边界：识别 RP 8 为只读版本，保留写入目标 [9, 11]，拒绝普通非 Axure ZIP', () => {
    assert.equal(isRp8Zip(rp8Buf), true);
    assert.equal(detectFileVersion(rp8Buf), 8);
    assert.equal(versionLabel(8), 'Axure RP 8');
    assert.deepEqual(readableVersions(), [8, 9, 11]);
    assert.deepEqual(supportedVersions(), [9, 11]);
    assert.throws(() => resolveTargetVersion(8), /Unsupported Axure version 8/);

    const plainZip = buildZip([{ name: 'hello.txt', data: Buffer.from('plain zip') }]);
    assert.equal(isRp8Zip(plainZip), false);
    assert.throws(() => detectFileVersion(plainZip), /magic/);
  });

  it('分页流与记录解包：支持跨页续接、嵌套分页容器、Store 与 Deflate', () => {
    const records = readRecords(rp8Buf);
    const classes = records.map(r => r.className);
    assert.ok(classes.includes('xml:BreakingChanges'));
    assert.ok(classes.includes('Axure:DocumentSettings'));
    assert.ok(classes.includes('Axure:DesignDocument'));
    assert.ok(classes.includes('Axure:Page'));
    assert.ok(classes.includes('Axure:PanelState'));
    assert.ok(classes.includes('Axure:Master'));
    // DesignDocument 超过单页 4084B，验证确实走了多页续接
    const ddRec = records.find(r => r.className === 'Axure:DesignDocument');
    assert.ok(ddRec.raw.length > 4096);
    assert.throws(() => readPagedStream(Buffer.alloc(100), 0), /Invalid RP 8 paged store/);
  });

  it('readRp：正确解析页面树/文件夹/母版/变量、合并子 RichTextPanel 文本与识别旧版 IsEnabled', () => {
    const rp = readRp(rp8Buf, { path: 'sample-rp8.rp', includeMasterWidgets: true });
    assert.equal(rp.version, 8);
    assert.equal(rp.format, 'Axure RP 8 .rp');
    assert.equal(rp.dataStart, null);
    assert.equal(rp.counts.problems, 0);
    assert.equal(rp.counts.danglingRefs, 0);
    assert.equal(rp.records.unparseable, 0);
    assert.deepEqual(rp.sitemap.pages.map(p => [p.name, p.folder]), [['公告首页', []], ['历史记录', ['归档']]]);
    assert.deepEqual(rp.sitemap.masters.map(m => m.name), ['公共导航']);
    assert.deepEqual(rp.globalVariables.map(v => [v.name, v.value]), [['DraftCount', '3']]);

    // 确认宿主 VectorShape 读到了子 RichTextPanel 的文案，且子 RichTextPanel 不重复算作独立控件
    const home = rp.pages.find(p => p.name === '公告首页');
    assert.equal(home.widgets.length, 4);
    assert.ok(!home.widgets.some(w => w.type === 'RichTextPanel'));
    const btn = home.widgets.find(w => w.name === '提交按钮');
    assert.equal(btn.text, '提交公告');
    assert.deepEqual([btn.x, btn.y, btn.w, btn.h], [10, 20, 200, 48]);
    assert.equal(btn.interactions.length, 1);
    assert.equal(btn.interactions[0].event, 'OnClick');
    assert.equal(btn.interactions[0].cases[0].disabled, false);
    assert.equal(btn.interactions[0].cases[1].disabled, true);
    assert.match(btn.interactions[0].cases[0].actions[0].human, /历史记录/);

    // 动态面板状态与母版内元件
    const panel = home.widgets.find(w => w.name === '预览面板');
    assert.equal(panel.panel[0].name, '展开态');
    const inPanel = rp.containedWidgets.find(w => w.name === '面板提示');
    assert.equal(inPanel.text, '面板内文案');
    assert.deepEqual(inPanel.container, ['预览面板(展开态)']);
    const inMaster = rp.containedWidgets.find(w => w.name === '导航项');
    assert.equal(inMaster.text, '首页导航');
    assert.deepEqual(inMaster.container, ['母版:公共导航']);

    // 摘要文本不打印 dataStart=null
    const summary = formatRpSummary(rp);
    assert.match(summary, /Axure RP 8 \.rp ZIP 容器/);
    assert.doesNotMatch(summary, /dataStart=null/);
  });

  it('样式读取、图片提取（含无 Extension 魔数嗅探）与 studio/sync-native 读模型', () => {
    const styles = listCustomStyles(rp8Buf);
    assert.equal(styles.length, 1);
    assert.equal(styles[0].name, '品牌主按钮');
    assert.equal(styles[0].libraryName, '业务库');

    const tmp = mkdtempSync(join(tmpdir(), 'zee-rp8-'));
    try {
      const rpPath = join(tmp, 'sample.rp');
      writeFileSync(rpPath, rp8Buf);
      const extracted = extractAssets(rpPath, join(tmp, 'assets'));
      assert.equal(extracted.count, 2);
      const exts = extracted.assets.map(a => a.extension).sort();
      assert.deepEqual(exts, ['.ico', '.png']);
      assert.ok(extracted.assets.every(a => a.ownerName === '公告首页'));

      // studio/sync-native 提取富文本字号/字体/颜色
      const model = extractRpModel(rp8Buf, rpPath);
      const btn = model.allWidgets.find(w => w.name === '提交按钮');
      assert.equal(btn.text, '提交公告');
      assert.equal(btn.fontFamily, 'Microsoft YaHei');
      assert.equal(btn.fontSize, 16);
      assert.equal(btn.fontWeight, 700);
      assert.equal(btn.fill, '#2563EB');

      // MCP rp_inspect 全部只读视图
      const call = (name, args) => JSON.parse(callCommandTool(name, args).content[0].text);
      const ov = call('rp_inspect', { view: 'overview', path: rpPath });
      assert.equal(ov.version, 8);
      assert.equal(ov.format, 'Axure RP 8 .rp');
      assert.equal(ov.structure.problems, 0);

      const loc = call('rp_inspect', { view: 'locate', path: rpPath, page: '公告首页', query: '面板内文案' });
      assert.equal(loc.total, 1);
      assert.equal(loc.candidates[0].page, '公告首页');

      const locMaster = call('rp_inspect', { view: 'locate', path: rpPath, query: '首页导航' });
      assert.equal(locMaster.total, 1);
      assert.equal(locMaster.candidates[0].master, '公共导航');

      const wd = call('rp_inspect', { view: 'widget', path: rpPath, target: { name: '提交按钮', page: '公告首页' } });
      assert.equal(wd.text, '提交公告');
      assert.equal(wd.richText.paragraphs.length, 1);
      assert.equal(wd.richText.paragraphs[0].runs[0].text, '提交公告');
      assert.equal(wd.richText.paragraphs[0].runs[0].fontFamily, 'Microsoft YaHei');

      const ix = call('rp_inspect', { view: 'interactions', path: rpPath, page: '公告首页' });
      assert.equal(ix.total, 1);
      assert.equal(ix.items[0].name, '提交按钮');

      const ver = call('rp_inspect', { view: 'verify', path: rpPath, deep: true });
      assert.equal(ver.ok, true);

      const st = call('rp_inspect', { view: 'styles', path: rpPath });
      assert.equal(st.count, 1);
      assert.equal(st.styles[0].name, '品牌主按钮');
    } finally {
      rmSync(tmp, { recursive: true, force: true });
    }
  });

  it('只读边界：所有写路径与官方导出均清晰拒绝 RP 8 文件', async () => {
    assert.throws(() => readManifest(rp8Buf), /只读解析/);
    assert.throws(() => replaceRecord(rp8Buf, { offset: 0, compressedSize: 0 }, Buffer.alloc(0)), /只读解析/);
    assert.throws(() => renameCustomStyle(rp8Buf, '品牌主按钮', '新名称'), /只读/);

    const tmp = mkdtempSync(join(tmpdir(), 'zee-rp8-ro-'));
    try {
      const rpPath = join(tmp, 'sample.rp');
      writeFileSync(rpPath, rp8Buf);
      const patchRes = callCommandTool('rp_patch', { source: rpPath, output: join(tmp, 'out.rp'), target: { name: '提交按钮' }, text: '改字' });
      assert.equal(patchRes.isError, true);
      assert.match(JSON.parse(patchRes.content[0].text).message, /只读/);

      const expRes = await exportPrototype({ rp: rpPath, output: join(tmp, 'html') });
      assert.equal(expRes.status, 'failed');
    } finally {
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});
