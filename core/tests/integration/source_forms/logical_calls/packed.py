"""Reads and writes through packed layouts and byte tables."""
import ctypes as c
import json
import subprocess
import unittest

from caller import BYTE, CORE, Caller, VIVE, WORD, observe


class Packed(Caller):
    def test_anchors_keep_literals_and_an_earlier_read(self):
        fn = self.export("""opaque record Sample anchored bytes<u16be> code:word
opaque record Limit anchored word value:&word
fn sample(row:bytes<u16be>, max:&word, bias:&word, i:word) -> hit:Sample@row, ceiling:Limit@max, start:Limit@bias
  return Sample(row[i]), Limit(&max), Limit(&bias)
fn reset(edit n:word, next:&u16, i:word):word
  n = word(next)
  return i
pub fn caller(n i:word):word
  on fail return 17
  v := n
  hit, ceiling, start := sample([1 u8(v)], 511, v, reset(edit v, 1, i))
  unpack hit code
  unpack ceiling value
  unpack start initial
  return value - code + initial * 2
""", [WORD, WORD])
        assert [observe(fn, n, i)[0] for n, i in ((7, 0), (255, 0), (256, 0), (7, 1))] == [262, 510, 17, 17]
        self.check_framed("sourceEvaluation", "nativeBounds")

    def test_search_needle_refusal_and_view_index_capture(self):
        fn = self.export("""record Item repr C qty:word derive copy forget
fn next(edit i:word):Item
  i +%= 1
  return Item(i)
pub fn caller(data:mutbytes, n:word):word
  on fail return 91
  let rows:mutview<Item>
  view.open(rows, data, 0, 2)?
  keys:u8[3] := [3,4,3]
  part := keys[..]
  let at last:word
  if try slice.find_byte(at, part, u8(n))
    before := at
    view.write(rows, at, next(edit at))?
    slice.rfind_byte(last, part, u8(n))?
    item := rows[before]
    return last * 10 + item.qty
  else
    return 88
""", [BYTE, c.c_size_t, WORD])
        for n, expected in [(3, 21), (4, 12), (5, 88), (256, 91)]:
            assert observe(fn, (c.c_uint8 * 16)(), 16, n)[0] == expected
        self.check_framed("sourceOwnership", "selectedExecution")

    def test_fragment_keeps_field_names_separate_from_places(self):
        fn = self.export("""bytefields Header 2 tag:u16be@0
record Item tag:word derive copy forget
pub fragment Decode place out place item place data place tag local tmp Header
  Header := 13
  read.place(out, item, tag)
  bytes.write(data, Header.tag, tag + Header)?
  bytes.read(tmp, data, tag - 3, u16be)?
  add(out, out, tmp)
pub fn caller(data:mutbytes):word
  u16be := 7
  code := 3
  item := Item(11)
  let out:word
  expand Decode out item data code
  return out + u16be
""", [BYTE, c.c_size_t])
        data = (c.c_uint8 * 2)(1, 2)
        assert observe(fn, data, 2)[0] == 34
        assert bytes(data) == bytes([0, 16])
        self.check_framed("sourceOwnership", "selectedExecution")
        self.source.write_text(self.source.read_text().replace("tag - 3", "u16be - 7"))
        self.assert_rejected([VIVE, "check", self.source], "fragment needs an input for 'u16be'")

    def test_fragment_keeps_the_supplied_byte_offset(self):
        for role, actual in (("start", "off"), ("`start`", "`off`")):
            fn = self.export(f"""fragment Stamp(place data, syntax {role})
  static for off in [0]
    data.u16le[@{{{role}}}] = 513
pub fn caller(edit data:mutbytes):word
  off := 3
  expand Stamp(data,{actual})
  return 42
""", [BYTE, c.c_size_t], outputs=1)
            data = (c.c_uint8 * 6).from_buffer_copy(bytes.fromhex("223344556677"))
            result = WORD(999)
            assert not fn(data, 3, c.byref(result))
            assert result.value == 999 and bytes(data).hex() == "223344556677"
            assert observe(fn, data, 6) == (42,)
            assert bytes(data).hex() == "223344010277"

    def test_selected_column_supplies_the_joined_offset(self):
        issuer = self.work / "issuer.vive"
        stamp = """pub fragment Stamp(place data)
  static for Slot in [Head]
    data.u16le[@word({Slot}_Pos::At)] = 513
"""
        issuer.write_text("codes Head_Pos = At=0\n" + stamp)
        fn = self.export("""import "issuer.vive" (Stamp)
codes Tail_Pos = At=3
codes Head_Pos = At=4
pub fn caller(edit data:mutbytes):word
  static for Slot in [Tail]
    expand Stamp(data)
  return 42
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 3)(34, 51, 68)
        assert observe(fn, data, 3) == (42,) and list(data) == [1, 2, 68]
        issuer.write_text(stamp)
        self.assert_rejected([VIVE, "check", self.source], "unknown code 'Head_Pos::At'")

    def test_fragment_supplies_byte_offset_and_destination(self):
        text = """fn else(view:bytes):word = core(result)
  bytes.read result view 0 u8 ?
  return ok
end
fragment Pick syntax dst syntax src syntax start=off
  call else {src}[{start},1] {dst} ?
pub proc caller in buf:bytes off:word result ok = result err =
  expand Pick result buf off
  return ok
end
"""
        fn = self.export(text, [BYTE, c.c_size_t, WORD], outputs=1)
        assert observe(fn, (c.c_uint8 * 2)(11, 13), 2, 1) == (13,)
        for hidden, source in (("off", text.replace("buf off", "buf")),
                               ("result", text.replace("{dst}", "result"))):
            self.source.write_text(source)
            self.assert_rejected([VIVE, "check", self.source], f"fragment needs an input for '{hidden}'")

    def test_fragment_keeps_variant_return_tag_separate_from_payload(self):
        text = """variant Result = Hit value:word | Miss derive forget
fragment Pick syntax dst syntax payload=secret
  return {dst} Hit {payload}
fn else(i:word):Result = core(out)
  locals Hit secret:word
  set secret i
  expand Pick out secret
end
fragment Get syntax found syntax missing syntax dst syntax src=`n`
  match call else {src} with Hit {dst} -> found | Miss -> missing
pub fn caller(n:word):word = core(result)
  expand Get yes no result n
  yes: return ok
  no: return err
end
"""
        fn = self.export(text, [WORD], outputs=1)
        assert observe(fn, 27) == (27,)
        self.check_proofs("sourceProgram")
        for prefix, name in (("Pick out", "secret"), ("Get yes no result", "n")):
            self.source.write_text(text.replace(f"{prefix} {name}", prefix))
            self.assert_rejected([VIVE, "check", self.source], f"fragment needs an input for '{name}'")

    def test_tabulated_fragment_requires_a_local_input(self):
        text = """fragment Copy syntax out syntax from=n
  set {out} {from}
pub fn caller(i:word):word = core(result)
  tabulate 4
  locals n:word
  add n i 8
  expand Copy result n
  return ok
end
"""
        fn = self.export(text, [WORD], outputs=1)
        assert observe(fn, 2) == (10,)
        self.source.write_text(text.replace("Copy result n", "Copy result"))
        self.assert_rejected([VIVE, "check", self.source], "fragment needs an input for 'n'")

    def test_range_queries_capture_the_cut_and_share_mutable_bytes(self):
        fn = self.export("""fn choose(edit i:word):u8
  i +%= 1
  return 4
pub fn caller(data:mutbytes, val n:word):word
  on fail return 90
  keys:u8[4] := [4,2,3,4]
  bytes.equal(same, data[..n], data[..n])
  if try slice.rfind_byte(last, keys[n..], choose(edit n))
    keys[0] = u8(n)
    return same + n * 10 + last
  return 77
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 6)(*range(6))
        assert [observe(fn, data, 6, n)[0] for n in range(6)] == [14, 23, 32, 41, 77, 90]
        self.check_framed("sourceOwnership", "selectedExecution")

    def test_copy_from_a_slice_releases_the_source_loan(self):
        fn = self.export("""pub fn caller(n:word):word
  on fail return 88
  data:word[4] := [1,2,3,4]
  using rows := buffer.init<word>(4)
  buffer.extend_from_slice(rows, data[..])?
  buffer.copy_from_slice(rows, 0, n, data[4-n..])?
  data[0] = 9
  return rows[0]
""", [WORD])
        assert [observe(fn, n)[0] for n in range(6)] == [1, 4, 3, 2, 1, 88]
        self.check_framed("sourceOwnership", "selectedExecution")
        self.source.write_text(self.source.read_text().replace("data[4-n..]", "rows[..n]"))
        self.assert_rejected([VIVE, "check", self.source], "live read", "rows")

    def test_view_write_promotes_an_octet_and_materializes_a_word(self):
        fn = self.export("""pub fn caller(data:mutbytes, n:word):word
  let rows:mutview<word>
  view.open(rows, data, 0, 2)?
  byte := u8(n)
  view.write(rows, 0, byte)?
  view.write(rows, 1, 42)?
  return rows[0] + rows[1]
""", [BYTE, c.c_size_t, WORD])
        assert observe(fn, (c.c_uint8 * 16)(), 16, 7)[0] == 49
        self.check_framed()

    def test_order_selector_preserves_an_earlier_read(self):
        fn = self.export("""record Item n:word derive copy forget
fn add(val item:Item, y:word):word => item.n + y
fn flip(edit order:word):word
  order ^= 1
  return order
pub fn caller(val order:word) -> scalar field:word
  row := Item(order)
  data:u8[2] := [3 4]
  a := order + data.u16(flip(edit order))[@0]
  b := add(row, data.u16(flip(edit row.n))[@0])
  return a, b
""", [WORD])
        assert observe(fn, 0)[:2] == (0x0304, 0x0304)
        assert observe(fn, 1)[:2] == (1 + 0x0403, 1 + 0x0403)
        self.check_framed()

    def test_ordered_access_keeps_the_supplied_layout(self):
        (self.work / "wire.vive").write_text("""pub fragment Put(place dst,syntax format)
  dst.{format}.u16(true)[0] = 513
""")
        fn = self.export("""import "wire.vive" (Put)
type Cell = bytes<u32le>
pub fn caller(edit dst:mutbytes)
  expand Put(dst,Cell)
""", [BYTE, c.c_size_t], outputs=0)
        dst = (c.c_uint8 * 4)()
        assert fn(dst, 4) and list(dst) == [2, 1, 0, 0]
        self.check_framed()

    def test_width_named_call(self):
        (self.work / "codec.vive").write_text("pub fn u24(edit n:word)\n  n +%= 1\n")
        fn = self.export("""import "codec.vive" as codec
pub fn caller(data:mutbytes, order:word) -> a b n:word
  x := order
  codec.u24(edit x)
  data.u24(x)[0] = 259
  return x, data.u24be[0], data.u24le[0]
""", [BYTE, c.c_size_t, WORD])
        assert observe(fn, (c.c_uint8 * 3)(), 3, 0) == (1, 259, 0x030100)
        self.check_framed()

    def test_width_named_producers(self):
        (self.work / "codec.vive").write_text("""pub record Cell n:word derive copy forget
pub fn u48(n:word):Cell => Cell(n)
pub fn u24(edit n:word) -> data:word[2]
  n +%= 1
  return [n,n +% 1]
""")
        fn = self.export("""import "codec.vive" as codec
record Count n:word derive copy forget
fn Count_u24(src:&Count, bias:word) -> data:word[2] => [bias,src.n +% bias]
pub fn caller(val n:word) -> field item member:word
  x := codec.u48(n).n
  y := n + codec.u24(edit n)[1]
  count := Count(n)
  z := count.u24(6)[1]
  return x, y, z
""", [WORD])
        assert observe(fn, 42) == (42, 86, 49)
        self.check_framed()

    def test_store_tagged_table_result(self):
        fn = self.export("""table tint u8
  5 7
pub fn caller(src:bytes, edit dst:mutbytes)
  n := word(src[0])
  invoke tint n ?
  n |= 512
  bytes.write dst 0 u16be n ?
""", [BYTE, c.c_size_t, BYTE, c.c_size_t], outputs=0)
        key = (c.c_uint8 * 1)(1)
        dst = (c.c_uint8 * 2)(90, 91)
        assert not fn(key, 1, dst, 1) and list(dst) == [90, 91]
        assert fn(key, 1, dst, 2) and list(dst) == [2, 7]
        self.check_framed("renderedWorker", "renderedViews", "renderedExport")

    def test_bounded_byte_mean(self):
        fn = self.export("""pub fn caller(data:bytes, n total:word):word
  on fail return total
  if n > 255 return 0
  return total + ((n + data[0]) >>% 1)
""", [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 1)(255)
        limit = (1 << 64) - 128
        assert observe(fn, data, 1, 1, limit - 1)[0] == limit + 127
        assert observe(fn, data, 1, 1, limit)[0] == limit
        assert observe(fn, data, 0, 256, 7)[0] == 0
        self.check_framed("nativeWordDecisions", "renderedWorker", "renderedViews")

    def test_packed_prefix_sum_and_extent(self):
        fn = self.export("""type Triples = bytes<u24le>
pub fn caller(raw:bytes, n:word) -> all total clipped:word
  return raw.Triples[..].len, raw.Triples[..n].len + raw[0], raw.Triples[..n].bytes.len
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 10)(255)
        assert observe(fn, data, 10, 2) == (3, 257, 6)
        out = [WORD(99) for _ in range(3)]
        assert not fn(data, 10, 4, *(c.byref(x) for x in out))
        assert all(x.value == 99 for x in out)
        self.check_framed("nativeWordDecisions", "renderedWorker", "renderedExport")

    def test_packed_count_replaces_its_own_bound_on_success(self):
        fn = self.export("""pub fn caller(raw:bytes, n:word):word
  i := n
  on fail return i
  i = raw[..i].u16le.len
  return i
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 9)()
        assert observe(fn, data, 9, 9)[0] == 4
        assert observe(fn, data, 9, 10)[0] == 10
        self.check_framed()

    def test_layout_between_windows(self):
        fn = self.export("""packed Packet words:u32le marker:u16be[3]
pub fn caller(raw:slice<u8>, a b:word) -> mark lane count:word
  on fail return 0, 0, 0
  mark = raw[a..].Packet[b..].marker
  lane = raw[a..].Packet.words[b..][0]
  return mark, lane, raw[a..].Packet.words[b..].len
""", [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 15)(*range(1, 16))
        assert observe(fn, data, 15, 1, 2) == (0x0708, 0x0D0C0B0A, 1)
        assert observe(fn, data, 12, 1, 2) == (0, 0, 0)
        self.check_framed()

    def test_fixed_member_place(self):
        fn = self.export("""packed Packet stamp:u16be[1]
record Box repr C data:u8[5] derive copy forget
pub fn caller(edit rows:mutview<Box>) -> previous current neighbor:word
  i := 0
  place m = rows[i].data.Packet.stamp
  i = 1
  place rows[i].data.Packet(..)
  before := m
  m +%= 1
  return before, m, stamp
""", [BYTE, c.c_size_t])
        data = (c.c_uint8 * 10)(0, 1, 255, 3, 4, 5, 6, 7, 8, 9)
        assert observe(fn, data, 2) == (511, 512, 1543)
        assert list(data) == [0, 2, 0, 3, 4, 5, 6, 7, 8, 9]
        self.check_framed()

    def test_packed_layout_issuer(self):
        wire = self.work / "wire.vive"
        wire.write_text("""type Cell = bytes<u16be>
pub fragment Read place src syntax layout place a place b place n
  a = src.Cell[0]
  place head = src.{layout}[0]
  b = head
  n = 0
  for place x in src.Cell
    n +%= x
""")
        fn = self.export("""import "wire.vive" (Read)
type Cell = bytes<u16le>
pub fn caller(data:bytes) -> a b n:word
  on fail return ..0
  expand Read data Cell a b n
""", [BYTE, c.c_size_t])
        assert observe(fn, (c.c_uint8 * 4)(1, 2, 3, 4), 4) == (258, 513, 1030)
        self.check_framed()
        wire.write_text(wire.read_text().split("\n", 1)[1])
        self.assert_rejected([VIVE, "check", self.source], "unknown byte layout")

    def test_packed_layout_in_resident(self):
        (self.work / "wire.vive").write_text("""type Cell = bytes<u16be>
pub record Box repr C Cell:u8[2] derive copy forget
pub family Reader name
  pub fn {name}(row:view<Box>):word => row[0].Cell.Cell[0]
""")
        self.source.write_text("""import "wire.vive" (Box, Reader)
instantiate Reader caller
""")
        self.check_framed()

    def test_invoked_layout_issuer(self):
        wire = self.work / "wire.vive"
        wire.write_text("""type Cell = bytes<u16be>
packed Packet cells:u16be
pub fn network(src:bytes<u16be>):word => src[0]
pub fn first(src:bytes<u16le>):word => src[0]
pub fn wordid(x:word):word => x
pub family Read name layout
  pub fn {name}(data:bytes) -> a b sum:word
    on fail return ..0
    invoke network(data.Packet.cells[..], a)?
    invoke first(data.{layout}, b)?
    place picked = data.{layout}
    invoke first(picked[1..], n)?
    invoke wordid(data.{layout}[1], d)?
    return a, b, n +% d
""")
        fn = self.export("""import "wire.vive" (Read)
type Cell = bytes<u16le>
instantiate Read caller Cell
""", [BYTE, c.c_size_t])
        assert observe(fn, (c.c_uint8 * 4)(1, 2, 3, 4), 4) == (258, 513, 2054)
        self.check_framed()
        wire.write_text(wire.read_text().replace("invoke first(data.", "invoke network(data."))
        self.assert_rejected([VIVE, "check", self.source], "expected bytes<u16be>")

    def test_sibling_packed_row(self):
        (self.work / "wire.vive").write_text("""type Cell = bytes<u16be>
pub record Box repr C data:u8[7] derive copy forget
pub fn bump(edit i:word):word
  i +%= 1
  return i
pub fn mix(head:bytes<u16be>, tag:word, edit dst:mutbytes<u16be>, tail:bytes<u16be>)
  dst[0] = head[0] ^ tag ^ tail[0]
pub family Mix name layout
  pub fn {name}(edit rows:mutview<Box>, index a b:word) -> x y z:word
    i := index
    invoke mix(rows[i].data.Cell[..a], bump(edit i), edit rows[i].data.{layout}[a..b], rows[i].data.Cell[b..])?
    return i, rows[index].data.Cell[a], rows[index].data.Cell[b]
""")
        source = """import "wire.vive" (Box, Mix)
type Cell = bytes<u16be>
instantiate Mix caller Cell
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD, WORD])
        buf = (c.c_uint8 * 7)(1, 2, 3, 4, 5, 6, 7)
        assert observe(fn, buf, 1, 0, 1, 2) == (1, 0x0405, 0x0506)
        assert bytes(buf) == bytes([1, 2, 4, 5, 5, 6, 7])
        self.check_framed()
        self.source.write_text(source.replace("u16be", "u16le"))
        self.assert_rejected([VIVE, "check", self.source])

    def test_complete_partition_keeps_the_layout_of_each_cut(self):
        (self.work / "wire.vive").write_text("""type Cell = bytes<u16be>
pub family Split name layout
  pub fn {name}(edit data:mutbytes, a b:word) -> x y z:mutbytes<u16be>
    return data.Cell[..a], data.{layout}[a..b], data.Cell[b..]
""")
        source = """import "wire.vive" (Split)
type Cell = bytes<u16be>
instantiate Split caller Cell
"""
        self.source.write_text(source)
        self.check_framed("sourceOwnership")
        for other in ("u16le", "u32le"):
            self.source.write_text(source.replace("u16be", other))
            self.assert_rejected([VIVE, "check", self.source])

    def test_window_of_packed_row(self):
        layout = """packed Packet items:u24be
record Box repr C payload:u8[7] derive copy forget
"""
        fn = self.export(layout + """fn advance(edit i:word):word
  pos := i
  i +%= 1
  return pos
pub fn caller(rows:slice<Box>, start:word) -> n value calls:word
  on fail return ..0
  calls = 0
  cells := rows[advance(edit calls)].payload.Packet.items[start..]
  n = cells.len
  value = cells[0]
  return n, value, calls
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 7)(1, 2, 3, 4, 5, 6, 7)
        assert observe(fn, data, 1, 0) == (2, 0x010203, 1)
        assert observe(fn, data, 1, 1) == (1, 0x040506, 1)
        self.check_framed()
        self.source.write_text(layout + """fn head(cells:bytes<u24be>):word => cells[0]
pub fn caller(rows:view<Box>, src:slice<Box>, row:&Box, i j:word):word
  a := head(rows[i].payload.Packet.items[j..])
  b := head(row.payload.Packet.items[j..])
  c := src[i].payload[1..][j..].Packet.items[0]
  return a +% b +% c +% head(src[i].payload.Packet.items)
""")
        self.check_framed()

    def test_saved_cut_survives_an_unrelated_edit(self):
        source = """fn tick(edit i:word):word
  i = 0
  return 1
fn touch(head:bytes<u24le>, tag:word, edit dst:mutbytes<u24le>)
  dst[0] = head[0] ^ tag
pub fn caller(edit data:mutbytes<u24le>, cut:word):word
  i := 9
  a := cut
  place boundary = a
  invoke touch(data[..a], tick(edit i), edit data[boundary..])?
  return i
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 7)(*range(1, 8))
        assert observe(fn, data, 7, 1)[0] == 0
        assert list(data) == [1, 2, 3, 0, 2, 3, 7]
        self.check_framed()
        self.source.write_text(source.replace("tick(edit i)", "tick(edit boundary)"))
        self.assert_rejected([VIVE, "check", self.source], "disjoint")

    def test_indexed_array_extent(self):
        fn = self.export("""record Row repr C data:u8[7] derive copy forget
fn next(edit i:word):word
  pos := i
  i +%= 1
  return pos
pub fn caller(rows:view<Row>, n:word) -> bytes words cursor:word
  cursor = n
  on fail return 0, 0, cursor
  bytes = rows[next(edit cursor)].data.len
  return bytes, rows[n].data.u16be.len, cursor
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 7)()
        assert observe(fn, data, 1, 0) == (7, 3, 1)
        assert observe(fn, data, 1, 1) == (0, 0, 2)
        self.check_framed()

    def test_tested_packed_cuts(self):
        self.source.write_text("""type Samples = bytes<u24be>
record Box repr C raw:u8[7] derive copy forget
fn first(data:Samples):word => data[0]
pub fn caller(data:bytes, row:&Box, i j:word):word
  if try invoke first(data.Samples[i..], x)
    if try invoke first(row.raw.Samples[j..], y)
      return x +% y
  fail
""")
        self.check_framed()

    def test_wire_layout_issuer(self):
        wire = self.work / "wire.vive"
        wire.write_text("""bytefields Header 8 tag:u8@1
pub fragment Read place src syntax layout place first place last place size
  bytes.read first src Header.tag ?
  bytes.read last src {layout}.tag ?
  set size Header.extent
pub family Store name layout
  pub proc {name} in dst:mutbytes ok = err =
  first: bytes.write dst Header.tag {layout}.extent ?
  second: bytes.write dst {layout}.tag Header.extent ?
    return ok
  end
""")
        fn = self.export("""import "wire.vive" (Read, Store)
bytefields Header 7 tag:u8@0
instantiate Store put Header
pub fn caller(data:bytes) -> a b n:word
  on fail return ..0
  expand Read data Header a b n
""", [BYTE, c.c_size_t])
        assert observe(fn, (c.c_uint8 * 2)(1, 2), 2) == (2, 1, 8)
        self.check_framed()
        row = json.loads(subprocess.check_output([VIVE, "run", self.source, "put", "hex:0102"]))
        assert row["status"] == "ok" and row["mutableBytes"] == [[8, 7]]
        wire.write_text(wire.read_text().split("\n", 1)[1])
        self.assert_rejected([VIVE, "check", self.source], "unknown byte layout 'Header'")

    def test_word_expressions_keep_the_scope_of_each_layout(self):
        (self.work / "wire.vive").write_text("""bytefields Header 8 tag:u8@1
pub fragment Write place dst syntax layout place n
  bytes.write(dst, Header.tag, {layout}.extent + n)?
  bytes.write(dst, {layout}.tag, Header.extent + n)?
""")
        fn = self.export("""import "wire.vive" (Write)
bytefields Header 7 tag:u8@0
record Local extent:word
pub fn caller(data:mutbytes, n:word):word
  on fail return 90
  expand Write data Header n
  using Header := Local(n)
  let size:word
  set(size, Header.extent)
  return data[0] * 100 + data[1] + size
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 2)(0, 0)
        assert observe(fn, data, 2, 1)[0] == 909
        assert list(data) == [9, 8]
        self.check_framed()

    def test_named_place_keeps_the_records_byte_offset(self):
        text = """bytefields row 2 kind:u8@0
record Cursor extent:word derive copy forget
pub fn caller(edit data:mutbytes, i:word):word
  row := Cursor(i)
  place offset = row.extent
  bytes.write data offset u8 7 ?
  return offset
"""
        for source in (text, self.saved(text)):
            fn = self.export(source, [BYTE, c.c_size_t, WORD], outputs=1)
            data = (c.c_uint8 * 3)()
            assert observe(fn, data, 3, 1) == (1,)
            assert list(data) == [0, 7, 0]

    def test_imported_byte_selector_shares_a_grouped_record_path(self):
        (self.work / "wire.vive").write_text("pub bytefields bid 3 byte:u8@2\n")
        text = """import wire as stock
record Bid byte:word derive copy forget
signature Offer edit bid:Bid
fragment Read syntax issuer place src place selected
  bytes.read selected src {issuer}.bid.byte ?
fn write(..stock:Offer, edit data:mutbytes):word
  let answer selected:word
  bytes.write data stock.bid.byte 77 ?
  bytes.read answer data stock.bid.byte u8 ?
  expand Read stock data selected
  return selected *% 100 +% answer
pub fn caller(edit data:mutbytes, i:word):word
  bid := Bid(i)
  return write(edit bid, edit data)
"""
        for source in (text, self.saved(text)):
            fn = self.export(source, [BYTE, c.c_size_t, WORD], outputs=1)
            data = (c.c_uint8 * 3)(11, 13, 17)
            assert observe(fn, data, 3, 1) == (7713,)
            assert list(data) == [11, 13, 77]

    def test_group_extent_after_export(self):
        text = """bytefields g 8 field:u8@0
signature Count extent:word
record Data extent:word derive copy forget
signature Input field extent:word item:Data
fn echo(..g:Count):word
  return g.extent
fn worker(..g:Input, edit data:mutbytes):word
  let count:word
  bytes.write data g.field g.extent ?
  bytes.read count data g.field ?
  data.u16be[@g.field] = 513
  value := data.u16be[@g.extent]
  a := echo(g.extent)
  return count +% value +% a +% g.extent +% g.item.extent
pub fn caller(edit data:mutbytes, i j:word):word
  info := Data(i)
  total := worker(i,j,info,edit data)
  return total +% g.extent
"""
        for source in (text, self.saved(text)):
            fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD], outputs=1)
            data = (c.c_uint8 * 3)(0, 0, 0)
            assert observe(fn, data, 3, 1, 1) == (525,)
            assert list(data) == [1, 2, 1]
            result = WORD(999)
            assert not fn(data, 3, 0, 2, c.byref(result))
            assert result.value == 999 and list(data) == [2, 1, 1]
    def test_call_writes_back_to_an_extent_field(self):
        text = """bytefields row 8 tag:u8@0
record Size extent:word derive copy forget
fn bump(edit x:word)
  x +%= 1
pub fn caller(n:word):word = core(result)
  locals row:Size tmp:word
  set tmp 0
  pack row tmp
  call bump n => row.extent ?
  read.place result row extent
  return ok
end
"""
        for source in (text, self.saved(text)):
            fn = self.export(source, [WORD], outputs=1)
            assert observe(fn, 23) == (24,)
    def test_drop_and_refill_extent_field(self):
        text = """bytefields row 8 kind:u8@0
record Cell extent:owner
record Size extent:word derive copy forget
fn grow(n:word):word
  row := Size(n)
  row.extent +%= 1
  return row.extent
pub fn caller(n:word):word
  using row := Cell(owner.new(1))
  replacement := owner.new(grow(n))
  place first = row.extent
  drop first
  first = move replacement
  return first.len
"""
        for source in (text, self.saved(text)):
            fn = self.export(source, [WORD], outputs=1)
            assert observe(fn, 23) == (24,)

    def test_family_extent_keeps_the_declared_offset(self):
        wire = self.work / "wire.vive"
        for layout in ("", "bytefields row 7 tag:u8@0\n"):
            wire.write_text(layout + """pub record Offset extent:word derive copy forget
pub family Pick name
  pub fn {name}(row:Offset):word = core(result)
    bytes.read result "abcd" row.extent u8 ?
    return ok
  end
""")
            fn = self.export("""import "wire.vive" (Offset, Pick)
bytefields row 2 tag:u8@0
instantiate Pick at
pub fn caller(i:word):word => at(Offset(i))
""", [WORD], outputs=1)
            assert observe(fn, 1) == (98,)
            self.check_framed("sourceProgram")

    def test_fragment_extent_and_supplied_group_can_share_a_name(self):
        (self.work / "wire.vive").write_text("""pub bytefields row 17 tag:u8@0
pub fragment Width syntax dst syntax group
  add {dst} row.extent {group}.extent
""")
        fn = self.export("""import "wire.vive" (Width, row)
signature Input extent:word
pub fn caller(..row:Input):word = core(result)
  expand Width result row
  return ok
end
""", [WORD], outputs=1)
        assert observe(fn, 67) == (84,)
        self.check_proofs("sourceProgram")

    def test_generic_extent_binds_before_specialization(self):
        fn = self.export("""bytefields row 8 tag:u8@0
record Size extent:word derive copy forget
fn width<T>(row:T):word = core(result)
  set result row.extent
  return ok
end
pub fn caller(n:word):word
  row := Size(n)
  return width(row) +% row.extent
""", [WORD], outputs=1)
        assert observe(fn, 67) == (75,)
        self.check_framed("sourceProgram")

    def test_wire_selector_and_payload_in_nested_scope(self):
        fn = self.export("""bytefields Header 8 tag:u8@1
pub fn caller(edit data:mutbytes, n:word) -> size value sample:word
  let count:word
  set count Header.extent
  if n != 0
    Header := n
    payload := Header +% 1
    bytes.write data Header.tag payload ?
    bytes.read value data Header.tag ?
    return count, value, Header
  return count, 0, 0
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 2)(4, 5)
        assert observe(fn, data, 2, 6) == (8, 7, 6)
        assert bytes(data) == bytes((4, 7))
        self.check_framed()

    def test_byte_table_window(self):
        class Bytes(c.Structure):
            _fields_ = [("data", BYTE), ("len", c.c_size_t)]

        fn = self.export("""places: word
fn tick(edit visits, n) -> value
  visits += 1
  return n
fn width(part:bytes, extra) -> n => part.len + extra
pub fn caller(rows:bytes[], row size) -> used steps value
  visits := 0
  on fail return 0, visits, 0
  part := rows[tick(edit visits, row)][..tick(edit visits, size)]
  tail := width(rows[tick(edit visits, row)][size..], tick(edit visits, 1))
  if try invoke width(rows[row][..size + 1], 0, more)
    first := rows[row][..size][tick(edit visits, 0)]
    return more + rows[row][..size].len, visits, first
  return part.len, visits, tail
""", [c.POINTER(Bytes), c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 3)(42, 17, 91)
        rows = (Bytes * 2)(Bytes(data, 3), Bytes(None, 0))
        assert observe(fn, rows, 2, 0, 1) == (3, 5, 42)
        assert observe(fn, rows, 2, 0, 3) == (0, 4, 0)
        assert observe(fn, rows, 2, 1, 0) == (0, 4, 0)
        # Row lookup, prefix fit and byte access refuse at distinct points.
        assert observe(fn, rows, 2, 2, 1) == (0, 1, 0)
        assert observe(fn, rows, 2, 0, 4) == (0, 2, 0)
        assert observe(fn, rows, 2, 0, 0) == (0, 5, 0)
        self.check_framed()

        fn = self.export("""places: word
fn tick(edit visits, tag) -> zero
  visits = visits * 10 + tag
  return 0
fn width(part:bytes, extra) -> n => part.len + extra
pub fn caller(rows:bytes[], src:bytes, use at size) -> used steps value
  visits := 0
  on fail return 0, visits, 0
  n := width((if use != 0 then src[at..] else rows[at])[..size], tick(edit visits, 1))
  part := (if use != 0 then src[at..] else rows[at])[..n]
  x := part[tick(edit visits, 2)]
  return part.len, visits, x
""", [c.POINTER(Bytes), c.c_size_t, BYTE, c.c_size_t, WORD, WORD, WORD])
        assert observe(fn, rows, 2, data, 3, 1, 2, 1) == (1, 12, 91)
        assert observe(fn, rows, 2, None, 0, 0, 0, 3) == (3, 12, 42)
        assert observe(fn, rows, 2, data, 3, 0, 2, 1) == (0, 0, 0)
        assert observe(fn, rows, 2, data, 3, 1, 2, 2) == (0, 1, 0)
        assert observe(fn, rows, 2, data, 3, 0, 1, 0) == (0, 12, 0)
        self.check_framed("workerSafety")

    def test_byte_table_selectors(self):
        fn = self.export(r"""type Row = bytes
type Table = Row[]
fn tick(edit seen:word, x:word) -> v:word
  seen = 10 * seen + x + 1
  return x

pub fn caller(i j:word) -> seen size data:word
  seen = 0
  on fail return seen 55 66
  rows:Table := ["é.\0", "longer"]
  size = rows[tick(edit seen, i)].len
  data = rows[tick(edit seen, i)][tick(edit seen, j)]
  return seen size data
""", [WORD, WORD])
        assert observe(fn, 0, 3) == (114, 4, 0)
        assert observe(fn, 1, 1) == (222, 6, 111)
        assert observe(fn, 2, 0) == (3, 55, 66)
        assert observe(fn, 1, 6) == (227, 55, 66)
        self.check_framed()

        bad = self.work / "bad.vive"
        bad.write_text("""fn touch(edit data:u8[2]) -> index:word
  data[0] = 9
  return 0
pub fn caller() -> result:word
  data:u8[2] := [4 7]
  rows:bytes[] := [data]
  return rows[0][touch(edit data)]
""")
        self.assert_rejected([VIVE, "check", bad], "live read span or reference")

    def test_fixed_field_of_selected_row(self):
        fn = self.export("""packed Invoice due:u16be[1]
fn tick(edit n:word,i:word):word
  n +%= 1
  return i
pub fn caller(i:word) -> n due:word
  n = 0
  on fail return n 777
  rows:bytes[] := ["abc" "x"]
  due = rows[tick(edit n,i)].Invoice.due
  return n due
""", [WORD], outputs=2)
        assert [observe(fn, i) for i in range(3)] == [(1, 0x6263), (1, 777), (1, 777)]
        self.check_framed()

    def test_inferred_byte_rows(self):
        source = """pub fn caller(n:word) -> original edited letter:word
  data:u8[2] := [4 7]
  copies := [data]
  data[0] = 9
  views := [data[..]]
  labels := ["OK"]
  first := copies[0]
  return word(first[0]), views[0][0], labels[0][n]
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 0) == (4, 9, 79)
        assert observe(fn, 1) == (4, 9, 75)
        self.check_framed()

        bad = self.work / "bad.vive"
        bad.write_text(source.replace("  labels :=", "  data[0] = 8\n  labels :="))
        self.assert_rejected([VIVE, "check", bad], "live read span or reference")

    def test_byte_table_lengths(self):
        fn = self.export("""places: word
pub fn caller(left right:bytes, n index side) -> first last size
  on fail return 0 0 0
  let head:bytes
  if side != 0 then head = left[1,n]
  else head = right[1,n]
  width := n
  next := right[..width]
  rows := [head next]
  item := rows[index]
  width += 1
  longer := left[..width]
  tails:bytes[] := [longer next]
  part := tails[index]
  return item[0], part[part.len - 1], part.len
""", [BYTE, c.c_size_t, BYTE, c.c_size_t, WORD, WORD, WORD])
        left = (c.c_uint8 * 4)(1, 2, 3, 4)
        right = (c.c_uint8 * 4)(5, 6, 7, 8)
        for side in (0, 1):
            for n in (1, 2, 3):
                args = left, 4, right, 4, n
                assert observe(fn, *args, 0, side) == (2 if side else 6, left[n], n + 1)
                assert observe(fn, *args, 1, side) == (5, right[n - 1], n)
            assert observe(fn, left, 3, right, 4, 3, 0, side) == (0, 0, 0)

        fn = self.export("""places: word
fn pair(data:bytes, side):bytes@data
  if side != 0 then return data[1,2]
  return data[..2]
fn prefix(data:bytes, side):bytes@data
  if side != 0 then return data[..3]
  return data[..2]
pub fn caller(data:bytes, side index) -> first last size
  on fail return ..0
  pairs:bytes[] := [pair(data,side) pair(data,0)]
  parts:bytes[] := [prefix(data,side) pair(data,0)]
  item := pairs[index]
  part := parts[index]
  return item[0], part[part.len - 1], part.len
""", [BYTE, c.c_size_t, WORD, WORD])
        assert observe(fn, left, 2, 0, 0) == (1, 2, 2)
        assert observe(fn, left, 3, 1, 0) == (2, 3, 3)
        assert observe(fn, left, 3, 1, 1) == (1, 2, 2)
        assert observe(fn, left, 2, 1, 1) == (0, 0, 0)
        self.check_framed()

    def test_filtered_layout(self):
        (self.work / "byte_layouts.vive").write_text((CORE / "std/byte_layouts.vive").read_text())
        fn = self.export("""import byte_layouts (LECells)
places: word
arithmetic wrapping

fn choose(edit count:word, width:word):word
  count++
  return width

pub fn caller width -> calls, filtered, plain
  count a b:word := 0
  selected := choose(edit count, width)
  static for cell n _ in LECells
    static if n <= 4
      if selected == n then a = n
  selected = choose(edit count, width)
  static for cell n _ in LECells
    if selected == n then b = n
  return count a b
""", [WORD])
        self.check_framed()
        assert observe(fn, 4) == (2, 4, 4)
        assert observe(fn, 8) == (2, 0, 8)
        assert observe(fn, 3) == (2, 0, 0)

    def test_named_scalar_layout(self):
        (self.work / "byte_layouts.vive").write_text((CORE / "std/byte_layouts.vive").read_text())
        source = """import byte_layouts (BE24)
type Samples = BE24
packed Header Samples:u8[0]
record Counter repr C Samples:word[1] derive copy forget
arithmetic wrapping

fn flip(edit dst:mutbytes<u24be>)
  dst[0] ^= 1

pub fn caller(edit data:mutbytes, i sample:word) -> byte cell marker:word
  data.u24be[i] = sample
  flip(edit data.BE24[i,1])
  ctr:Counter := ..0
  ctr.Samples[0] = data.Header.Samples
  return data.u24be[@i], data.Samples[i], ctr.Samples[0]
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 6)(0x70, 0xaa, 0xbb)
        assert observe(fn, data, 6, 1, 0x123456) == (0xaabb12, 0x123457, 0x70)
        out = [WORD(999) for _ in range(3)]
        for length, index in [(5, 1), (6, (1 << 64) // 3 + 1)]:
            assert not fn(data, length, index, 0, *(c.byref(v) for v in out))
            assert bytes(data) == bytes.fromhex("70 aa bb 12 34 57")
            assert all(v.value == 999 for v in out)
        self.check_framed()

    def test_long_layout_chain_keeps_each_cut_and_final_order(self):
        chain = ".u16le.BE" * 65536
        self.source.write_text("type BE = bytes<u16be>\n"
                               f"pub fn caller(src:bytes):word => src.u24le[1..].bytes[1..]{chain}[1..][0]\n")
        run = subprocess.check_output([VIVE, "run", self.source, "caller", "hex:010203040506070809"])
        assert json.loads(run)["result"] == 0x0708
        self.check_framed("renderedViews")

        self.source.write_text(f"""type BE = bytes<u16be>
fn view(src:bytes, edit calls:word) -> out:bytes@src
  calls += 1
  return src[..]
pub fn caller(src:bytes):word
  calls := 0
  x := view(src, edit calls){chain}[1..][@1]
  return calls *% 1000 +% x
""")
        run = subprocess.check_output([VIVE, "run", self.source, "caller", "hex:aabb01020304"])
        assert json.loads(run)["result"] == 1000 + 0x0203
        self.check_framed("renderedViews")

    def test_raw_projection_can_receive_a_different_packed_order(self):
        source = """pub fn caller(input:bytes, i:word) -> whole raw_len raw_value cell_len cell_value:word
  src:bytes<u16be> := input
  base:bytes<u16le> := src.bytes
  octets:bytes<u16le> := src.bytes[i..]
  fields:bytes<u16le> := src[i..].bytes
  selected:bytes<u16le> := input.u16be[i..].bytes
  lane:bytes<u8> := input
  full:bytes<u16le> := lane[..].bytes
  guard full[0] == base[0] && selected[0] == fields[0]
  return base[0], octets.len, octets[0], fields.len, fields[0]
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD], outputs=5)
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
        self.assertEqual(observe(fn, data, 5, 1), (513, 2, 770, 1, 1027))
        self.check_framed("byteAuthority")
        self.source.write_text(source.replace("input.u16be[i..].bytes", "input.u16be[i..]"))
        self.assert_rejected([VIVE, "check", self.source], "Append .bytes")

    def test_editing_a_reinterpreted_window_keeps_the_byte_offset(self):
        fn = self.export("""pub fn caller(edit src:mutbytes<u16be>, i:word, accepted:bool)
  words:mutbytes<u16le> := edit src.bytes[i..]
  words[0] = 0x1234
  guard accepted
""", [BYTE, c.c_size_t, WORD, c.c_bool], outputs=0)
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
        self.assertFalse(fn(data, 5, 4, True))
        self.assertEqual(list(data), [1, 2, 3, 4, 5])
        self.assertFalse(fn(data, 5, 1, False))
        self.assertEqual(list(data), [1, 0x34, 0x12, 4, 5])
        self.check_framed("byteAuthority")

    def test_edit_layout_supplies_the_generic_window_type(self):
        fn = self.export("""type Window<T> = view<T>
fn bits<T:integer,I:integer>(x:Window<T>, n:I):word => I.bit_width +% word(x[0])
pub fn caller(edit a:mutbytes<u16le>, edit b:mutview<u8>, pick:bool) -> plain cut:word
  whole:mutbytes := if pick then edit a.bytes else b
  x := bits(whole,0)
  part:mutbytes := if pick then edit a.bytes[..] else b
  return x, bits(part,0)
""", [BYTE, c.c_size_t, BYTE, c.c_size_t, c.c_bool], outputs=2)
        a, b = (c.c_uint8 * 2)(4, 5), (c.c_uint8 * 1)(22)
        assert observe(fn, a, 2, b, 1, True) == (68, 68)
        assert observe(fn, a, 2, b, 1, False) == (86, 86)
        self.check_framed()

    def test_long_layout_choice_as_generic_input(self):
        chain = ".u16be.bytes" * 32768
        self.source.write_text(f"""type Data<T> = view<T>
fn read<T:integer>(x:Data<T>):word => word(x[0])
pub fn caller(a b:Data<u8>, pick:bool):word
  return read<u8>(if pick then a{chain}[..] else b)
""")
        run = subprocess.check_output([VIVE, "run", self.source, "caller", "hex:13", "hex:21", "true"])
        assert json.loads(run)["result"] == 19
        self.check_framed()

    def test_byte_measurements_keep_their_meaning_beside_layout_aliases(self):
        fn = self.export("""type len = bytes<u32be>
type stride = len
type capacity = len
type u16le = len

pub fn caller(data:bytes) -> count width value:word
  let items:buffer<u8>
  n := data.capacity.len
  zero := u8(0)
  buffer.repeat items n zero ?
  using items
  guard items.len == n && n <= items.capacity
  guard items[..].stride == 1
  return n, data.capacity.stride, data.u16le[1]
""", [BYTE, c.c_size_t])
        assert observe(fn, (c.c_uint8 * 9)(1, 2, 3, 4), 9) == (2, 4, 1027)
        self.check_framed()
        text = self.source.read_text()
        self.source.write_text(text.replace("guard items[..].stride == 1", "items[..].stride[0] = 1"))
        self.assert_rejected([VIVE, "check", self.source], "'stride' is a storage property")
        self.source.write_text(text.replace("data.u16le[1]", "data.len[1]"))
        self.assert_rejected([VIVE, "check", self.source], "'len' is a storage property", "distinct byte layout name")

    def test_scalar_octets(self):
        (self.work / "byte_layouts.vive").write_text((CORE / "std/byte_layouts.vive").read_text())
        fn = self.export("""import byte_layouts (BE24)
record Row repr C data:u8[7] derive copy forget
places: word
arithmetic wrapping

fn first(src:BE24) => src[0]
fn flip(edit dst:mutbytes<u24be>, value)
  dst[0] = value ^ 1
fn next(edit cursor) -> index
  index = cursor
  cursor += 1

pub fn caller(edit data:mutview<u8>, i) -> count size progress
  row:Row := ..0
  flip(edit row.data.BE24, first(data.BE24))
  data.BE24[0] = first(row.data.BE24)
  cells := data.BE24
  extent := cells.bytes.len
  cursor := i
  stride := data.BE24[next(edit cursor),1].stride
  return row.data.BE24.len, extent, stride + cursor
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 7).from_buffer_copy(bytes.fromhex("01 23 45 67 89 ab cd"))
        assert observe(fn, data, 7, 1) == (2, 7, 5)
        assert bytes(data) == bytes.fromhex("01 23 44 67 89 ab cd")
        out = [WORD(99) for _ in range(3)]
        assert not fn(data, 7, 2, *(c.byref(v) for v in out))
        assert bytes(data) == bytes.fromhex("01 23 45 67 89 ab cd")
        assert all(v.value == 99 for v in out)
        self.check_framed()

        self.source.write_text("""import byte_layouts (BE24)
fn head(src:BE24) -> value:word => src[0]
pub fn caller(src:&buffer<u8>, i:word) -> count stride sample:word
  raw := head(src.BE24[i,1])
  return src.BE24.len, src.BE24.stride, raw
""")
        self.check_framed()

    def test_named_packed_layout(self):
        (self.work / "wire_layout.vive").write_text(
            "pub packed Packet words:u32le Stamp:u16be[3]\npub packed Stamp low:u16be[1]\n")
        source = """import wire_layout (Packet, Stamp)
places: word
arithmetic wrapping
fn next(edit index) -> pos
  pos = index
  index += 1
fn read_stamp(stamp:Stamp) -> bits => stamp.low
pub fn caller(edit data:mutbytes<Packet>, i payload) -> bytes value visits
  cursor := i
  data.words[next(edit cursor)] = payload
  data.Stamp = data.Stamp.low ^ 0x0101
  stamp := read_stamp(data.bytes.Stamp[..])
  return data.len, data.words[i], stamp + cursor
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 5)()
        assert observe(fn, data, 5, 0, 0x12345678) == (5, 0x13345678, 0x5635)
        assert bytes(data) == b"\x78\x56\x34\x13\x01"
        out = [WORD(999) for _ in range(3)]
        assert not fn(data, 4, 0, 0x04030201, *(c.byref(v) for v in out))
        assert bytes(data) == b"\x01\x02\x03\x04\x01"
        assert not fn(data, 5, 1 << 62, 0, *(c.byref(v) for v in out))
        assert bytes(data) == b"\x01\x02\x03\x04\x01"
        assert all(v.value == 999 for v in out)
        self.check_framed()

        self.source.write_text("""import wire_layout (Packet)
pub fn caller(data:bytes):word => data.Packet.words.stride
""")
        self.check_framed()

    def test_packed_floats(self):
        (self.work / "byte_layouts.vive").write_text((CORE / "std/byte_layouts.vive").read_text())
        fn = self.export("""import byte_layouts (LEF32)
places: word
record Record repr C f32le:word[2] derive copy forget
fn next(edit i) -> at
  at = i
  i +%= 1
pub fn caller(edit data:mutbytes, order raw wide) -> a b c
  i := 1
  data.f32(order)[@next(edit i)] = f32.from_bits(raw)
  first := data.f32(order)[@1]
  data.f64be[@5] = f64.from_bits(wide)
  read data[5] f64be(second)
  write data[1] f32le(first)
  fields:Record := ..0
  fields.f32le[1] = i
  seen := fields.f32le[1]
  for x in data.LEF32
    seen ^= x.bits
  again := data.f32le[@1]
  return again.bits, second.bits, seen
""", [BYTE, c.c_size_t, WORD, WORD, WORD])
        data = (c.c_uint8 * 13)()
        for order, small, wide in [(0, 0x7fa00102, 0x8000000000000000), (3, 0x80000000, 0xfff0000000000042)]:
            expected = b"\0" + small.to_bytes(4, "little") + wide.to_bytes(8, "big")
            seen = 2
            for offset in (0, 4, 8):
                seen ^= int.from_bytes(expected[offset:offset + 4], "little")
            assert observe(fn, data, 13, order, small, wide) == (small, wide, seen)
            assert bytes(data) == expected
        # A short second field preserves the first, written big endian at byte one.
        data[:] = [0x66] * 13
        outputs = [WORD(4), WORD(5), WORD(6)]
        assert not fn(data, 12, 1, 0x3f800000, 7, *(c.byref(x) for x in outputs))
        assert bytes(data) == b"\x66\x3f\x80\0\0" + b"\x66" * 8
        assert [x.value for x in outputs] == [4, 5, 6]
        self.check_framed()

    def test_field_sequence_selects_layout_without_changing_direction(self):
        source = """family Transfer layout
  pub fn caller(edit data:mutbytes):word
    return {layout}_one(edit data)
  fn {layout}_one(edit data:mutbytes):word
    n := 7
    read data[0] {layout}(n)
    return n
instantiate Transfer u8
"""
        fn = self.export(source, [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 1)(2)
        assert observe(fn, data, 1) == (2,)
        assert data[0] == 2
        self.source.write_text(source.replace("read data[0] {layout}", "layout data[0] u8")
                               .replace("Transfer u8", "Transfer write"))
        self.assert_rejected([VIVE, "check", self.source], "S_SYNTAX")

    def test_endian_selector(self):
        fn = self.export("""type Octets = u8[]
pub fn caller(src:Octets, endian:word) -> offset field total:word
  read src[0] u8(start)
  value := src.u16(endian)[@start]
  sum := 0
  for item in src.u16be
    sum = sum +% item
  return start, value, sum
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 255)
        assert observe(fn, data, 5, 0) == (1, 0x0302, 0x0406)
        assert observe(fn, data, 5, 1) == (1, 0x0203, 0x0406)
        assert not fn(data, 2, 0, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))
        self.check_framed()

    def test_nested_access_order(self):
        fn = self.export("""fn next(edit n:word) -> i:word
  n += 1
  return 0
pub fn caller(first count endian:word) -> accepted visits value:word
  row:u8[8] := ..0
  write row[0] u32be(0x10203040)
  n := 0
  on fail return 0, n, 0
  row[first,count].u16le[@next(edit n)] += 1
  row.u32(endian)[1] = row.u32be[0]
  return 1, n, row.u32be[1]
""", [WORD, WORD, WORD])
        assert observe(fn, 1, 6, 1) == (1, 1, 0x10213040)
        assert observe(fn, 1, 6, 0) == (1, 1, 0x40302110)
        assert observe(fn, 1, 8, 1) == (0, 0, 0)
        assert observe(fn, 1, 1, 1) == (0, 1, 0)
        self.check_framed()

    def test_resident_update_keeps_the_selected_window(self):
        fn = self.export("""pub record Row repr C data:u8[6] derive copy forget
fn shift(edit i:word):word
  i +%= 1
  return 0
pub fn caller(edit rows:Row[2], edit i:word, lo stop:word):word
  on fail return 99
  rows[i].data[lo..=stop].u16be[shift(edit i)] +%= 3
  return i
""", [BYTE, c.POINTER(WORD), WORD, WORD])
        data = (c.c_uint8 * 12)(*range(12))
        i = WORD(0)
        assert observe(fn, data, c.byref(i), 2, 6)[0] == 99 and i.value == 0
        assert observe(fn, data, c.byref(i), 2, 3)[0] == 1 and i.value == 1
        assert list(data) == [0, 1, 2, 6, *range(4, 12)]
        self.check_framed()

    def test_ordered_window_update(self):
        source = """fn step(edit n:word, value:word):word
  n += 1
  return value
pub fn caller(edit data:mutbytes, start i first:word) -> accepted order result:word
  order = first
  on fail return 0, order, 0
  data[start..].u16(order)[step(edit order, i)] += step(edit order, 1)
  return 1, order, data[start..].u16(first)[i]
"""
        args = [BYTE, c.c_size_t, WORD, WORD, WORD]
        fn = self.export(source, args)
        data = (c.c_uint8 * 6)(0, 1, 2, 0x12, 0x34, 5)
        assert observe(fn, data, 6, 7, 1, 0) == (0, 0, 0)
        assert observe(fn, data, 6, 1, 2, 0) == (0, 1, 0)
        assert observe(fn, data, 6, 1, 1, 0) == (1, 2, 0x3413)
        assert observe(fn, data, 6, 1, 1, 1) == (1, 3, 0x1335)
        assert bytes(data) == bytes([0, 1, 2, 0x13, 0x35, 5])
        self.check_framed()
        store = self.export(source.replace("] += step", "] = step"), args)
        assert observe(store, data, 6, 1, 2, 0) == (0, 2, 0)
        assert observe(store, data, 6, 1, 1 << 63, 0) == (0, 1, 0)
        assert bytes(data) == bytes([0, 1, 2, 0x13, 0x35, 5])
        self.check_framed()


if __name__ == "__main__":
    unittest.main()
