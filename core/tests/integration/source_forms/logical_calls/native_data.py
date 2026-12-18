"""Native storage access, byte cursors and decoder results."""
import ctypes as c
import os
import unittest

from caller import BYTE, Caller, HERE, NATIVE, OUT, SOURCE, WORD, observe


class NativeData(Caller):
    def test_worker_types_resume_after_default_inputs(self):
        fn = self.export("""pub fn caller(n:word) -> out:word
  make := fn(x:word=1):array<word,1+2> => [x 2 3]
  read := fn(offset:word=1, row:array<word,1+2>):word => offset +% row[0]
  values := make(n)
  out = read(row:values)
""", [WORD])
        self.assertEqual(observe(fn, 7)[0], 8)
        self.check_framed("sourceEvaluation")

    def test_result_index(self):
        fn = self.export("""places: word
fn head(window:bytes):word => window[0]
pub fn caller(data:bytes, n) -> final total count
  index sum := ..0
  for i in ..n
    index = head(data[index,1])
    sum += index
  return index, sum, n
""", [BYTE, WORD, WORD])
        data = (c.c_uint8 * 3)(2, 0, 1)
        assert observe(fn, data, len(data), 4) == (2, 5, 4)

    def test_static_table(self):
        fn = self.export("""places: word
fn replace(edit data:mutbytes)
  data[0] = 23
pub fn caller(start index) -> first last size
  on fail return ..0
  initial:u8[6] := [2 3 5 7 11 13]
  let box:cell<u8[6]>
  cell.new box initial ?
  using box
  replace(edit box[start..])
  sources:bytes[] := [box]
  data := sources[0]
  rows:bytes[] := [static for i in [1 3 0] => data[start + i,2]]
  row := rows[index]
  return row[0], row[1], row.len
""", [WORD, WORD])
        assert observe(fn, 0, 0) == (3, 5, 2)
        assert observe(fn, 1, 1) == (11, 13, 2)
        assert observe(fn, 0, 2) == (23, 3, 2)
        assert observe(fn, 0, 3) == (0, 0, 0)
        # Row zero fits, but constructing the next window refuses.
        assert observe(fn, 2, 0) == (0, 0, 0)

    def test_window_expressions(self):
        fn = self.export("""places: word
fn first(src:bytes) -> n => src[0]
fn advance(edit pos) -> width
  pos +%= 1
  return 1

fn shifted [checked] (src:bytes, x) -> n
  return first(src[x + 1,1])

pub fn caller [wrapping] (src:bytes, val x) -> a b checked
  let result:word
  pos := x + 1
  on fail return 88, pos, 0
  if try invoke first(src[pos,advance(edit pos)],v)
    result = v
  else
    result = 99
  invoke first(src[..pos -% (x + 1)],base)?
  if try invoke shifted(src,x,shift)
    return result,base,shift
  else
    return result,base,0
""", [BYTE, c.c_size_t, WORD])
        packet = (c.c_uint8 * 3)(7, 8, 9)
        # The count mutates pos after the offset is read. The second window
        # uses that mutation. The last call uses the helper's checked addition.
        for x, expected in [(0, (8, 7, 8)), (1, (9, 7, 9)),
                            (2, (88, 4, 0)), (2**64 - 1, (7, 7, 0))]:
            assert observe(fn, packet, len(packet), x) == expected

    def test_imported_dimensions(self):
        (self.work / "tags.vive").write_text("pub codes Width = First=3 Last=7\n")
        (self.work / "tiles.vive").write_text("""import "tags.vive" (Width)
pub type Tile = u8[(Width::*.len + Width::First) * 2]
pub record Grid cells:Tile[(
  Width::*.len
)]
""")
        fn = self.export("import tiles as t\npub fn caller():word => sizeof<t.Grid>()\n", [])
        assert observe(fn)[0] == 20

    def test_layout_queries_keep_the_type_named_else(self):
        fn = self.export("""type `else` = u16
fn size<T>(n:word):word => sizeof<else>() +% sizeof<T>() +% n
pub fn caller(n:word) -> width alignment bits:word
  width = size<u8>(n)
  alignment = alignof<else>()
  type.bit_width bits `else`
""", [WORD])
        self.assertEqual(observe(fn, 5)[:3], (8, 2, 16))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_proc_layout_resolves_protected_alias_and_record(self):
        fn = self.export("""type `else` = u16
record `true` item:u32
pub proc caller in bits?:word bytes?:word ok = bits bytes err =
  type.bit_width bits `else`
  type.size bytes `true`
  return ok
end
""", [])
        self.assertEqual(observe(fn)[:2], (16, 4))

    def test_proc_layout_accepts_spaced_array_counts(self):
        fn = self.export("""codes Shape = Width=2
type Pair = u16[Shape :: Width]
pub proc caller in width?:word alignment?:word ok = width alignment err =
  type.size width Pair[(2 + 1)]
  type.align alignment array<u16,Shape :: Width * 3>
  return ok
end
""", [])
        self.assertEqual(observe(fn)[:2], (12, 2))

    def test_layout_count_binds_each_catalog_in_an_imported_fragment(self):
        (self.work / "shapes.vive").write_text("""type `else` = u32
codes K = A B C
pub fragment Measure(place n, syntax Arg)
  type.size(n, `else`[(K::*.len) * 10 + (Arg::*.len)])
""")
        fn = self.export("""import shapes (Measure)
type `else` = word
codes K = A B
pub fn caller() -> n:word
  expand Measure(n,K)
""", [])
        self.assertEqual(observe(fn)[0], 128)

    def test_supplied_borrowed_array_uses_the_callers_count(self):
        (self.work / "shapes.vive").write_text("""codes Shape = Width=8
pub family Build name T
  fn name(row:T):word => row.len
""")
        fn = self.export("""import shapes (Build)
codes Shape = Width=3
instantiate Build(width,&u8[Shape::Width+1])
pub fn caller() -> n:word
  row:u8[4] := [1,2,3,4]
  n = width(row)
""", [], outputs=1)
        self.assertEqual(observe(fn), (4,))

    def test_direct_counts_keep_their_source_sites(self):
        (self.work / "metrics.vive").write_text("pub fn size(a:word,b:word):word => a +% b\n")
        fn = self.export("""import metrics as type
codes K = A B
pub fn caller() -> n:word
  K:u8[1] := [0]
  xs:word[3] := [5,7,9]
  v := match 1
    1 => type.size(3,xs[K.`len`])
    _ => 0
  if try type.size(m,u8[K::*.len]) then type.size(n,u8[1+2])
  else n = 0
  match n
    3 => type.size n array<u8,K::*.len+3>
    _ => n = 0
  n +%= v
""", [])
        self.assertEqual(observe(fn)[0], 15)
        self.check_framed("sourceProgram")
        for body, issue in [
            ("type T = u8[(1 2)]\npub fn caller():word => sizeof<T>()",
             ":2:16: S_SYNTAX: keep the name or integer together"),
            ("signature Good(x:u8[K::B])\nsignature Bad(x:u8[K : : B])\n"
             "pub fn caller():word => 0",
             ":3:22: S_SYNTAX: use '::' to select a catalog member in an array count"),
            ("record Row derive copy forget\n  cells:u8[K::B + K::C]\n"
             "pub fn caller():word => sizeof<Row>()", ":3:19: S_SYNTAX: unknown code 'K::C'"),
            ("pub fn caller() -> n:word\n  type.size(n, array<u8,K::B / 0>)",
             ":3:25: S_SYNTAX: cannot evaluate array count 'K::B/0'"),
        ]:
            self.source.write_text("codes K = A B\n" + body + "\n")
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], issue)

    def test_grouped_counts_in_a_worker_and_traversal(self):
        fn = self.export("""codes K = A B
pub fn caller() -> n:word
  let pair:array<u8,K::*.len>, page:u8[(K::*.len)+2]
  pair = ..0
  page = ..0
  read := fn(p:&u8[K::*.len*2]):word
    return p.len
  s := read(&page)
  for item in pair where try type.size m array<u8,K::*.len+1>
    s +%= m
  n = s
""", [])
        self.assertEqual(observe(fn)[0], 10)
        self.check_framed("sourceProgram", "sourceTraversal")

    def test_generated_layout_reports_the_failing_code_reference(self):
        (self.work / "provider.vive").write_text("""codes K = A B
pub family Read Arg
  pub proc caller in n?:word ok = n err =
    type.size n u16[Arg::B + K::C]
    return ok
  end
""")
        self.source.write_text("""import provider (Read)
codes K = A B C
instantiate Read K
""")
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "provider.vive:4:30: S_SYNTAX: unknown code 'K::C'")

    def test_type_token_boundaries(self):
        fragment = """fragment Read(place dst)
  x4:word := 9
  dst = sizeof<u8[0x4]>() +% x4
pub fn caller() -> n:word
  expand Read(n)
"""
        assert observe(self.export(fragment, []))[0] == 13
        file = self.work / "split.vive"
        for source in (
            fragment.replace("0x4", "0 x4"),
            "fn read<T ag:ord>():word => sizeof<Tag>()\npub fn caller():word => read<u16>()",
            "signature Size<Tag:`o` rd>():word\nfn read:Size => sizeof<Tag>()\npub fn caller():word => read<u16>()",
            "pub fn caller():word => sizeof<u 8>()",
            "type MyType = u8\npub fn caller():word => sizeof<My Type>()",
            "pub fn caller(n:word):word => sizeof<u8[1 2]>() +% n",
            "type Row = u8[12+3]\npub fn caller(row:&array<u8,1 2+3>):word => row.len",
        ):
            file.write_text(source + "\n")
            self.assert_rejected([NATIVE, "export", file, "caller", "vive_caller"], "operator")

    def test_trailing_dimensions(self):
        fn = self.export("""places: word
codes Lane
  Lo
  Hi
type Pair = word[Lane::*.len]
type Window = word[]
type Grid = u16[3][2]
fn part(row:&word[2]) -> cells:word[]@row => row[..]
fn read(row:word[], Lane:word[]) -> selected => row[Lane.len-1]
fn flags(a b) -> out => a + b
pub fn caller(x y) -> value less width
  row:Pair := ..0
  row[0] = x
  row[1] = y
  let cells:Window
  cells = part(&row)
  sub := cells[0,1]
  first := read(cells, sub)
  observed := flags(first < cells[1], y > (x))
  return first, observed, sizeof<Pair>() + sizeof<Grid>()
""", [WORD, WORD])
        assert observe(fn, 7, 9) == (7, 2, 28)
        assert observe(fn, 9, 7) == (9, 0, 28)

        file = self.work / "bad.vive"
        for ty, nested in [("&word[]", "slice"), ("ref<word>[]", "reference")]:
            file.write_text(f"type Alias = {ty}\npub fn caller() -> size:word => sizeof<Alias>()\n")
            self.assert_rejected([NATIVE, "export", file, "caller", "vive_caller"], f"a borrowed {nested}")

    def test_indexed_static_rows(self):
        fn = self.export("""places: word
pub record Cell repr C left right:word derive copy forget
pub fn caller(rows:mutview<Cell>) -> first second cursor
  first second cursor = ..0
  on fail goto done
  static for src dst result in [
    rows[cursor].left rows[cursor].right first,
    rows[cursor].right rows[cursor].left second,
  ]
    static for from into in [src dst]
      result = from
      cursor += 1
      into = result
  done:
""", [OUT, c.c_size_t])
        rows = (WORD * 6)(5, 10, 8, 30, 0, 0)
        assert observe(fn, rows, 1) == (5, 0, 1)
        assert list(rows) == [5, 10, 8, 30, 0, 0]
        assert observe(fn, rows, 3) == (5, 5, 2)
        assert list(rows) == [5, 10, 8, 5, 5, 0]

    def test_imported_columns(self):
        (self.work / "bank.vive").write_text("""pub table A
  columns B_x:u8
  3
pub table A_B
  columns x tag:u16
  7 512
""")
        fn = self.export("""import bank (A as first, A_B as second)
pub fn caller(i:word) -> a b tag:word => first::B_x[i], second::x[i], second::tag[i]
""", [WORD])
        self.check_framed()
        assert observe(fn, 0) == (3, 7, 512)

    def test_imported_tables(self):
        fixtures = (HERE / "table_rows")
        (self.work / "data.vive").write_text((fixtures / "data.vive").read_text())
        fn = self.export((fixtures / "caller.vive").read_text(), [WORD])
        for index, expected in [(0, (2, 377, 120)), (1, (3, 26, 99)),
                                (2, (0, 0, 99)), (2**64 - 1, (0, 0, 99))]:
            assert observe(fn, index) == expected

    def test_nested_capacity(self):
        fn = self.export("""places: word
record Leaf cells:slots<word> used:word
record Branch leaf:Leaf
record Tree branch:Branch
fn sizes(tree:ref<Tree>) -> used live reserved
  return tree.branch.leaf.used, tree.branch.leaf.cells.len, tree.branch.leaf.cells.capacity
pub fn caller(n) -> used live reserved
  let cells:slots<word>, leaf:Leaf, branch:Branch, tree:Tree
  slots.init(cells, n) ?
  if n != 0
    marker := 1
    slots.put(cells, 0, marker) else empty
  tag := 4
  pack(leaf, cells, tag)
  pack(branch, leaf)
  pack(tree, branch)
  measured := 0
  with edit tree
    measured = tree.branch.leaf.used
  root := &tree
  invoke sizes(root, ..) else bad_root
  used +%= measured
  drop root, tree
  return
  bad_root:
  drop root, tree
  fail
  empty:
  drop(cells)
  fail
""", [WORD])
        for capacity in (0, 8):
            assert observe(fn, capacity) == (8, int(capacity != 0), capacity)

    def test_capacity_fields(self):
        fn = self.export("""places: word
type Backing<T> = slots<T>
record Stats len:word capacity:word
fn observe(table:ref<Backing<word>>, stats:ref<Stats>) -> stored reserved declared
  return table.len, table.capacity, stats.len + stats.capacity
pub fn caller(n) -> stored reserved declared
  let table:Backing<word>, stats:Stats
  slots.init(table, n) ?
  if n != 0
    value := 17
    slots.put(table, 0, value) else cleanup
  len, capacity := 40, 2
  pack(stats, ..)
  cells := &table
  counts := &stats
  invoke observe(cells, counts, ..) else borrowed
  drop counts, cells, stats, table
  return
  borrowed:
  drop counts, cells, stats
  cleanup:
  drop(table)
  fail
""", [WORD])
        for capacity in (0, 1, 8, 65):
            assert observe(fn, capacity) == (int(capacity != 0), capacity, 42)

    def test_partial_decoder(self):
        fn = self.export(f"""import "{os.path.relpath(HERE / 'read_uvarint.vive', self.work)}" (read_uvarint)
pub fn caller(src:bytes) -> width value accepted:word
  if try invoke read_uvarint(src, width, value) return width, value, 1
  return width, value, 0
""", [BYTE, c.c_size_t])
        for data, expected in [(b"", (0,0,0)), (b"\xf1", (2,1,0)), (b"\xfb\x12\x34", (5,0x1234,0)),
                               (b"\xf0\x01", (2,241,1)), (b"\xf8\x7f", (2,127,1))]:
            assert observe(fn, (c.c_uint8*len(data)).from_buffer_copy(data), len(data)) == expected

    def test_read_field_prefix(self):
        fn = self.export(f"""import "{os.path.relpath(SOURCE, self.work)}" (read_field_prefix)
pub fn caller(src:bytes) -> a b accepted:word
  at := 1
  if try invoke read_field_prefix(src, edit at, a, b) return a, b, 1
  return a, b, 0
""", [BYTE, c.c_size_t])
        data = (c.c_uint8 * 7)(0, 255, 255, 1, 2, 3, 4)
        for size in range(8):
            assert observe(fn, data, size) == (513 if size >= 5 else 91,
                                               1027 if size >= 7 else 92, size == 7)

    def test_partial_read_write(self):
        for writing in (False, True):
            source = os.path.relpath(SOURCE, self.work)
            ty = "mutbytes" if writing else "bytes"
            callee = "write_cursor" if writing else "read_cursor"
            results = "" if writing else ", first, second"
            observed = "at" if writing else "first *% 65536 +% second"
            fn = self.export(f"""import "{source}" ({callee})
pub fn caller(view:{ty}) -> observed cursor accepted:word
  at := 1
  accepted = 0
  if try invoke {callee}(view, edit at{results}) then accepted = 1
  return {observed}, at, accepted
""", [BYTE, c.c_size_t])
            for size in range(6):
                data = (c.c_uint8 * 5)(77, 7, 8, 9, 88)
                cursor = 4 if size >= 4 else 2 if size >= 2 else 1
                value = cursor if writing else (7 if size >= 2 else 91) * 65536 + (0x0809 if size >= 4 else 92)
                assert observe(fn, data, size) == (value, cursor, size >= 4)
                if writing:
                    assert list(data) == [77, 17 if size >= 2 else 7, 0 if size >= 4 else 8, 2 if size >= 4 else 9, 88]


if __name__ == "__main__":
    unittest.main()
