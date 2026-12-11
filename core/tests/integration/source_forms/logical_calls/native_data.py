"""Native storage access, byte cursors and decoder results."""
import ctypes as c
import os
import unittest

from caller import BYTE, Caller, HERE, NATIVE, OUT, SOURCE, WORD, observe


class NativeData(Caller):
    def test_result_index(self):
        fn = self.export("""places: word
private fn head window:bytes => window[0]
fn caller data:bytes n -> final total count
  index sum = ..0
  for i in ..n
    index = head(data[index,1])?
    sum += index
  return index sum n
""", [BYTE, WORD, WORD])
        data = (c.c_uint8 * 3)(2, 0, 1)
        assert observe(fn, data, len(data), 4) == (2, 5, 4)

    def test_static_table(self):
        fn = self.export("""places: word
private replace edit data:mutbytes
  data[0] = 23
fn caller start index -> first last size
  on fail return ..0
  let initial:u8[6] = .(2 3 5 7 11 13)
  let box:cell<u8[6]>
  cell.new box initial ?
  using box
  replace(edit box[start..])?
  let sources:bytes[] = [box]
  data := sources[0]
  let rows:bytes[] = [static for i in [1 3 0] => data[start + i,2]]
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
fn first(src:bytes) -> n = src[0]?
fn advance(edit pos) -> width
  pos +%= 1
  return 1

fn shifted [checked] (src:bytes, x) -> n
  first(src[x + 1,1],n)?

fn caller [wrapping] (src:bytes, val x) -> a b checked
  pos = x + 1
  if try invoke first(src[pos,advance(edit pos)],v)
    result = v
  else
    result = 99
  invoke first(src[..pos -% (x + 1)],base)?
  if try shifted(src,x,shift)
    return result,base,shift
  else
    return result,base,0
""", [BYTE, c.c_size_t, WORD])
        packet = (c.c_uint8 * 3)(7, 8, 9)
        # The count mutates pos after the offset is read. The second window
        # uses that mutation. The last call uses the helper's checked addition.
        for x, expected in [(0, (8, 7, 8)), (1, (9, 7, 9)),
                            (2, (99, 7, 0)), (2**64 - 1, (7, 7, 0))]:
            assert observe(fn, packet, len(packet), x) == expected

    def test_literal_dimensions(self):
        (self.work / "blocks.vive").write_text("module blocks;\npub type Row = u16[0x1_0];\n")
        fn = self.export("""import blocks as b
fn caller(n:word):word = sizeof<b.Row>() +% sizeof<array<u8,1_6>>() +% n
""", [WORD])
        assert observe(fn, 1)[0] == 49
        self.check_framed()

    def test_grouped_dimensions(self):
        (self.work / "tiles.vive").write_text("module tiles;\npub type Tile = u8[(2+3)*4];\n")
        fn = self.export("""import tiles as t
codes Width = First Last
type Row = u16[(Width.len + 3) * 2]
struct Grid
  cells:Row[(Width.len + 1) * 2]
fn caller(n:word):word = sizeof<Grid>() +% sizeof<t.Tile>() +% n
""", [WORD])
        assert observe(fn, 1)[0] == 141
        self.check_framed()

    def test_braced_imported_dimensions(self):
        (self.work / "tags.vive").write_text("codes Width = First=3 Last=7\n")
        (self.work / "tiles.vive").write_text("""module tiles;
import "tags.vive";
pub type Tile = u8[(Width.len + Width::First) * 2];
pub record Grid { cells:Tile[Width.len]; }
""")
        fn = self.export("import tiles as t\nfn caller -> size:word = sizeof<t.Grid>()\n", [])
        assert observe(fn)[0] == 20

    def test_count_token_boundaries(self):
        file = self.work / "split.vive"
        for source in (
            "fn caller(n:word):word = sizeof<u8[1 2]>() +% n",
            "type Row = u8[12+3]\nfn caller(row:&array<u8,1 2+3>):word = row.len",
        ):
            file.write_text(source + "\n")
            self.assert_rejected([NATIVE, "export", file, "caller", "vive_caller"], "operator")

    def test_trailing_dimensions(self):
        fn = self.export("""places: word
codes Lane
  Lo
  Hi
end
type Pair = word[Lane.len]
type Window = word[]
type Grid = u16[3][2]
private fn part(row:&word[2]) -> cells:word[]@row = row[..]
private fn read(row:word[], Lane:word[]) -> selected = row[Lane.len-1]
private fn flags(a b) -> out = a + b
fn caller(x y) -> value less width
  let row:Pair = ..0
  row[0] = x
  row[1] = y
  let cells:Window
  cells = part(&row)?
  sub := cells[0,1]
  first := read(cells, sub)?
  observed := flags(first<cells[1], y>(x))?
  return first, observed, sizeof<Pair>() + sizeof<Grid>()
""", [WORD, WORD])
        assert observe(fn, 7, 9) == (7, 2, 28)
        assert observe(fn, 9, 7) == (9, 0, 28)

        file = self.work / "bad.vive"
        for ty, nested in [("&word[]", "slice"), ("ref<word>[]", "reference")]:
            file.write_text(f"type Alias = {ty}\nfn caller() -> size:word = sizeof<Alias>()\n")
            self.assert_rejected([NATIVE, "export", file, "caller", "vive_caller"], f"a borrowed {nested}")

    def test_indexed_static_rows(self):
        fn = self.export("""places: word
struct Cell left right
fn caller(rows:mutview<Cell>) -> first second cursor
  first second cursor = ..0
  on fail goto done
  static for src dst result in [
    rows[cursor].left rows[cursor].right first,
    rows[cursor].right rows[cursor].left second,
  ]
    static expand from into in [src dst]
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

    def test_imported_tables(self):
        fixtures = (HERE / "table_rows")
        (self.work / "data.vive").write_text((fixtures / "data.vive").read_text())
        fn = self.export((fixtures / "caller.vive").read_text(), [WORD])
        for index, expected in [(0, (2, 377, 120)), (1, (3, 26, 99)),
                                (2, (0, 0, 99)), (2**64 - 1, (0, 0, 99))]:
            assert observe(fn, index) == expected

    def test_nested_capacity(self):
        fn = self.export("""places: word
private record Leaf cells:slots<word> used:word
private record Branch leaf:Leaf
private record Tree branch:Branch
private fn sizes(tree:ref<Tree>) -> used live reserved
  return tree.branch.leaf.used, tree.branch.leaf.cells.len, tree.branch.leaf.cells.capacity
fn caller(n) -> used live reserved
  let cells:slots<word>, leaf:Leaf, branch:Branch, tree:Tree
  slots.init(cells, n) ?
  if n
    marker = 1
    slots.put(cells, 0, marker) else empty
  tag = 4
  pack(leaf, cells, tag)
  pack(branch, leaf)
  pack(tree, branch)
  measured = 0
  with edit tree
    measured = tree.branch.leaf.used
  root = &tree
  sizes(root, ..) else bad_root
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
private record Stats len:word capacity:word
private fn observe(table:ref<Backing<word>>, stats:ref<Stats>) -> stored reserved declared
  return table.len, table.capacity, stats.len + stats.capacity
fn caller(n) -> stored reserved declared
  let table:Backing<word>, stats:Stats
  slots.init(table, n) ?
  if n != 0
    value = 17
    slots.put(table, 0, value) else cleanup
  len, capacity = 40, 2
  pack(stats, ..)
  cells = &table
  counts = &stats
  observe(cells, counts, ..) else borrowed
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
        fn = self.export(f"""import {os.path.relpath(HERE / 'read_uvarint.vive', self.work)}
proc caller in src:bytes width?:word value?:word accepted?:word ok = width value accepted err =
  call read_uvarint src width value -> yes no
yes: set accepted 1
  return ok
no: set accepted 0
  return ok
end
""", [BYTE, c.c_size_t])
        for data, expected in [(b"", (0,0,0)), (b"\xf1", (2,1,0)), (b"\xfb\x12\x34", (5,0x1234,0)),
                               (b"\xf0\x01", (2,241,1)), (b"\xf8\x7f", (2,127,1))]:
            assert observe(fn, (c.c_uint8*len(data)).from_buffer_copy(data), len(data)) == expected

    def test_read_field_prefix(self):
        fn = self.export(f"""import {os.path.relpath(SOURCE, self.work)}
proc caller in src:bytes a?:word b?:word accepted?:word ok = a b accepted err =
  locals at:word
  set at 1
  call read_field_prefix src at a b -> yes no
yes: set accepted 1
  return ok
no: set accepted 0
  return ok
end
""", [BYTE, c.c_size_t])
        data = (c.c_uint8 * 7)(0, 255, 255, 1, 2, 3, 4)
        for size in range(8):
            assert observe(fn, data, size) == (513 if size >= 5 else 91,
                                               1027 if size >= 7 else 92, size == 7)

    def test_partial_read_write(self):
        for writing in (False, True):
            source = os.path.relpath(SOURCE, self.work)
            ty = "mutbytes" if writing else "bytes"
            operation = "write_cursor view at" if writing else "read_cursor view at first second"
            summarize = "set observed at" if writing else "mul observed first 65536\n  add observed observed second"
            locals_ = "" if writing else "  locals first:word second:word\n"
            fn = self.export(f"""import {source}
proc caller in view:{ty} observed?:word cursor?:word accepted?:word ok = observed cursor accepted err =
  locals at:word
{locals_}  set at 1
  call {operation} -> yes no
yes: set accepted 1
  jump done
no: set accepted 0
done: set cursor at
  {summarize}
  return ok
end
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
