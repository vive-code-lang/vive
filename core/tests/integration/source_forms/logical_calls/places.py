"""Indexed places, selected receivers and lexical coordinates."""
import ctypes as c
import unittest

from caller import BYTE, Caller, WORD, observe


class Places(Caller):
    def test_field_and_fresh_method_place(self):
        fn = self.export("""struct Page view:word
namespace page for Page
fn read(page:ref<Page>) -> value:word
  guard page.view
  return page.view
namespace
fn caller(n:word) -> ok input out:word
  using page := Page(n)
  if try invoke page_read(&page, value: view)
    return 1 n view
  return 0 n 0
""", [WORD])
        assert observe(fn, 17) == (1, 17, 17)
        assert observe(fn, 0) == (0, 0, 0)
        self.check_framed()

    def test_indexed_methods(self):
        fn = self.export("""struct Cell value:word

fn advance(edit i:word) -> old:word
  old = i
  i +%= 1

fn Cell_value(c:&Cell) -> n:word = c.value + 10
fn write(edit c:Cell, n:word)
  c.value = n

fn caller(start:word) -> left right end:word
  let cells:Cell[2] = ..0
  i = start
  other = start ^ 1
  edit.call write cells other 20 ?
  cells[advance(edit i)?].write(advance(edit i)?)?
  return cells[0].value()?, cells[1].value, i

""", [WORD])
        assert observe(fn, 0) == (11, 20, 2)
        assert observe(fn, 1) == (30, 2, 3)
        self.check_framed()

    def test_tested_method(self):
        fn = self.export("""struct Inbox capacity attempts:word
struct Lane inbox:Inbox
namespace messages for Inbox
fn receive(edit inbox:Inbox, take msg:buffer<u8>) -> first:word ! msg
  inbox.attempts += 1
  guard msg.len <= inbox.capacity
  first = word(msg[0])
  drop(msg)

namespace
fn caller(index:word) -> attempts accepted value:word
  let lanes:Lane[2] = ..0
  lanes[0].inbox.capacity = 1
  let msg:buffer<u8>
  one := 1
  seed := u8(37)
  buffer.repeat msg one seed ?
  if !try invoke messages_receive(edit lanes[index].inbox, move msg, first)
    using msg
      return lanes[1].inbox.attempts, 0, word(msg[0])
  return lanes[0].inbox.attempts, 1, first
""", [WORD])
        assert observe(fn, 0) == (1, 1, 37)
        assert observe(fn, 1) == (1, 0, 37)
        assert observe(fn, 2) == (0, 0, 37)
        self.check_framed()

    def test_signed_coordinates(self):
        for policy in ("checked", "wrapping"):
            fn = self.export(f"""places: word
arithmetic {policy}
struct Row value:word
private fn pick(edit count, index:i8) -> selected:i8
  count += 1
  return index
private fn combine(cell:&Row, other) => cell.value + other
fn caller(i:i8) -> accepted value visits
  let cells:Row[129] = ..0
  visits = 0
  on fail return 0 0 visits
  cells[pick(edit visits, i)? + 1].value = 7
  item = cells[i + 1].value
  value = combine(&cells[i + 1], item)?
  accepted = 1
""", [c.c_int8])
            for i in range(-128, 128):
                assert observe(fn, i) == ((1, 14, 1) if -1 <= i < 127 else (0, 0, 1))
            self.check_framed()

    def test_computed_places(self):
        fn = self.export("""places: word
arithmetic wrapping
type LE16 = bytes<u16le>
struct Cursor index

private fn next(edit i) -> prior
  prior = i
  i++

fn caller(edit row:mutbytes, start) -> pos before after
  cursor := Cursor(start)
  place i = cursor.index, first = row[i], aligned = row.LE16[next(edit i)? + 1], second = row[i]
  place odd = row.u16le[@2 * i - 1], unused = row.u64le[@i + 100]
  snapshot = i
  i++
  first = 21
  second = 42
  aligned = 0x1234
  prior = odd
  odd = 0xabcd
  return snapshot prior aligned
""", [BYTE, c.c_size_t, WORD])
        for i in range(1, 4):
            row = (c.c_uint8 * (2 * i + 4))()
            assert observe(fn, row, len(row), i) == (i + 1, 0x3400, 0x12ab)
            assert bytes(row) == bytes(i) + bytes([21, 42]) + bytes(i - 1) + b"\xcd\xab\x12"
        self.check_framed()

    def test_indexed_places(self):
        fn = self.export("""struct Cell low high extra:word
private fn advance(edit low high:word, amount:word)
  low += amount
  high += 1

private fn mark(edit cell:Cell)
  cell.low = 12

fn caller(start:word) -> sum left right:word
  let cells:Cell[2] = ..0
  i = start
  place pending = cells[i], unused = cells[100]
  place cells[i](low high)
  extra = 2
  i = start ^ 1
  high = extra
  if i < 2
    let cells:Cell[2] = ..0
    let i:word = 9
    place current = pending, current(low high)
    low = 7
  for lane in ..2
    place ..cells[lane]
    for step in ..2
      advance(edit low high, lane + step)?
  let old:Cell[2]
  move cells old
  cells = ..0
  pending.mark()?
  if try invoke advance(.., amount: 1)
    return old[start].low + old[start].high, cells[0].low, cells[1].low
  fail
""", [WORD])
        assert observe(fn, 0) == (12, 13, 0)
        assert observe(fn, 1) == (14, 0, 13)
        self.check_framed()

    def test_nested_cursor(self):
        fn = self.export("""places: word
private step edit pos, col =>
  pos += 1
  return col

private read_first row:word[] => row[0]
private pick rows:slots<buffer<word>> edit pos, col =>
  if col >= 2 return read_first(&rows[step(edit pos, col - 2)?])?
  return rows[pos][step(..)?]

fn caller start col -> ok pos value
  using rows:slots<buffer<word>> = ..0
  slots.reserve rows 2 ?
  v = 81
  let data:buffer<word> = ..0
  using on fail data
    buffer.reserve data 1 ?
    buffer.put data v ?
    slots.put rows 0 data ?
  pos = start
  if try pick(rows pos col found)
    return 1 pos found
  return 0 pos 0
""", [WORD, WORD])
        assert observe(fn, 0, 0) == (1, 1, 81)
        # An inner refusal keeps the edit. A vacant outer slot skips it.
        assert observe(fn, 0, 1) == (0, 1, 0)
        assert observe(fn, 1, 0) == (0, 1, 0)
        # A marked buffer argument evaluates the supplied index once.
        assert observe(fn, 0, 2) == (1, 1, 81)
        assert observe(fn, 0, 3) == (0, 1, 0)
        self.check_framed()

    def test_indexed_header(self):
        fn = self.export("""places: word
struct Cell low high:word
signature edit: cells[which](low):Cell[2]
signature Chosen cells edit which:word
fn step ..Chosen
  which ^= 1
  low = 9

private fn read cells[j].high:Cell[2], j:word => high

fn caller start -> left right seen
  let cells:Cell[2] = ..0
  cells[1].high = 42
  which = start
  if try step(..)
    return cells[0].low, cells[1].low, read(cells, which)?
  return which, cells[0].low, cells[1].low
""", [WORD])
        assert observe(fn, 0) == (9, 0, 42)
        assert observe(fn, 1) == (0, 9, 0)
        # The refusal at the write keeps the edit that preceded it.
        assert observe(fn, 3) == (2, 0, 0)
        self.check_framed()

    def test_indexed_octets(self):
        fn = self.export("""places: word
type LE16 = bytes<u16le>
struct Initial LE16:u32[1]
struct Row data:u8[6] calls:word
type Holder = cell<Row>
signature edit: ..box:Holder

private next box =>
  before = calls
  box.calls += 1
  data[0] = 7
  return before

private change box saved =>
  data[2] = 0
  return saved

private apply box offset
  saved = data.LE16[next(..)?]
  data.LE16[next(..)?] += change(..)?
  data.u16be[@offset] = data.LE16[1]

private pack_count(edit value:word) =>
  value = value << 16
  return value

fn caller offset -> success value visits
  let row:Row = ..0
  let init:Initial[1] = ..0
  init[0].LE16[0] = 0x04030201
  row.data.u32le[0] = init[0].LE16[0]
  let box:Holder
  cell.new box row ?
  using box
  ok = 0
  if try apply(edit box, offset) then ok = 1
  snapshot = box.data.u32le[0]
  packed = box.calls.pack_count()? | box[0].data.u16be[@4]
  return ok snapshot packed
""", [WORD])
        assert observe(fn, 4) == (1, 0x06040207, 0x20604)
        assert observe(fn, 5) == (0, 0x06040207, 0x20000)
        self.check_framed()

    def test_byte_positions(self):
        fn = self.export("""places: word
type Half = bytes<u16be>
private next edit n =>
  before = n
  n += 1
  return before
private combine a b => a + b
private read row:Half => combine(row[@1] row[1])?

fn caller(edit data:mutbytes, pos) -> ok visits value
  i := 0
  on fail return 0, i, 0
  data.Half[@pos + next(edit i)?] += next(edit i)?
  return 1, i, read(data.Half)?
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
        assert observe(fn, data, 5, 4) == (0, 1, 0)
        assert observe(fn, data, 5, 1) == (1, 2, 0x0204 + 0x0404)
        assert bytes(data) == bytes([1, 2, 4, 4, 5])
        self.check_framed()

    def test_slot_header(self):
        fn = self.export("""places: word
struct Cell value:word
type Cells = slots<Cell>
private fn read_slot edit cells[i].value:Cells, i mode:word =>
  if !mode return 19
  if mode == 2
    slots.reserve cells 1 ?
    item := Cell(40)
    slots.put cells i item ?
  return value

fn caller mode -> present found used
  using cells:Cells = ..0
  if try read_slot cells 0 mode v return 1, v, mode
  return 0, 0, mode
""", [WORD])
        assert observe(fn, 0) == (1, 19, 0)
        assert observe(fn, 1) == (0, 0, 1)
        assert observe(fn, 2) == (1, 40, 2)
        self.check_framed()

    def test_indexed_edit(self):
        fn = self.export("""places: word
arithmetic wrapping
struct Pair points
mobile record Cache rows:slots<Pair> edits:word
fragment Bonus rows local {row}
  edit rows[0] as {row}_0?
    {row}_0.points += row_0

fn caller mode -> total edits_seen last
  using cache:Cache = ..0
  place ..cache
  slots.reserve rows 2 ?
  item := Pair(4)
  slots.put rows 0 item ?
  index = if mode then 0 else 1
  edit cache.rows[index] as row(points) -> score else refused
    index += 1
    let charge = fn()
      cache.edits = edits + 1
    charge()?
    points += mode
    guard mode == 2
    return points + index
  row_0 := 2
  expand Bonus cache.rows
  return rows[0].points, edits, score
  refused:
  return rows[0].points, edits, index
""", [WORD])
        assert observe(fn, 0) == (4, 0, 1)
        assert observe(fn, 1) == (5, 1, 1)
        assert observe(fn, 2) == (8, 1, 7)
        self.check_framed()

    def test_projected_capture(self):
        fn = self.export("""mobile record Holder values:word[2]
fn caller(start:word) -> result:word
  using box := Holder(..0)
  place box(values), selected = values[start]
  out = 0
  with edit box as ..
    let read = fn(i:word) -> n:word
      return selected + i
    let change = fn()
      selected += 1
    values[start] = 9
    change()?
    out = read(1)?
  return out
""", [WORD])
        assert observe(fn, 1)[0] == 11
        self.check_framed()


if __name__ == "__main__":
    unittest.main()
