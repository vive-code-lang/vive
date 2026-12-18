"""Traversal bounds, item bindings and paired collections."""
import ctypes as c
import unittest

from caller import BYTE, Caller, NATIVE, OUT, VIVE, WORD, observe


class Traversal(Caller):
    def test_traversal_mode_belongs_to_the_loop(self):
        fragment = """fragment Sum syntax item place dst data
  for set item in data
    dst +%= item
"""
        body = """pub fn caller(src:bytes) -> total final:word
  acc last:word := 0
  expand Sum(last, acc, src)
  return acc last
"""
        fn = self.export(fragment + body, [BYTE, c.c_size_t], outputs=2)
        self.check_framed("sourceTraversal")
        assert observe(fn, (c.c_uint8 * 2)(1, 2), 2) == (3, 2)
        supplied = fragment.replace("syntax item", "syntax mode syntax item").replace("for set", "for mode")
        for source in (
            supplied + body.replace("Sum(last", "Sum(set, last"),
            body.replace("expand Sum(last, acc, src)", "static for tag in [set]\n    for tag last in src\n      acc +%= last"),
        ):
            self.source.write_text(source)
            self.assert_rejected([VIVE, "check", self.source], "S_SYNTAX")

    def test_table_template_scope(self):
        bank = self.work / "bank.vive"
        fragment = """pub fragment Read syntax source key place total place tag
  for x in values.rows[key]
    total += x
  tag = source[key]
"""
        bank.write_text("table values u8 offsets starts u8\n  3 4\n  5\n" + fragment)
        fn = self.export("""import bank (Read)
table values u8 offsets starts u8
  80
  90
pub fn caller(key:word) -> total tag done:word
  total tag done = ..0
  on fail goto finish
  expand Read values key total tag
  done = 1
  finish:
""", [WORD])
        self.check_framed("sourceTraversal")
        assert observe(fn, 0) == (7, 80, 1)
        assert observe(fn, 1) == (5, 90, 1)
        assert observe(fn, 2) == (0, 0, 0)
        bank.write_text(fragment)
        self.assert_rejected([VIVE, "check", self.source], "'values' is not in the template")

    def test_table_row_imports(self):
        for name, rows in [("left", "1\n  2 3"), ("right", "4 5\n  6")]:
            (self.work / f"{name}.vive").write_text(
                f"pub table digits u8 offsets starts u8\n  {rows}\n")
        (self.work / "relay.vive").write_text("pub import left (digits as rows)\n")
        fn = self.export("""import relay (rows as a), right
table starts u8
  0 0 0
pub fn caller(key:word) -> x y done:word
  x y done = ..0
  on fail goto finish
  for digit in a.rows[key]
    x = x *% 10 +% digit
  for digit in right.digits.rows[key]
    y = y *% 10 +% digit
  done = 1
  finish:
""", [WORD])
        self.check_framed("sourceTraversal")
        assert observe(fn, 0) == (1, 45, 1)
        assert observe(fn, 1) == (23, 6, 1)
        assert observe(fn, 2) == (0, 0, 0)

    def test_table_row_items(self):
        fn = self.export("""table letters u8 offsets starts u8
  "xy"
  ""
  "abc"
pub fn caller(key:word) -> last total complete:word
  last, total, complete = 11, 0, 0
  on fail goto done
  for i, set last in letters.rows[key] where i != 1
    total += (i + 1) * last
    i = 90
  complete = 1
  done:
""", [WORD])
        self.check_framed("sourceTraversal")
        assert observe(fn, 0) == (121, 120, 1)
        assert observe(fn, 1) == (11, 0, 1)
        assert observe(fn, 2) == (99, 394, 1)
        assert observe(fn, 3) == (11, 0, 0)

    def test_paired_rows(self):
        source = """table cells u16 offsets starts u8
  2 4
  7
  8 3
pub fn caller(a b count:word) -> total last done:word
  total last done = 0, 9, 0
  on fail goto exit
  for i, x set last in cells.rows[a] cells.rows[b] over ..count
    total = total * 10 + x * last + i
  done = 1
  exit:
"""
        fn = self.export(source.replace(" over ..count", ""), [WORD] * 3)
        self.check_framed("sourceTraversal")
        assert observe(fn, 0, 2, 0) == (173, 3, 1)
        assert observe(fn, 0, 1, 0) == (0, 9, 0)
        fn = self.export(source, [WORD] * 3)
        self.check_framed("sourceTraversal")
        # Neither access may continue into the next row of the flat payload.
        assert observe(fn, 0, 1, 2) == (14, 7, 0)
        assert observe(fn, 1, 0, 2) == (14, 2, 0)
        assert observe(fn, 0, 1, 0) == (0, 9, 1)

    def test_captured_repeat(self):
        fn = self.export("""fn bound(edit calls:word, n:word):word
  calls +%= 1
  return n
pub fn caller(count:word) -> visits total calls:word
  visits total calls = ..0
  n := count
  repeat bound(edit calls, n)
    n = 0
    visits +%= 1
    if visits == 2 continue
    if visits == 4 break
    total +%= visits
""", [WORD])
        self.check_framed("sourceTraversal")
        assert observe(fn, 0) == (0, 0, 1)
        assert observe(fn, 3) == (3, 4, 1)
        assert observe(fn, 2**64 - 1) == (4, 4, 1)

    def test_inclusive_range(self):
        fn = self.export("""pub fn caller(first last:word, src:bytes) -> count:word sum:word first_two:word
  visits := 0
  total := 0
  for i in first..=last
    visits += 1
    total +%= i
    if i == 0 break
    i = 0
    continue
  pair := 0
  for x in src over ..=1
    pair += x
  return visits, total, pair
""", [WORD, WORD, BYTE, c.c_size_t])
        self.check_framed("sourceTraversal")
        data = (c.c_uint8 * 3)(3, 5, 9)
        top = (1 << 64) - 1
        assert observe(fn, 5, 4, data, 3) == (0, 0, 8)
        assert observe(fn, 4, 4, data, 3) == (1, 4, 8)
        assert observe(fn, top - 1, top, data, 3) == (2, top - 2, 8)

    def test_prefix_count(self):
        source = """record Bound value:word derive copy forget

fn grow [wrapping] (edit n:word) -> prior:word
  prior = n
  n += 1

pub fn caller [wrapping] (limit:word) -> count total left:word
  n := limit
  answer := 0
  for i in ..grow(edit n)
    answer += i
  row := Bound(n)
  bound := &row
  remaining := 71
  for i in ..bound.value
    remaining -= 1
  for i in ..0
    remaining = 0
  return n, answer, remaining
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 0) == (1, 0, 70)
        assert observe(fn, 4) == (5, 6, 66)
        self.check_framed()

    def test_paired_traversal(self):
        fn = self.export("""signature Rows left right:word[] edit out:mutview<word>

fn update ..Rows -> count total:word ! count total
  count total = ..0
  for i, a place target b in left out right
    if a == 0 continue
    i = 99
    b += a
    target = b
    count += 1
    total += target

pub fn caller ..Rows -> count total complete:word
  if try invoke update(..) then complete = 1
  else complete = 0
""", [OUT, c.c_size_t] * 3)
        left = (WORD * 3)(4, 0, 9)
        right = (WORD * 3)(2, 5, 8)
        out = (WORD * 3)(0, 99, 0)
        assert observe(fn, left, 3, right, 3, out, 3) == (2, 23, 1)
        assert list(out) == [6, 99, 17]
        out[0] = 0
        for a, b, n in [(2, 2, 1), (3, 1, 3), (0, 3, 0)]:
            assert observe(fn, left, a, right, b, out, n) == (0, 0, 0)
            assert list(out) == [0, 99, 17]
        self.check_framed()

        source = """type LE32 = bytes<u32le>
signature Rows edit dst:mutbytes src:bytes first limit skip:word

fn update [wrapping] ..Rows -> count total:word ! count total
  count total = ..0
  for i, place x place y in dst.u16be src.LE32 over first..limit
    if i == skip continue
    i = 0
    x += y
    count += 1
    total += x

pub fn caller ..Rows -> count total complete:word
  if try invoke update(..) then complete = 1
  else complete = 0
"""
        args = [BYTE, c.c_size_t] * 2 + [WORD] * 3
        fn = self.export(source, args)
        self.check_framed()
        dst = (c.c_uint8 * 5)(0, 1, 1, 2, 99)
        src = (c.c_uint8 * 8)(4, 0, 0, 0, 6, 0, 0, 0)
        assert observe(fn, dst, 5, src, 8, 0, 3, 2) == (2, 269, 1)
        assert observe(fn, dst, 5, src, 7, 0, 2, 2) == (1, 9, 0)
        assert bytes(dst) == bytes([0, 9, 1, 8, 99])
        large = 1 << 63
        assert observe(fn, dst, 5, src, 8, large, large + 1, large) == (0, 0, 1)
        assert observe(fn, dst, 5, src, 8, large, large + 1, 0) == (0, 0, 0)

        fn = self.export(source.replace(" over first..limit", ""), args)
        self.check_framed()
        assert observe(fn, dst, 5, src, 7, 0, 0, 1) == (0, 0, 0)
        assert observe(fn, dst, 5, src, 8, 0, 0, 2) == (2, 283, 1)
        assert bytes(dst) == bytes([0, 13, 1, 14, 99])

        bad = self.work / "mixed_range.vive"
        bad.write_text("""pub fn caller n b limit:word
  for i unused in n b..limit
    return
""")
        self.assert_rejected([NATIVE, bad], "numeric range needs a single binder")

    def test_collection_names(self):
        for head in ("src in src", "rows in &rows[..2]", "src, x y in rows src[..2]"):
            self.source.write_text(f"""record Row n:word derive copy forget
pub fn caller(src:bytes)
  rows := [Row(1), Row(2)]
  for {head}
    return
""")
            self.assert_rejected([VIVE, "check", self.source], "distinct index, item and collection names")

    def test_paired_windows(self):
        source = """record Row value:word derive copy forget
fn mark(edit trace:word, n:word):word
  trace = trace *% 10 +% n
  return n

pub fn caller(size:word) -> total trace ok:word
  total trace ok = ..0
  a:word[4] := .(2 4 6 8)
  b:Row[4] := [Row(10), Row(20), Row(30), Row(40)]
  on fail goto done
  for i, x y in a[mark(edit trace, 1),size] &b[mark(edit trace, 2)..]
    total += (i + 1) * (x + y.value)
  ok = 1
  done:
"""
        fn = self.export(source, [WORD])
        self.check_framed("sourceTraversal")
        assert observe(fn, 2) == (126, 12, 1)
        assert observe(fn, 1) == (0, 12, 0)
        assert observe(fn, 4) == (0, 1, 0)

        fn = self.export(source.replace("..]", "..] over ..mark(edit trace, 3)"), [WORD])
        self.check_framed("sourceTraversal")
        assert observe(fn, 1) == (34, 123, 0)
        assert observe(fn, 3) == (126, 123, 0)
        assert observe(fn, 4) == (0, 1, 0)

    def test_editable_window(self):
        fn = self.export("""pub fn caller(edit dst:mutbytes, src:bytes, n:word) -> count last ok:word
  count last ok = ..0
  on fail goto done
  for place x set last in edit dst[2,n].u16be src[..].u16le
    x = last
    count += 1
  ok = 1
  done:
""", [BYTE, c.c_size_t, BYTE, c.c_size_t, WORD])
        self.check_framed("sourceTraversal")
        dst = (c.c_uint8 * 7)(11, 22, 0, 0, 0, 0, 33)
        src = (c.c_uint8 * 4)(1, 2, 3, 4)
        assert observe(fn, dst, 7, src, 4, 2) == (0, 0, 0)
        assert list(dst) == [11, 22, 0, 0, 0, 0, 33]
        assert observe(fn, dst, 7, src, 4, 5) == (2, 1027, 1)
        assert list(dst) == [11, 22, 2, 1, 4, 3, 33]

    def test_filtered_traversal(self):
        fn = self.export("""pub record State repr C live:word derive copy forget
pub record Row repr C state(live):State value:word derive copy forget
signature Scan rows:Row[] edit where:mutbytes

fn update [wrapping] ..Scan -> n total:word ! n total
  n total = ..0
  let row:Row
  for i, set row(value) place cell in rows where.u16be over ..rows.len where row.live != 0
    i = 0
    if value == 0 break
    cell += value
    n += 1
    total += cell

pub fn caller ..Scan -> n total done:word
  if try invoke update(..) then done = 1
  else done = 0
""", [OUT, c.c_size_t, BYTE, c.c_size_t])
        self.check_framed()
        rows = (WORD * 8)(1, 7, 1, 9, 0, 5, 1, 0)
        dst = (c.c_uint8 * 4)(0, 1, 1, 0)
        assert observe(fn, rows, 4, dst, 4) == (2, 273, 1)
        rows[4] = 1
        assert observe(fn, rows, 4, dst, 4) == (2, 289, 0)
        assert bytes(dst) == bytes.fromhex("00 0f 01 12")

        fn = self.export("""fn choose n:word -> value:word
  if n == 0 fail
  return n + 1
pub fn caller a_1 a_2:bytes -> count total last:word ! count total last
  count total last = ..0
  static for k in [1 2]
    for where in a_{k} where try invoke choose(where, v)
      count += 1
      total += v
      last = v
""", [BYTE, c.c_size_t] * 2)
        self.check_framed()
        src = (c.c_uint8 * 3)(1, 0, 3)
        assert observe(fn, src, 3, src, 2) == (3, 8, 2)

    def test_indexed_array_inputs(self):
        fn = self.export("""pub record Row repr C values:word[2] derive copy forget
fn pick(edit calls:word, index:word):word
  calls += 1
  return index
pub fn caller edit dst:mutview<Row> src:view<word[2]> first limit:word -> count total done:word
  calls sum := ..0
  on fail return calls sum 0
  for place v x in edit dst[pick(edit calls, first)].values src[pick(edit calls, 0)] over ..limit
    v += x
    sum += v
  return calls sum 1
""", [OUT, WORD, OUT, WORD, WORD, WORD])
        self.check_framed("sourceTraversal")
        src = (WORD * 2)(2, 3)
        dst = (WORD * 4)(10, 20, 30, 40)
        assert observe(fn, dst, 2, src, 1, 2, 0) == (1, 0, 0)
        assert observe(fn, dst, 2, src, 1, 0, 0) == (2, 0, 1)
        assert observe(fn, dst, 2, src, 1, 0, 2) == (2, 35, 1)
        assert observe(fn, dst, 2, src, 1, 1, 3) == (2, 75, 0)
        assert tuple(dst) == (12, 23, 32, 43)

    def test_selected_place_traversal(self):
        fn = self.export("""pub record Entry repr C values:word[2] derive copy forget
pub fn caller [wrapping] edit rows:mutview<Entry> first limit:word -> index count sum:word
  i := first
  place row = rows[i]
  place values = row.values
  i = 0
  visits total := ..0
  for place v in values over ..limit
    v += 1
    visits++
  for x in row.values over ..limit
    total += x
  if visits != 0
    for x in values
      total += x
  return i visits total
""", [OUT, WORD, WORD, WORD])
        self.check_framed()
        rows = (WORD * 4)(2, 3, 5, 7)
        assert observe(fn, rows, 2, 1, 2) == (0, 2, 28)
        assert tuple(rows) == (2, 3, 6, 8)
        assert observe(fn, rows, 2, 0, 1) == (0, 1, 9)
        assert observe(fn, rows, 2, 9, 0) == (0, 0, 0)

    def test_place_traversal(self):
        source = """pub record Entry repr C values:word[2] derive copy forget
pub fn caller [wrapping] edit rows:mutview<Entry> first limit skip stop:word -> sum visits last:word
  total count value := ..0
  for i, place row in rows over first..limit
    if i >= skip continue
    guard i != stop
    value = i + 1
    i = 0
    row.values[1] += value
    total += row.values[1]
    count += 1
  return total count value
"""
        explicit = source.replace("for i, place row in rows over first..limit", "for i in first..limit\n    place row = rows[i]")
        opened = source.replace("place row in", "place row(values) in").replace("row.values", "values")
        lanes = (2, 10, 5, 20, 8, 30)
        partial = (2, 11, 5, 20, 8, 30)
        updated = (2, 11, 5, 22, 8, 33)
        kept = (999,) * 3
        for text in (explicit, source, opened):
            fn = self.export(text, [OUT, WORD, WORD, WORD, WORD, WORD])
            self.check_framed()
            for first, limit, skip, stop, ok, out, expected in [
                (0, 3, 9, 9, True, (66, 3, 3), updated),
                (0, 5, 3, 9, True, (66, 3, 3), updated),
                (1, 1, 9, 9, True, (0, 0, 0), lanes),
                (0, 5, 9, 1, False, kept, partial),
                (0, 5, 9, 9, False, kept, updated),
            ]:
                rows = (WORD * len(lanes))(*lanes)
                result = [WORD(v) for v in kept]
                assert fn(rows, 3, first, limit, skip, stop, *(c.byref(v) for v in result)) == ok
                assert tuple(v.value for v in result) == out
                assert tuple(rows) == expected

        self.source.write_text(source.replace("edit rows:mutview<Entry>", "rows:Entry[]"))
        self.assert_rejected([VIVE, "check", self.source], "read-only")

        # Dispatch on the value read from the place, including the floating layout.
        fn = self.export("""methods word_next as next, f32_next as double
fn word_next(x:word):word => x + 1
fn f32_next(x:f32):f32 => x + x
pub fn caller edit tags:mutbytes edit pairs:mutbytes<u16le> edit weights:mutbytes<f32le> -> a b c:word
  for place tag in tags
    tag = tag.next()
  for place pair in pairs
    pair = pair.next()
  for place weight in weights
    weight = weight.double()
  return tags.len pairs.len weights.len
""", [BYTE, WORD] * 3)
        self.check_framed()
        tags = (c.c_uint8 * 2)(0, 254)
        pairs = (c.c_uint8 * 5)(255, 0x12, 0x21, 0xac, 0xa5)
        weights = (c.c_uint8 * 4)(0, 0, 0x80, 0x3f)
        assert observe(fn, tags, 2, pairs, 5, weights, 4) == (2, 2, 1)
        assert bytes(tags) == bytes([1, 255])
        assert bytes(pairs) == bytes.fromhex("00 13 22 ac a5")
        assert bytes(weights) == bytes.fromhex("00 00 00 40")

    def test_traversal(self):
        fn = self.export("""type Id<T> = T
pub type Flags = Id<view<bool>>
pub fn caller [wrapping] (edit data:mutbytes, rows:Flags, first limit:word) -> sum last before:word
  v := 0
  for cell in data.u24be
    v += cell
  total := 0
  for i, v in data.u24be over first..limit
    if v == 0 break
    if i == 0 && data.len >= 6
      data.u24be[1] = 4
    total += v
  n := 0
  for i, flag in rows
    if flag
      data[i] = 7
      n += 1
  return total, n, v
""", [BYTE, c.c_size_t, BYTE, c.c_size_t, WORD, WORD])
        self.check_framed()
        data = (c.c_uint8 * 7)(0, 0, 3, 0, 0, 2, 88)
        flags = (c.c_uint8 * 2)(0, 1)
        assert observe(fn, data, 2, flags, 0, 5, 4) == (0, 0, 0)
        assert observe(fn, data, 7, flags, 0, 1, 2) == (2, 0, 5)
        assert observe(fn, data, 7, flags, 2, 0, 2) == (7, 1, 5)
        assert list(data) == [0, 7, 3, 0, 0, 4, 88]
        flags[:] = (1, 2)
        result = [WORD(99) for _ in range(3)]
        outputs = [c.byref(x) for x in result]
        assert not fn(data, 7, flags, 2, 0, 2, *outputs)
        assert data[0] == 7
        data[:] = (0, 0, 0, 0, 0, 6, 88)
        assert observe(fn, data, 7, flags, 0, 0, 3) == (0, 0, 6)
        data[2] = 1
        assert not fn(data, 7, flags, 0, 0, 3, *outputs)
        assert data[5] == 4  # The first edit survives the incomplete third cell.
        wrapped = (1 << 64) // 3 + 1
        assert not fn(data, 7, flags, 0, wrapped, wrapped + 1, *outputs)

        fn = self.export("""pub fn caller [wrapping] (src:bytes) -> hits misses total:word
  hits, misses, total = 0, 0, 0
  on fail goto short
  for x in src.u32le over 0x3fffffffffffffff..0x4000000000000001
    total += x
    hits += 1
    continue
    short:
    misses += 1
""", [BYTE, c.c_size_t])
        self.check_framed()
        assert observe(fn, data, 7) == (0, 2, 0)

        fn = self.export("""pub record Sample repr C value:word derive copy forget
fn observed(row:&Sample):word => row.value
pub fn caller(rows:Sample[]) -> sum visited saved:word
  row := 99
  value := 10
  total count := ..0
  for i, row(value) in &rows over ..rows.len
    if i == 1 continue
    total += observed(row) + value
  for row(..) in rows
    if value == 0 break
    count += 1
  return total, count, row + value
""", [OUT, c.c_size_t])
        self.check_framed()
        samples = (WORD * 4)(3, 10, 0, 7)
        assert observe(fn, samples, 4) == (20, 2, 109)
        # Just like a place declaration at the start of the loop body,
        # the opened name conflicts with a declaration in that same scope.
        bad = self.work / "duplicate.vive"
        text = self.source.read_text()
        bad.write_text(text.replace("    if value == 0 break", "    value := 1"))
        self.assert_rejected([VIVE, "check", bad], "duplicate local 'value'")

        fn = self.export("""pub record Row repr C key:word derive copy forget
fn seed(value:word):Row => Row(value)
pub fn caller(rows:Row[], first limit:word) -> last count result:word
  let row:Row
  if first != 0
    row = seed(100)
  else
    row = seed(50)
  place row(..)
  last count = 0 0
  on fail goto short
  for i, set row in rows over first..limit
    if key == 10 continue
    if key == 0 break
    last = i
    count += 1
  return last count key
  short:
  return last 99 key
""", [OUT, c.c_size_t, WORD, WORD])
        self.check_framed()
        assert observe(fn, samples, 4, 2, 1) == (0, 0, 100)
        assert observe(fn, samples, 4, 0, 9) == (0, 1, 0)
        assert observe(fn, samples, 4, 3, 9) == (3, 99, 7)


if __name__ == "__main__":
    unittest.main()
