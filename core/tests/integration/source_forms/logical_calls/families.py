"""Declaration families, statement fragments and code tables."""
import ctypes as c
import unittest

from caller import BYTE, Caller, HERE, NATIVE, OUT, VIVE, WORD, observe


class Families(Caller):
    def test_tabs_cannot_change_block_structure(self):
        fn = self.export("pub fn caller():word\n\t# hidden\n  /*\n\t*/ return\t7\n", [], outputs=1)
        self.assertEqual(observe(fn), (7,))
        for prefix in ("\t", " \t ", "\t  "):
            self.source.write_text(f"pub fn caller():word\n{prefix}return 7\n")
            self.assert_rejected([VIVE, "check", self.source], f":2:{prefix.index(chr(9))+1}:",
                                 "use spaces, not tabs, for indentation")

    def test_update_selected_places(self):
        fn = self.export("""record Cell value:word
pub fn caller(n:word) -> element field other:word
  cell := Cell(1)
  cells := [0, 7]
  static for dst in [cells[0], cell.value]
    dst +%= n
    dst *%= n
  return cells[0], cell.value, cells[1]
""", [WORD])
        assert observe(fn, 5) == (25, 30, 7)
        self.check_framed()
        self.source.write_text("""pub fn caller(n:word):word
  x := n
  static for op in [+%]
    x op= n
  return x
""")
        self.assert_rejected([VIVE, "check", self.source])

    def test_layout_queries(self):
        fn = self.export("""record Cell key:word mark:u8 derive copy forget

fn block_size<T>() -> n:word
  size := sizeof<T>()
  if size > alignof<T>() return size
  return 0

pub fn caller() -> compound scalar nested:word
  return block_size<Cell>(), block_size<u16>(), block_size<array<u32,2>>()
""", [])
        assert observe(fn) == (16, 0, 8)
        self.check_framed()

    def test_captured_annotations_keep_their_type_supplier(self):
        (self.work / "provider.vive").write_text("""type Marker = u8
pub fragment Supplied place dst syntax T n:T
  dst = word(n +% 1)
pub fragment Fixed place dst n:Marker=255
  dst = word(n +% 1)
""")
        fn = self.export("""import provider (Supplied, Fixed)
type Marker = u16
pub fn caller() -> wide narrow:word
  a b:word := 0
  expand Supplied(a, Marker, 255)
  expand Fixed(b)
  return a b
""", [], outputs=2)
        assert observe(fn) == (256, 0)

    def test_captured_worker_type_arguments_keep_their_scope(self):
        provider = self.work / "provider.vive"
        body = """pub fn size<I>(n:I):word => sizeof<I>()
pub family Sizes name worker Selected
  pub fn name(n:u8) -> own supplied expr:word
    using cells:u16[1] := [u16(n)]
    edit.call(size<Width>,cells,0,selected)?
    invoke size<Width>(n,x)?
    invoke worker(n,supplied)?
    return x *% 10 +% selected, supplied, size<Width>(n) *% 10 +% size<Selected>(n)
"""
        provider.write_text("type Width = u16\n" + body)
        fn = self.export("""import provider (Sizes,size)
type Width = u32
instantiate Sizes caller size<Width> Width
""", [c.c_uint8])
        assert observe(fn, 255) == (22, 4, 24)
        self.check_framed("sourceProgram", "sourceResidentEdit", "selectedLink")
        provider.write_text(body)
        self.assert_rejected([VIVE, "check", self.source], "'Width' is not in the template's defining scope")

    def test_grouped_count_keeps_each_catalog_scope(self):
        provider = self.work / "provider.vive"
        body = """pub family Sizes Arg
  pub fn remote():word => sizeof<u8[(K::*.len) * 10 + (Arg::*.len)]>()
  pub codes Counts
    columns row fallback:u8=Arg::*.len
    Both Arg::*.len
"""
        provider.write_text("codes K = A B\n" + body)
        fn = self.export("""import provider (Sizes)
codes K = X Y Z
instantiate Sizes K
pub fn caller() -> here there cells:word
  return sizeof<u8[(K::*.len) * 10 + (K::*.len)]>(), remote(), Counts::Both.row *% 10 +% Counts::Both.fallback
""", [])
        assert observe(fn) == (33, 23, 33)
        self.check_framed()
        provider.write_text(body)
        self.assert_rejected([VIVE, "check", self.source], "'K' is not in the template's defining scope")

    def test_imported_array_counts_and_prefix(self):
        client = "import provider (Read)\ntype prefix = u16\npub fn caller() -> n:word\n  expand Read(n)\n"
        provider = self.work / "provider.vive"
        provider.write_text("""type prefix = word
pub fragment Read(place dst)
  let cur:array<array<prefix,1+1>,prefix>
  xs:word[2] := [7,9]
  array.open cur xs
  using cur
  prefix.take cur dst ?
""")
        assert observe(self.export(client, []))[0] == 9
        self.check_framed("sourceProgram")
        for count in ("1/0", "u8(256)", "1+(Missing::*.len)"):
            message = ("'Missing' is not in the template's defining scope" if "Missing" in count
                       else f"cannot evaluate array count '{count}'")
            for body in (f"xs:word[{count}] := ..0\n  dst = xs.len", f"dst = sizeof<array<u8,{count}>>()"):
                provider.write_text(f"pub fragment Read(place dst)\n  {body}\n")
                self.assert_rejected([VIVE, "check", self.source], message)

    def test_literal_dimensions(self):
        (self.work / "blocks.vive").write_text("module blocks\npub type Row = u16[0x1_0]\n")
        fn = self.export("""import blocks as b
pub fn caller(n:word):word => sizeof<b.Row>() +% sizeof<array<u8,1_6>>() +% n
""", [WORD])
        assert observe(fn, 1)[0] == 49
        self.check_framed()

    def test_grouped_dimensions(self):
        (self.work / "tiles.vive").write_text("module tiles\npub type Tile = u8[(2\n+3)*4]\n")
        fn = self.export("""import tiles as t
codes Width = First Last
type Row = u16[(Width::*.len # ) [
+ 3) * 2]
record Grid
  cells:Row[(Width::*.len /* ) */
+ 1) * 2]
fn width(
  tile:&u8[
Width::*.len * 10]):word => tile.len
pub fn caller(n:word):word
  tile:t.Tile := ..0
  return sizeof<Grid>() +% width(&tile) +% n
""", [WORD])
        assert observe(fn, 1)[0] == 141
        self.check_framed()

    def test_named_literal_rows(self):
        rows = self.work / 'rows.vive'
        rows.write_text("""pub static table Measures
  expand left 1, (
expand, right, 3)
  /* ignore
static table Hidden
  */
  expand left 1
""")
        (self.work / 'metric.vive').write_text("""pub import rows (Measures)
pub record Pair left right:word derive copy forget
fragment AddMeasures place score place pair syntax collection
  static for _ value scale in collection
    score +%= pair.{value} *% scale
pub family Metric name collection
  fn name(left right:word) -> score:word
    score = 0
    pair := Pair(left,right)
    expand AddMeasures score pair collection
""")
        source = """import metric (Metric, Measures, Pair)
places: word
static codes Sample lookup sample_id
  static for i, _ _ _ in Measures
    (slot_{i}_low slot_{i}_at_{i})
instantiate Metric measure Measures
pub fn caller(n) -> forward reverse last
  chosen := sample_id("slot_2_at_2")
  forward = measure(n, 3)
  pair := Pair(3,n)
  reverse = 0
  static for _ item weight in Measures
    reverse +%= pair.{item} *% weight
  return forward reverse chosen
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 5) == (19, 21, 5)
        self.check_framed()

        (self.work / 'other.vive').write_text('pub static table Measures\n  right right 4\n')
        cases = [
            ('import other (Measures)\n' + source, "duplicate import selection 'Measures'"),
            ('codes Measures = a b\n' + source, "ambiguous collection 'Measures'"),
            (source.replace('_ item weight in', 'item weight in'), "has 3 columns, found 2 binders"),
            ('static table Broken\n  (left,\n1), right\n' + source, '3:5: S_SYNTAX: expected 2 columns in static table row, found 1'),
            ("fn read(n:word):word => n\npub fn caller(n:word):word => read((`..`))", "expected an identifier"),
            ("static table Steps\n  +% 1\n" + source, "expected a symbol, integer, or byte literal"),
            ("fragment Relay syntax gap=..\n  return gap\n" + source,
             "expected a name or literal as a template input"),
        ]
        for text, error in cases:
            file = self.work / 'caller.vive'
            file.write_text(text)
            self.assert_rejected([NATIVE, 'export', file, 'caller', 'vive_caller'], error)

    def test_generated_set_keeps_a_negative_member_separate(self):
        source = """family Sets()
  static k := word(2)
  pub fn caller() -> positive negative zero:word
    static n := i8(-2) in [k -2]
    guard i8(0) in [(k - 2)]
    return word(i8(2) in [k -2]), word(n), word(i8(0) in [k -2])
instantiate Sets()
"""
        assert observe(self.export(source, [])) == (1, 1, 0)
        self.check_framed("sourceProgram")

    def test_generated_rows_preserve_signed_values_and_widths(self):
        fn = self.export("""static table Additions =
  static high := u8.max
  high 1
  (i8( # keep the integer width
     -128), -1)
  (i8(10), 0)
pub fn caller():word
  total := 0
  static for x y in Additions
    static if y != 0
      total += word.from_bits(x +% y)
  return total
""", [])
        assert observe(fn)[0] == 127
        self.check_framed()
        for cell, message in [("u8(-1)", "outside u8"), ("1-1", "separate integer cells")]:
            self.source.write_text(f"static table Bad\n  {cell}\npub fn caller():word => 0\n")
            self.assert_rejected([VIVE, "check", self.source], message)

    def test_fragment_inputs(self):
        (self.work / "pair.vive").write_text("""pub fragment Pair(syntax T, place score, saved:T, left, last:word)
  ..body
  score = saved * 100 + left * 10 + last + left
""")
        source = """import pair (Pair)
places: word
fn step(edit n) -> value
  n += 1
  guard n != 3
  return n

pub fn caller(val n) -> state result good
  let sum:word
  on fail goto failed
  expand Pair(word, # )
sum, u8(n), step(edit n),
   step(edit n))
    n += 1
  return n, sum, 1
  failed:
  return n, 0, 0
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (6, 349, 1)
        assert observe(fn, 1) == (3, 0, 0)
        assert observe(fn, 2) == (3, 0, 0)
        assert observe(fn, 256) == (256, 0, 0)
        self.check_framed()

    def test_fragment_continuations(self):
        source = """fragment Use(syntax name, extra:word)
  return (
name +% extra)
pub fn caller(expand:word):word
  expand Use(expand,
  /* µ */ 3)
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 7)[0] == 10
        self.source.write_text(source.replace("3)", "missing)"))
        self.assert_rejected([VIVE, "check", self.source], "6:11: S_NAME: unknown place 'missing'")

    def test_fragment_owners(self):
        source = """type Words = ref<owner>
fn parcel(x:word) -> item:owner
  owner.from item x 3 ?
fn total(src:Words):word
  n := 0
  for value in src
    n +%= value
  return n
fragment Consume(item, place dst)
  using item
  dst = total(&item)
fragment Forward(place dst, block)
  expand Consume(move block, dst)
pub fn caller(x:word) -> left right good:word
  let a b:word
  pkg := parcel(x)
  expand Forward(a, move pkg)
  expand Consume parcel(x + 1) b
  return a, b, 1
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 70) == (73, 74, 1)
        self.check_framed()

        escaped = """record Box value:word derive copy forget
fragment Lend(item)
  return &item
fn box(value:word) -> b:Box => Box(value)
pub fn caller(source:&Box) -> ref:&Box@source
  expand Lend(box(source.value))
"""
        for text, diagnostic in [
            (source.replace("move pkg", "pkg"), "does not permit copying"),
            (source.replace("  expand Consume parcel", "  drop pkg\n  expand Consume parcel"), "not definitely live"),
            (escaped, "must derive from 'source'"),
        ]:
            file = self.source
            file.write_text(text)
            self.assert_rejected([VIVE, "check", file], diagnostic)

    def test_fragment_bodies(self):
        (self.work / "mutate.vive").write_text("""fragment Update(place xs, index, place item)
  x := index
  slots.take xs x item ?
  ..body
  slots.put xs x item ?
pub fragment EditPair(place xs, place low, place high)
  let key:word
  expand Seed [1 key]
  expand Update(xs, 0, low)
    expand Update(xs, key, high)
      ..body
pub fragment CopyRaw(syntax dst) local held
  locals held:word
  set held 1
  set dst held
fragment Seed(syntax pairs)
  static for (value, slot) in pairs
    slot = value
""")
        source = """import mutate (EditPair, CopyRaw)
places: word
pub fn caller(index) -> first second used
  let xs:slots<word>
  slots.init xs 2 ?
  on fail drop(xs)
  x, y := 10, 20
  slots.put xs 0 x ?
  slots.put xs 1 y ?
  expand EditPair xs x y
    x += index
    y += x
  n := xs.len
  slots.take xs 0 x ?
  slots.take xs 1 y ?
  drop(xs)
  return x, y, n
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 7) == (17, 37, 2)
        assert not fn(2**64 - 1, *(c.byref(WORD()) for _ in range(3)))
        tail = """fragment Step(place n)
  if n == 4
    n +%= 2
pub fn caller():word
  n := 4
  expand Step(n)
    n +%= 1
  return n
"""
        for text, diagnostic in [
            (tail, "selected no ..body"),
            (tail.replace("pub fn", "fragment Pass(place n)\n  expand Step(n)\n    ..body\npub fn")
                 .replace("  expand Step(n)\n    n", "  expand Pass(n)\n    n"), "selected no ..body"),
            (source.replace("x += index", "x += )"), "caller.vive:11:10:"),
            (source.replace("x += index\n    y += x", "/* empty */"), "expected an indented fragment body"),
            ("import mutate (CopyRaw)\nproc get in out?:word ok = out err =\n"
         "  expand CopyRaw(out)\n  return ok\nend\n", "mutate.vive:13:1: S_SYNTAX: use a fragment"),
            ("fragment Twice()\n  ..body\n  ..body\n", "only one ..body"),
        ]:
            file = self.source
            file.write_text(text)
            self.assert_rejected([VIVE, "check", file], diagnostic)

    def test_column_predicates(self):
        source = (HERE / "column_predicates.vive").read_text()
        fn = self.export(source, [OUT, c.c_size_t, WORD, WORD, WORD, WORD])
        self.check_framed()
        data = (WORD * 1)(9)
        assert observe(fn, data, 1, 3, 0, 9, 0) == (1, 1, 0)
        assert observe(fn, data, 1, 3, 0, 0, 1) == (0, 1, 1)
        assert observe(fn, data, 1, 3, 9, 9, 1) == (0, 0, 0)
        assert observe(fn, data, 1, 0, 9, 9, 1) == (1, 1, 0)

    def test_column_methods(self):
        source = (HERE / "column_methods.vive").read_text()
        fn = self.export(source, [WORD, WORD, WORD])
        self.check_framed()
        largest = 2**64 - 1
        assert observe(fn, 4, 5, 4) == (7, 5, 6)
        assert observe(fn, 4, 3, 4) == (2, 5, 4)
        assert observe(fn, 0, largest, 1) == (7, 1, largest)
        assert observe(fn, 4, largest, 5) == (99, 5, largest)
        invalid = self.work / "bad.vive"
        invalid.write_text("fn bad(x:word, y:word):bool\n  return all [x y] == x + 1\n")
        self.assert_rejected([VIVE, "check", invalid],
                             ":2:25: S_SYNTAX: parenthesize a complete predicate list")

    def test_fragment_locals(self):
        fn = self.export("""record Edge width delta:word derive copy forget
codes Offset = delta=2
fragment Add place dst term copy=term
  dst +%= copy
fragment Relay place dst term
  expand Add dst term
fragment Visit input:word static count place dst local selectedWidth
  static for size axis in [2 width]
    static limit := size
    row := Edge(input.bits[..count], Offset::
      delta)
    selectedWidth := row.{axis}
    delta := if selectedWidth != 0 then (row.
      delta) else 0
    for i in ..limit
      term := selectedWidth +% delta +% i
      expand Relay ..
      ..body
pub fn caller(start:word) -> total last kept:word
  i := start
  limit := 10
  delta := 20
  term := 30
  sum := 0
  static for bits in [8]
    expand Visit i bits sum
      i +%= limit
  return sum, i, delta +% term
""", [WORD])
        assert observe(fn, 0) == (1, 20, 50)
        assert observe(fn, 3) == (11, 23, 50)
        assert observe(fn, 259) == (11, 279, 50)
        self.check_framed()

    def test_fragment_modes(self):
        fn = self.export("""fn next(edit i:word):word
  i +%= 1
  return i

fragment Stamp(place dst, first, second:word, static base=10, combined:word=(first *% base +% second))
  dst = combined
  dst +%= first

fragment Deferred(place dst, enabled, syntax term)
  if enabled != 0
    dst = term +% term

pub fn caller(on:word) -> count first second:word
  i := 0
  rows:word[2] := [4 7]
  expand Stamp(rows[next(edit i)], next(edit i), next(edit i))
  expand Deferred rows[0] on (next(edit i))
  return i, rows[1], rows[0]
""", [WORD])
        assert observe(fn, 0) == (3, 25, 4)
        assert observe(fn, 1) == (5, 25, 9)
        self.check_framed()

    def test_forwarding_preserves_template_defaults(self):
        fn = self.export("""family Add(name, term=7, result=(term +% 2))
  fn name():word => result
instantiate Add(base, ..)

fragment Store(place dst, inc, value=inc, syntax total=(value +% inc))
  dst = total

pub fn caller(inc:word) -> a b c:word
  value := 101
  total := 205
  let dst:word
  expand Store(..)
  first := dst
  expand Store(.., value)
  return first, dst, base()
""", [WORD])
        assert observe(fn, 3) == (6, 101, 9)
        self.check_framed()

    def test_fragment_index(self):
        fn = self.export("""fragment Copy place target value
  target = value
pub fn caller(i:word) -> a b c:word
  rows:word[3] := [5 7 11]
  expand Copy rows[i +% 1] rows[i]
  return rows[0], rows[1], rows[2]
""", [WORD])
        assert observe(fn, 0) == (5, 5, 11)
        assert observe(fn, 1) == (5, 7, 7)

    def test_fragment_let_groups(self):
        fn = self.export("""fragment Both place dst src
  let a b:word, saved:word
  a = (src +%
    1)
  b = a
  saved = a +% b
  dst = saved
pub fn caller(n:word) -> first last kept:word
  saved := 100
  expand Both first n
  expand Both last first
  return first last saved
""", [WORD])
        assert observe(fn, 7) == (16, 34, 100)
        self.check_framed()

    def test_computed_offer_reads_fragment_types_and_selected_fields(self):
        (self.work / "metrics.vive").write_text("""pub record Bounds repr C start limit:word derive copy forget
pub record Page repr C bounds(start limit):Bounds tag:u8 derive copy forget
type Metric = u8
pub fragment Convert(place dst, page:Page)
  buffer.put(dst, Metric(page.start +% page.limit))?
""")
        fn = self.export("""import metrics (Bounds, Page, Convert)
pub fn caller(n:word):word
  Metric := fn(x:word):u8 => u8(x +% 1)
  on fail return 99
  page := Page(Bounds(n,17),2)
  using data := buffer.init<u8>(1)
  expand Convert(data,page)
  return word(data[0])
""", [WORD])
        assert [observe(fn, n)[0] for n in (17, 238, 239)] == [34, 255, 99]
        self.check_framed("sourceEvaluation")

    def test_worker_captures_primitive_destinations(self):
        fn = self.export("""pub fn caller(n:word):word
  using data := owner.from(4)
  row:word[2] := [3 5]
  x := 2
  update := fn(v:word):word
    set(x,v)
    array.exchange(row,0,x)?
    data[0] = v
    return x
  old := update(n)
  return old + row[0] + data[0]
""", [WORD], outputs=1)
        self.assertEqual(observe(fn, 7), (17,))
        self.check_framed("sourceEvaluation")

    def test_workers_construct_and_select_captured_aggregates(self):
        fn = self.export("""record Cell value:word derive copy forget
variant Choice = Empty | Full value:word derive copy forget
pub fn caller(n:word):word
  point := Cell(1)
  let choice:Choice
  choice = Empty()
  make := fn(v:word):word
    next := v +% 1
    item := v
    pack point item
    if next == 9 then fail
    inject choice Full next
    return 0
  ignored := make(n) or return point.value
  lo := 0
  hi := 0
  split := fn():word
    unpack point lo
    if try case(choice,Full,hi) return 0
    clear(choice)
    fail
  ignored = split()
  return lo +% hi
""", [WORD], outputs=1)
        self.assertEqual([observe(fn, n)[0] for n in (7, 8)], [15, 8])
        self.check_framed("sourceEvaluation")

    def test_spliced_worker_writes_captured_storage(self):
        fn = self.export("""fragment Insert(place mark, mode:word)
  app := fn(data:word):word
    ..body
    if data == 3 then fail
    return data
  seen := app(mode) or return mark
  mark +%= seen
pub fn caller(n:word):word
  using data := buffer.init<u8>(1)
  using rows:slots<word> := ..0
  slots.reserve(rows,1)?
  out := 40
  expand Insert(out,n)
    buffer.put(data,u8(n))?
    value := word(data[0]) + 1
    slots.put(rows,0,value)?
    out += rows[0]
  return out
""", [WORD], outputs=1)
        self.assertEqual([observe(fn, n)[0] for n in (1, 3, 256)], [43, 44, 40])
        self.check_framed("sourceEvaluation")

    def test_spliced_worker_keeps_the_callers_operands(self):
        (self.work / "provider.vive").write_text("""fn as_word(i:word):word => i
pub fragment Select(place dst, syntax addend)
  pick := fn(i:word):word
    ..body
    initial := i
    static for i in [addend]
      return initial + as_word(..)
  v := pick(i:dst) or return 8
  dst +%= v
""")
        source = """import provider (Select)
fn read_i(i:word):word => i
pub fn caller(tag:word):word
  i := 50
  x := 1
  expand Select(x,i)
    if tag == 1 return read_i(..)
    if tag == 2 fail
  return 100 + x
"""
        fn = self.export(source, [WORD], outputs=1)
        self.assertEqual([observe(fn, n)[0] for n in range(3)], [152, 151, 8])
        self.check_framed("sourceEvaluation")
        self.source.write_text(source.replace("  i := 50\n", "").replace("Select(x,i)", "Select(x,7)"))
        self.assert_rejected([VIVE, "check", self.source], "no visible place 'i'")

    def test_forwarded_columns_keep_each_lexical_selection(self):
        fn = self.export("""type Span8_8_8 = u8
type Span4_4_8 = u16
type Span16_4_8 = u32
fragment ReadSpan(place dst, syntax left, syntax right)
  static for key in [8]
    dst = sizeof<Span{left}_{right}_{key}>()
fragment Relay(place dst, syntax sent)
  static for key in [4]
    expand ReadSpan(dst,sent,key)
fragment Send(place dst)
  static for key in [16]
    expand Relay(dst,key)
pub fn caller() -> held mid late:word
  expand Send(held)
  static for key in [4]
    expand Relay(mid,key)
  static for key in [8]
    expand ReadSpan(late,key,key)
""", [], outputs=3)
        self.assertEqual(observe(fn), (4, 2, 1))
        self.check_framed()

    def test_relay_and_definition_keep_their_own_private_types(self):
        (self.work / "provider.vive").write_text("""type Cell = u64
pub fragment Read(place dst, syntax other)
  static for Which in [Cell]
    dst = word(other.bit_width) *% 100 +% word(Which.bit_width)
""")
        fn = self.export("""import provider (Read)
type Cell = u16
fragment Relay(place dst, syntax sent)
  static for Which in [u8]
    expand Read(dst,sent)
pub fn caller() -> dst:word
  static for Which in [Cell]
    expand Relay(dst,Which)
""", [], outputs=1)
        self.assertEqual(observe(fn), (1664,))
        self.check_framed("sourceProgram")

    def test_worker_and_caller_keep_their_own_static_columns(self):
        fn = self.export("""record Cell i:word derive copy forget
signature Input(i:word)
fragment Select(place dst)
  static for i in [40]
    take_one := fn(..Input):word
      return i
    dst = take_one(1)
fragment Visit(place dst)
  worker := fn(i:word):word
    ..body
    return i
  dst = worker(1)
pub fn caller(tag:word) -> first second third:word
  i := 50
  a b := 0 0
  expand Select(a)
  static for offset in [40]
    expand Visit(b)
      if tag == 1 return offset
    sum := fn(p(..):Cell):word => i + offset
    third = sum(Cell(1))
  first second = a b
""", [WORD])
        self.assertEqual(observe(fn, 0), (1, 1, 41))
        self.assertEqual(observe(fn, 1), (1, 40, 41))
        self.check_framed("sourceEvaluation")

    def test_generated_worker_uses_the_selected_input_names(self):
        fn = self.export("""signature Input(i:word)
signature Other(j:word)
signature Whole(i:word) -> result:word
record Cell i:word derive copy forget
static for offset in [40]
  fn column():word
    f := fn:Whole
      return i + offset
    return f(1)
family Build(i)
  fn field():word
    f := fn(box(..):Cell):word
      return i
    return f(Cell(1))
instantiate Build(40)
fragment Finish syntax x
  return x
fragment Pass syntax x
  expand Finish x
fragment Sum(place dst, syntax i)
  static for C in [Other, Input]
    f_{C} := fn(..C):word
      static for k in [2]
        expand Pass((`i` + k))
    dst +%= f_{C}(1)
pub fn caller() -> whole fieldSum mixed:word
  value := 36
  total := 0
  expand Sum(total, (value + 4))
  whole = column()
  fieldSum = field()
  mixed = total
""", [])
        self.assertEqual(observe(fn), (41, 1, 45))
        self.check_framed("sourceEvaluation")


    def test_worker_group_shadows_a_private_label_copied_through_a_list(self):
        fn = self.export("""record Item value:word derive copy forget
signature Data(value:word)
fragment Read(place dst, place item, syntax labels=[item])
  static for label in labels
    worker := fn(..{label}:Data):word => item.value + {label}.value
    dst = worker(3)
pub fn caller() -> same other kept:word
  source := Item(11)
  a := 0
  b := 0
  expand Read(a, source)
  expand Read(b, source, [peer])
  return a, b, source.value
""", [])
        self.assertEqual(observe(fn), (6, 14, 11))
        self.check_framed("sourceEvaluation")

    def test_worker_label_binds_only_the_operand_that_supplied_it(self):
        (self.work / "provider.vive").write_text("""pub record Item value:word derive copy forget
signature Data(value:word)
fn digits(..item:Data, ..label:Data, ..term:Data):word
  return item.value *% 10000 +% label.value *% 100 +% term.value
fragment Bind(place dst, place item, syntax term, syntax labels=[item])
  static for label in labels
    work := fn(..{label}:Data):word => digits(item.value,..,term.value)
    dst = work(3)
pub fragment Read(place dst, place item, syntax term, syntax labels)
  expand Bind(dst,item,term,labels)
pub fragment Own(place dst, place item, syntax term)
  expand Bind(dst,item,term)
""")
        fn = self.export("""import provider (Item,Read,Own)
fragment Client(place dst, place item)
  expand Read(dst,item,item,[item])
pub fn caller() -> direct indirect own:word
  item := Item(11)
  expand Read(direct,item,item,[item])
  expand Client(indirect,item)
  expand Own(own,item,item)
""", [])
        self.assertEqual(observe(fn), (110311, 110311, 30311))
        self.check_framed("sourceEvaluation")

    def test_range_follows_a_supplied_worker_label_through_a_fragment(self):
        fn = self.export("""fn digits(label term:word):word => label *% 100 +% term
fragment Deliver(syntax label, syntax term)
  return digits(..)
fragment Bind(syntax label, syntax term)
  work := fn({label}:word):word
    expand Deliver(..)
  return work(3)
pub fn caller():word
  item := 11
  expand Bind(item,item)
""", [], outputs=1)
        self.assertEqual(observe(fn), (311,))
        self.check_framed("sourceEvaluation")

    def test_worker_contract_in_a_cell_keeps_its_module(self):
        (self.work / "provider.vive").write_text("""pub signature Input(j:word)
pub fragment Read(place dst, syntax contract)
  static for (decl,i) in [(contract,40)]
    f := fn(..decl):word
      return i
    dst = f(1)
""")
        fn = self.export("""import provider (Read)
signature Input(i:word)
pub fn caller() -> out:word
  expand Read(out, Input)
""", [], outputs=1)
        self.assertEqual(observe(fn), (1,))

    def test_fragment_worker_suggests_the_written_input(self):
        source = """signature Args(`return`:word)
fragment Bump(place dst)
  `add` := fn(..row:Args):word
    row.`return` +%= 1
    return row.`return`
  dst = `add`(1)
pub fn caller() -> out:word
  expand Bump(out)
"""
        self.source.write_text(source)
        self.assert_rejected([VIVE, "check", self.source], "'row.`return`' is read-only", "'val `return`'")
        fn = self.export(source.replace("Args(`return`:word)", "Args(val `return`:word)"), [], outputs=1)
        self.assertEqual(observe(fn), (2,))

    def test_worker_roles_selected_by_the_caller(self):
        fn = self.export("""signature Args(i:word)
fragment Pick(place dst, syntax term, syntax roles)
  first := fn(i:word):word => i + term
  second := fn(..{roles}):word => i + term
  dst = first(1) + second(2)
pub fn caller(i:word) -> out:word
  expand Pick(out,i,Args)
""", [WORD], outputs=1)
        self.assertEqual(observe(fn, 50), (55,))
        self.check_framed("sourceEvaluation")

    def test_editor_result_and_supplied_block_keep_separate_places(self):
        fn = self.export("""fragment Read(place rows, place dst)
  edit rows[0] as item -> n:word ?
    ..body
    yield item + 3
  dst = n
pub fn caller(tag:word):word
  using rows:slots<word> := ..0
  slots.reserve rows 1 ?
  v := 4
  slots.put rows 0 v ?
  n := 50
  let result:word
  expand Read(rows,result)
    if tag == 1 return n
    if tag == 2 yield n
  return n + result
""", [WORD], outputs=1)
        self.assertEqual([observe(fn, n)[0] for n in range(3)], [57, 50, 100])
        self.check_framed("sourceProgram")

    def test_fragment_type_and_lexical_workers(self):
        (self.work / "metrics.vive").write_text("""type Metric = u8
pub fragment Convert(place dst, n)
  Metric := n
  dst = Metric(Metric)
""")
        fn = self.export("""import metrics (Convert)
fragment Bump(place dst, n)
  Metric := fn(x:word):u8 => u8(x +% 2)
  dst = Metric(n)
pub fn caller(n:word) -> converted inner outer:word
  Metric := fn(x:word):u8 => u8(x +% 1)
  let a b:u8
  expand Convert(a,n)
  expand Bump(b,n)
  c := Metric(n)
  return word(a), word(b), word(c)
""", [WORD])
        assert observe(fn, 17) == (17, 19, 18)
        self.check_framed("sourceEvaluation")

    def test_repeated_fragments(self):
        fn = self.export("""places: word
arithmetic wrapping
fragment Sum place dst item local tmp
  tmp := item + 1
  dst += tmp
fragment Pair place dst seed
  count := seed
  static for i in [1 1]
    expand Sum count i
  dst += count
pub fn caller(start) -> total left right
  total = start
  count, tmp := 8, 9
  static for n in [1 1 2]
    expand Pair total n
  return total, count, tmp
""", [WORD])
        assert observe(fn, 7) == (23, 8, 9)
        self.check_framed()

    def test_fragment_defaults_keep_authored_operators(self):
        source = """fragment Pick(place dst, syntax flag, static n=(if flag then i8(-1) else 0))
  static if n < 0
    dst = 7
pub fn caller() -> dst:word
  dst = 0
  expand Pick(dst,true)
"""
        assert observe(self.export(source, []))[0] == 7
        supplied = source.replace("if flag then", "flag true then").replace("Pick(dst,true)", "Pick(dst,if)")
        self.source.write_text(supplied)
        self.assert_rejected([VIVE, "check", self.source], "S_SYNTAX")

    def test_fragment_defaults(self):
        fn = self.export("""places: word
arithmetic wrapping

fragment Keep place dst term copy=term
  dst = copy

fragment Snapshot place dst place current saved again=saved later=(again + 1)
  current += 1
  expand Keep dst (saved + again + later)

pub fn caller(input) -> choices matches snapshot
  key := input
  choices matches = ..0
  static for weight tag in [1 0, 2 0, 4 1, 8 2, 16 1]
    if key == tag
      choices += weight
      if weight == 2 then key = 1
      if weight == 4 then key = 2
  static for value in [0 0 1]
    if input == value then matches += 1
  current := input
  expand Snapshot snapshot current current
""", [WORD])
        for n, expected in enumerate([(15, 2, 1), (12, 1, 4), (8, 0, 7), (0, 0, 10)]):
            assert observe(fn, n) == expected
        self.check_framed()

    def test_static_family_defaults(self):
        fn = self.export("""codes Cost = Step=3
family Move(name,static delta,static twice=(delta +% delta))
  pub fn {name}():word => word(twice)
instantiate Move(caller,(Cost::Step +% 1))
""", [])
        assert observe(fn)[0] == 8

    def test_family_defaults(self):
        fn = self.export("""family Sample operation
  places: word
  signature: tag:u8
  fn operation(n tag):word => if tag == 0 then n else n - 1
static for worker in [checked]
  instantiate Sample(
worker)
arithmetic wrapping
family Following
  fn later(n:word):word => n - 1
fn current(n:word):word => n - 1

namespace
  arithmetic checked
  instantiate Following(
  )
pub fn caller(n:word, tag:u8) -> inner outer inherited:word
  inner = word(tag)
  if try invoke checked(n, tag, hit)
    inner = hit
  outer = current(n)
  inherited = later(n)
""", [WORD, c.c_uint8])
        maximum = (1 << 64) - 1
        assert observe(fn, 0, 13) == (13, maximum, maximum)
        assert observe(fn, 2, 13) == (1, 1, 1)
        assert observe(fn, 2, 0) == (2, 1, 1)
        self.check_framed()

    def test_imported_family_policy(self):
        (self.work / "lexical.vive").write_text("""codes Method = wrapping=13
family Profile tag=0 T=word
  places: T
  pub fn fallback():word => tag
instantiate Profile Method::wrapping
arithmetic wrapping
pub family Following
  fn captured(n:word):word => n - 1
""")
        fn = self.export("""import lexical (Following, fallback)
places: word
instantiate Following
fn direct(n):word => n - 1
pub fn caller [wrapping] (n) -> ordinary inherited override
  ordinary = fallback()
  if try invoke direct(n, hit)
    ordinary = hit
  inherited = captured(n)
  override = n - 1
""", [WORD])
        maximum = (1 << 64) - 1
        assert observe(fn, 0) == (13, maximum, maximum)
        assert observe(fn, 3) == (2, 2, 2)
        self.check_framed()

    def test_ambient_mode(self):
        for prefix in ("arithmetic checked ambient\npub fn caller", "pub fn caller [wrapping ambient]"):
            self.source.write_text(f"{prefix} (x y:f64):f64 => x + y\n")
            self.check_framed()

    def test_inline_codes(self):
        (self.work / "lane.vive").write_text("""pub codes Lane = Left Right lookup
pub fn move_lane(x:word):word => x + Lane::Right
""")
        source = """codes Phase = Idle Wait = 7 Resume
import lane (Lane, move_lane)
record Page words:word[Lane::*.len]
pub fn caller(x:word) -> a b c:word
  return Phase::Resume, Lane::Left, move_lane(x)
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (8, 0, 4)
        self.check_framed()

    def test_grouped_code_assignments(self):
        source = """codes Phase lookup parse_phase by tag columns tag:bytes cost:u8
  (Idle= 0 Wait =1) (..) 7
  Resume "=" 9
pub fn caller() -> idle wait cost:word
  first := parse_phase("Idle")
  second := parse_phase("Wait")
  last := parse_phase("=")
  return first, second, Phase::cost[last]
"""
        assert observe(self.export(source, [])) == (0, 1, 9)
        self.check_framed()

    def test_code_masks(self):
        source = """places: word
codes Signal
  Idle Retry=6 Fatal=63
pub fn caller(active) -> errors enabled all
  errors = maskof(Signal, Retry, Fatal)
  enabled = active & maskof(Signal, Idle, Retry)
  all = maskof(Signal)
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 255) == (2**63 + 64, 65, 2**63 + 65)
        file = self.source
        file.write_text(source.replace("Fatal=63", "Fatal=64"))
        self.assert_rejected([VIVE, "check", file], "Signal::Fatal")

    def test_scalar_member_cells(self):
        source = """codes Mask columns high:word low:u8=u8.max
  Narrow u16.max
  Wide word.max
places: word
pub fn caller(row) -> high low size
  return Mask::high[row], Mask::low[row], Mask::*.len
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 0) == (65535, 255, 2)
        assert observe(fn, 1) == (2**64 - 1, 255, 2)
        self.source.write_text(source.replace("u8.max", "i8.min"))
        self.assert_rejected([VIVE, "check", self.source], "negative in an unsigned column")

    def test_fragment_target_precedes_local_row_selection(self):
        source = """fragment Add(place dst, syntax step)
  dst += step
fragment TimesTen(place dst, syntax step)
  dst += 10 * step
family Make(deliver)
  fn selected():word
    x := 9
    static for Add in [2 3]
      expand deliver(x, Add)
    return x
instantiate Make(TimesTen)
pub fn caller() -> literal supplied:word
  x := 9
  static for Add in [2 3]
    expand Add(x, Add)
  return x, selected()
"""
        assert observe(self.export(source, [], outputs=2)) == (14, 59)
        supplied = (source.replace("Make(deliver)", "Make(issue, deliver)")
                    .replace("expand deliver", "issue deliver")
                    .replace("Make(TimesTen)", "Make(expand, TimesTen)"))
        self.source.write_text(supplied)
        self.assert_rejected([VIVE, "check", self.source], "write 'expand' directly")

    def test_lexical_columns_in_a_generated_catalog(self):
        source = """family Make(rows, part=tic)
  static codes Wire
    static for tag value in rows
      Item_{tag}=value
instantiate Make([First 3, Last 4])
pub fn caller():word => Wire::Item_First * 10 + Wire::Item_Last
"""
        assert observe(self.export(source, [], outputs=1)) == (34,)
        for header, reason in (
            ("static for {tag} value", "distinct static columns"),
            ("sta{part} for tag value", "inconsistent code row indentation"),
        ):
            with self.subTest(header=header):
                self.source.write_text(source.replace("static for tag value", header))
                self.assert_rejected([VIVE, "check", self.source], reason)

    def test_row_cannot_supply_a_static_directive(self):
        self.source.write_text("""pub fn caller():word
  sum := 0
  static for key in [for]
    static key n in [3 4]
      sum += n
  return sum
""")
        self.assert_rejected([VIVE, "check", self.source], "literal static directive")

    def test_static_code_inputs_keep_their_type_until_numbering(self):
        source = """static codes Wire
  static last := u8.max
  Last=last
  static wrapped := last +% 1
  First=wrapped
  static next := last +% 2
  Next=next
pub fn caller() -> first last next:word
  return Wire::First, Wire::Last, Wire::Next
"""
        assert observe(self.export(source, [])) == (0, 255, 1)

    def test_explicit_code_limit_and_successor(self):
        source = """codes Edge = Prefix=u8.max Next Last=word.max
places: word
pub fn caller() -> low next high
  return Edge::Prefix, Edge::Next, Edge::Last
"""
        assert observe(self.export(source, [])) == (255, 256, 2**64 - 1)
        self.source.write_text(source.replace("Last=word.max", "Last=word.max Overflow"))
        self.assert_rejected([VIVE, "check", self.source], "exceeds a word")

    def test_member_columns(self):
        (self.work / "meter.vive").write_text("""pub codes Mode columns cost:word ratio:f32 label:bytes
  Idle 0x8000000000000007 1.5 "rest"
  Busy 11 0.25 "run"
codes Fee = Basic=19 Full=23
pub codes DevicePrice columns cost:word<Fee>
  Idle Basic
  Hold Full
pub codes Status = Missing
""")
        header = """import meter (Mode, DevicePrice as Price, Status)
places: word
record Current cost:word derive copy forget
"""
        source = header + """pub fn caller(input) -> a b c
  Idle := Current(input)
  Mode_cost:word[1] := ..0
  guard Mode_cost[0] == 0
  rate := Mode::Busy.ratio
  text := Mode::Busy.label
  extra := 0
  static for item in [Busy]
    extra += Mode::{item}.cost
  return Mode::Idle.cost + Price::Idle.cost + Idle.cost, rate.bits, text.len + Price::Hold.cost + extra
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 4) == (2**63 + 30, 0x3e800000, 37)
        self.check_framed()
        file = self.source
        # Missing has the same ordinal as both Idle members.
        for expr in ("Idle.cost", "::Idle.cost", "Missing.cost", "Status::Missing.cost", "Mode::Missing.cost"):
            file.write_text(header + "pub fn caller():word => " + expr + "\n")
            self.assert_rejected([NATIVE, "export", file, "caller", "vive_caller"], f"{file}:4:")

    def test_explicit_catalog_and_local_fields(self):
        fn = self.export("""codes Book columns cost:u8
  len 3
  cost 4
codes Small = Item=7
record Local len:word cost:word[2] derive copy forget
pub fn caller(i:word):word
  Book := Local(7, [19,22])
  guard Book::len == 0 && Book::cost == 1
  guard Book::*.len == 2 && Book.len == 7
  static for cell in [Book::cost[Small::*.len]]
    guard cell == 4
  return Book::cost[i] * 100 + Book.cost[i]
""", [WORD])
        assert observe(fn, 0)[0] == 319
        assert observe(fn, 1)[0] == 422
        assert not fn(2, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed()
        self.source.write_text('codes Book columns cost:bytes\n  Hit "xyz"\n'
                               'table Book\n  columns cost:u16\n  2\n')
        self.assert_rejected([VIVE, "check", self.source], "duplicate column 'Book::cost'")

    def test_wide_grouped_catalog(self):
        width = 131072
        names = " ".join(f"k{i}" for i in range(width))
        fn = self.export(f"""codes Book
  columns {names}:bytes=..
  Hit ("a" .. "c"){" x" * (width - 2)}
pub fn caller() -> first next last:word
  return Book::Hit.k0.len, Book::Hit.k1.len, Book::Hit.k{width - 1}.len
""", [])
        assert observe(fn) == (5, 1, 3)

    def test_indexed_columns(self):
        (self.work / "books.vive").write_text(r"""pub codes DeviceBook columns code_text:bytes u8:u8 code_cost:u8 bits:u8=4
  Red "A\0" 12 1
  Blue "X" 21 2
pub codes DeviceBook_code columns text:bytes cost:u16
  Red "abc" 10
  Blue "" 20
pub table DeviceBook_code_cost u16
  100 200
""")
        fn = self.export("""import books (DeviceBook as Book, DeviceBook_code, DeviceBook_code_cost)
places: word
fn byte_length(data:bytes):word => data.len
fn step(edit n) -> index
  index = n
  n +%= 1
pub fn caller(i) -> first second last
  n := i
  DeviceBook := "ab"
  guard Book::Red.code_text.u16le[..][0] == 65
  guard byte_length(nameof(Book, Book::Red)[1..]) == 2
  guard Book::bits[i] == 4
  guard Book::code_cost[i] + DeviceBook_code::cost[i] + DeviceBook_code_cost[i] == 111 * (i + 1)
  left := byte_length(Book::code_text[step(edit n)][..])
  return left, DeviceBook_code::text[i].len, n + DeviceBook.u8[i]
""", [WORD])
        assert observe(fn, 0) == (2, 3, 98)
        assert observe(fn, 1) == (1, 0, 100)
        assert not fn(2, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed()

    def test_spelling_ranges(self):
        fn = self.export("""codes Role = Write=10 Read=7 Idle=4
codes Edge = Low High=0xffffffffffffffff
pub fn caller(i edge:word) -> first size last:word
  name := nameof(Role, i)
  boundary := nameof(Edge, edge)
  return name[0], name.len, boundary[0]
""", [WORD, WORD])
        assert observe(fn, 10, 2**64 - 1) == (ord("W"), 5, ord("H"))
        assert observe(fn, 4, 0) == (ord("I"), 4, ord("L"))
        for i, edge in [(3, 0), (5, 0), (4, 1)]:
            assert not fn(i, edge, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed()

    def test_sparse_spelling_offsets_can_exceed_the_largest_tag(self):
        fn = self.export(f"""codes Wire = Z=9 {"X" * 253}Y=1 A
pub fn caller(tag:word) -> size first last:word
  text := nameof(Wire, tag)
  return text.len, text[0], text[text.len - 1]
""", [WORD])
        assert observe(fn, 1) == (254, ord("X"), ord("Y"))
        assert observe(fn, 9) == (1, ord("Z"), ord("Z"))
        assert not fn(3, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed()

    def test_member_masks(self):
        source = """places: word
codes Signal = Read=2 mask=63
codes Attr columns mask:u32
  Red 19
record Row mask:word derive copy forget
pub fn caller(input) -> ordinal selected both
  row := Row(input)
  bits := Signal::mask.mask | Attr::Red.mask
  static for item in [Read]
    bits |= Signal::{item}.mask
  return Signal::mask, bits, (Attr::mask[Attr::Red] +% Attr::Red.`mask`) ^ row.mask
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 14) == (63, 2**63 + 5, 38 ^ 14)
        self.check_framed()
        file = self.source
        self.assert_rejected([NATIVE, "export", file, "Attr.mask", "vive_mask"], "private procedure")
        file.write_text(source.replace("mask=63", "mask=64"))
        self.assert_rejected([NATIVE, "export", file, "caller", "vive_caller"],
                             "'Signal::mask' does not fit a word mask")

    def test_static_index_arithmetic(self):
        fn = self.export("""static for i, offset in 1..4
  fn add_{i}(x:word):word => x +% offset
codes Cycle = First Second Third
places: word
pub fn caller(x) -> sum last input
  total := 0
  let value:word
  static for f in [add_]
    static for i in ..3
      value = f{(i - 1
        + Cycle::*.len) % Cycle::*.len}(x)
      total +%= value
  static for i in 4..2
    total = {(1 / 0)}
  return total, value, x
""", [WORD])
        for x in (0, 5, 2**64-1):
            assert observe(fn, x) == ((3*x+6) % 2**64, (x+2) % 2**64, x)
        bad = self.work / "negative.vive"
        bad.write_text("fn negative():word => {(0 - 1)}\n")
        self.assert_rejected([VIVE, "check", bad], "unsigned word")

    def test_substitutions_cannot_create_a_static_directive(self):
        self.source.write_text("""pub fn caller() -> n:word
  n = 1
  static for suffix in [f]
    static i{suffix} true
      n = 2
""")
        self.assert_rejected([VIVE, "check", self.source], "literal static directive")
        self.source.write_text("""fragment Set(place dst, syntax op)
  static temp op 3
  dst = word(temp)
pub fn caller() -> n:word
  static temp := 2
  expand Set(n,:=)
  n = n +% word(temp)
""")
        self.assert_rejected([VIVE, "check", self.source], "S_SYNTAX")

    def test_static_copies_keep_argument_gaps(self):
        source = """fn g<T>(v:T):word => sizeof<T>()
fn add(a b:word):word => a +% b
pub fn caller(x:word):word
  total := 0
  static for i in [4 5]
    static if 1 == 1
      total +%= add(
x i)
      total +%= (
g<word>(x))
  return total
"""
        assert observe(self.export(source, [WORD]), 7)[0] == 39
        self.source.write_text(source.replace("g<word>", "g <word>"))
        self.assert_rejected([VIVE, "check", self.source], "comparison operators require explicit grouping")

    def test_template_group_boundaries(self):
        source = """asm fragment Byte
  .byte '(
asm fragment Block
  instructions
    ..body
family Build(Name, instructions)
  asm fn unused()
    target x86_64
    expand Block
      .byte '(
      static if false
        expand Missing
  end
  pub fn Name(x:word):word
    if x != 0
      return x
    else
      return (
instructions)
instantiate Build(caller, 17)
"""
        assert observe(self.export(source, [WORD]), 0)[0] == 17
        self.source.write_text(source.replace("Name(x:word)", "Name(x:word # )"))
        self.assert_rejected([VIVE, "check", self.source], ":14:1: S_SYNTAX", "unterminated")
        self.source.write_text(source.replace("  pub fn", " pub fn"))
        self.assert_rejected([VIVE, "check", self.source], ":14:1: S_SYNTAX", "indentation")

    def test_computed_calls_keep_explicit_type_arguments_beside_a_closure(self):
        source = """fn read1<T>(v:word):word => v +% sizeof<T>()
pub fn caller(x:word) -> first:word second:word
  read1 := fn(v:word) -> y:word
    return v +% 100
  first = read{(1)}<u16>(x)
  second = read{(1)}(x)
"""
        assert observe(self.export(source, [WORD], outputs=2), 7) == (9, 107)

    def test_multiline_operand_boundaries(self):
        source = """places: word
signature Input x
fn add1<T>(a b:word):word => a +% b +% sizeof<T>()
pub fn caller ..p:Input -> total a c
  static i := 1
  b := 4
  sum1 := add{(
    i)}<word>(p.
    `x` ..)
  return sum{(
    i)} p.x b
"""
        assert observe(self.export(source, [WORD]), 7) == (19, 7, 4)
        for before, after, error in [
            ("`x` ..", "`x`..", "expected ), found .."),
            ("i)}", "i)\n    }", "computed word inside parentheses"),
            ("p.x b", "p\n    .x b", "input selection in parentheses"),
        ]:
            self.source.write_text(source.replace(before, after))
            self.assert_rejected([VIVE, "check", self.source], error)

    def test_imported_read_fragment(self):
        (self.work / "walk.vive").write_text("""fragment Next(place position)
  position +%= 1
pub fragment Read(syntax cell, place position, place one, place two)
  one = cell
  expand Next(
position)
  two = cell
  expand Next(position)
""")
        fn = self.export("""import walk (Read)
places: word
pub fn caller(src:bytes) -> first second cursor
  first, second, cursor = 91, 92, 0
  on fail goto done
  expand Read(src[cursor], cursor, first, second)
  done:
""", [BYTE, c.c_size_t])
        data = (c.c_uint8 * 2)(3, 7)
        assert [observe(fn, data, size) for size in range(3)] == [
            (91, 92, 0), (3, 92, 1), (3, 7, 2)]
        (self.work / "cycle.vive").write_text("""fragment Cycle()
  expand Cycle()
fn cycle()
  expand Cycle()
""")
        self.assert_rejected([VIVE, "check", self.work / "cycle.vive"], "recursive statement fragment")


if __name__ == "__main__":
    unittest.main()
