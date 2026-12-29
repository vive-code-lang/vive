"""Sequence windows, captured bounds and resident edits."""
import ctypes as c
import unittest

from caller import BYTE, CORE, Caller, NATIVE, OUT, VIVE, WORD, observe


class Windows(Caller):
    def test_grouped_export_preserves_loan_text_in_byte_literals(self):
        text = """signature Row at:word
pub fn caller(..window:Row):word => "X@#`local_window`at|Y"[window.at]
"""
        fn = self.export(self.saved(text), [WORD], outputs=1)
        assert observe(fn, 2) == (ord("#"),)

    def test_core_export_keeps_grouped_window_bounds(self):
        text = """signature Input data:bytes at count:word
fn first(x:bytes):word => x[0]
fn pick(..window:Input):word
  left := first("A[B]"[window.at,window.count])
  right := first(window.data[window.at,window.count])
  return left +% right
pub fn caller(at count:word):word => pick("CDEF",at,count)
"""
        fn = self.export(self.saved(text), [WORD, WORD], outputs=1)
        assert observe(fn, 1, 2) == (159,)
        assert not fn(3, 2, c.byref(WORD()))

    def test_frame_keeps_the_slots_and_units_of_shadowed_inputs(self):
        fn = self.export("""record State n:word derive copy forget
fn mark(edit dst:mutbytes)
  dst[0] = 42
fn count(edit n:word, src:bytes<u16be>)
  n = src.len
pub fn caller(i j:word):word
  row := State(9)
  data:u8[2] := [0,0]
  pair:bytes<u16be> := "ab"
  place pos = i, size = row.n, cells = pair
  on fail return 99
  if j > 0
    i := j
    row := State(8)
    pair := 0
    invoke mark(edit data[pos,1])?
    if try invoke count(edit size, cells[0,1])
      return word(data[0]) +% size +% row.n *% 10
  return 88
""", [WORD, WORD])
        assert [observe(fn, i, j)[0] for i, j in [(0, 1), (1, 7), (2, 1)]] == [123, 81, 99]
        self.check_framed("sourceOwnership")

    def test_opened_scalar_field_in_window_call(self):
        self.source.write_text("""pub record Layout limit:word
fn fits src:bytes n:word
  guard n <= src.len
pub fn caller(src:bytes, layout(..):&Layout):word
  if try invoke fits(src[1..], limit) return 1
  return 0
""")
        self.check_framed("sourceEvaluation")

    def test_inferred_slice_borrows_an_array_field(self):
        source = """record Row items:word[2] derive copy forget
fn change(edit row:Row):word
  row.items[0] = 88
  return 0
fn tail<T>(items:T[], from:word) -> part:T[]@items => items[from..]
pub fn caller() -> current saved:word
  row := Row([11,12])
  snapshot := row.items
  selected := tail(row.items,change(edit row))
  prior := tail(snapshot,0)
  return selected[0], prior[0]
"""
        fn = self.export(source, [], outputs=2)
        assert observe(fn) == (88, 11)
        self.check_framed("sourceProgram", "renderedObjects")
        self.source.write_text(source.replace("  return selected", "  row.items[0] = 2\n  return selected"))
        self.assert_rejected([VIVE, "check", self.source], "live read")

    def test_repeated_slice_inputs_lend_the_original_array(self):
        source = """record Row items:word[2] derive copy forget
fn last<T>(prior:T[2], left right:T[]) -> part:T[]@right => right
pub fn caller():word
  row := Row([11,12])
  selected := last(row.items,row.items,row.items)
  saved := selected[0]
  row.items[0] = 88
  return saved +% row.items[0]
"""
        cut = source.replace("(row.items,row.items,row.items)", "(row.items,row.items[..],row.items[1..])")
        for text, expected in ((source, 99), (cut, 100)):
            assert observe(self.export(text, [], outputs=1)) == (expected,)
            self.check_framed("sourceProgram")
        self.source.write_text(source.replace("return saved", "return selected[0]"))
        self.assert_rejected([VIVE, "check", self.source], "live read")

    def test_array_value_preserves_a_prebound_loan_on_both_exits(self):
        fn = self.export("""fn change(val scratch:word[2], i:word):word
  scratch[0] = 77
  guard i == 0
  return scratch[0]
pub fn caller(i:word):word
  src:word[2] := [11,17]
  held := src[..]
  let value:word
  if try invoke change(src,i,value)
    return value *% 100 +% held[0]
  return held[0]
""", [WORD], outputs=1)
        assert [observe(fn, i)[0] for i in (0, 1)] == [7711, 11]
        self.check_framed("sourceProgram", "sourceOwnership")

    def test_shared_reference_borrows_the_repeated_array(self):
        source = """fn part(value:word[2], row:&word[2]) -> cells:word[]@row => row[..]
pub fn caller():word
  items:word[2] := [11,12]
  cells := part(items,items)
  saved := cells[0]
  items[0] = 88
  return saved +% items[0]
"""
        assert observe(self.export(source, [], outputs=1)) == (99,)
        self.check_framed("sourceProgram", "renderedWorker", "renderedExport")
        self.source.write_text(source.replace("return saved", "return cells[0]"))
        self.assert_rejected([VIVE, "check", self.source], "live read")

    def test_a_new_slice_binding_releases_the_previous_lender(self):
        source = """fn part(row:&word[2]) -> cells:word[]@row => row[..]
pub fn caller():word
  items:word[2] := [11,12]
  other:word[2] := [21,22]
  cells := part(&items)
  held := cells[..]
  saved := held[0]
  items[0] = 77
  cells = part(&other)
  second := cells[0]
  held = items[..]
  other[0] = 88
  return saved *% 10000 +% second *% 100 +% held[0]
"""
        assert observe(self.export(source, [], outputs=1)) == (112177,)
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("held = items[..]", "saved = held[0]\n  held = items[..]"))
        self.assert_rejected([VIVE, "check", self.source], "live read")

    def test_whole_field_choice_lends_the_selected_extent(self):
        fn = self.export("""record Packet left:word[2] right:word[3] derive copy forget
pub fn caller(first:bool, i:word):word
  packet := Packet([11,13],[17,19,23])
  held := owner.new(1)
  rows:word[] := if first then packet.left[..] else packet.right[..]
  drop held
  on fail return 99
  return rows[i]
""", [c.c_bool, WORD])
        assert observe(fn, True, 1)[0] == 13
        assert observe(fn, True, 2)[0] == 99
        assert observe(fn, False, 2)[0] == 23
        self.check_framed("sourceProgram", "renderedObjects")

    def test_captured_field_choice_checks_only_the_selected_bounds(self):
        fn = self.export("""record Pair else right:word[2] derive copy forget
fn peek(view pair:Pair):word
  return pair.right[0]
pub fn caller(first i:word):word
  pair := Pair([11,13],[19,21])
  pick := fn():word
    base := if first == 1 then peek(pair) else 0
    rows := if first == 1 then pair.else[..] else pair.right[i,1]
    firstValue := rows[0]
    rest := if first == 1 then pair.else[1,1] else pair.right[0,1]
    return 100 *% firstValue +% rest[0] +% base
  on fail return 99
  return pick()
""", [WORD, WORD])
        assert observe(fn, 1, 5)[0] == 1132
        assert observe(fn, 0, 1)[0] == 2119
        assert observe(fn, 0, 5)[0] == 99
        self.check_framed("sourceProgram")

    def test_captured_operands_follow_renewed_field_loans(self):
        fn = self.export("""record Pair else right:word[2] derive copy forget
fn peek(view pair:Pair):word => pair.right[0]
pub fn caller(i side:word):word
  pair := Pair([11,13],[19,21])
  pick := fn():word
    x := peek(pair)
    guard i in [0,2]
    y := peek(pair)
    guard pair.else[0] == 11
    z := peek(pair)
    rows := if (i +% side) == 2 then pair.else[..] else pair.right[0,1]
    return rows[0] +% x +% y +% z
  on fail return 99
  return pick()
""", [WORD, WORD])
        assert observe(fn, 0, 2)[0] == 68
        assert observe(fn, 2, 1)[0] == 76
        assert observe(fn, 1, 5)[0] == 99
        self.check_framed("sourceProgram", "sourceSafety")

    def test_both_call_exits_lend_fields_of_the_returned_input(self):
        for refusal, want in [("if i == 0 then row.right[..] else row.left[..]", 12),
                              ("local[..]", 42)]:
            fn = self.export(f"""record Pair left right:word[2] derive copy forget
fn peek(view row:Pair, n:word):word
  guard n == 0
  return row.left[1]
fn observe(view row:Pair, i n:word):word
  let value:word
  local:word[2] := [41,43]
  let rows:word[]
  if try invoke peek(row,n,value)
    rows = if i == 0 then row.left[..] else row.right[..]
  else
    value = 1
    rows = {refusal}
  answer := rows[0] +% value
  drop rows
  peek(row,0)
  return answer
pub fn caller(i n:word):word
  row := Pair([11,13],[21,23])
  return observe(row,i,n)
""", [WORD, WORD], outputs=1)
            assert observe(fn, 1, 0) == (34,)
            assert observe(fn, 1, 1) == (want,)
            self.check_framed("sourceProgram")

    def test_forwarded_window_skips_a_vacant_result(self):
        fn = self.export("""proc stamp(edit part:mutslice<word>, total, view key:word) ok(=,total:word) err(=)
  part[0] +%= key
  total = part[0]

pub fn caller(i:word):word
  using rows:buffer<word> := ..0
  buffer.reserve rows 1 ?
  seed := 17
  buffer.put rows seed ?
  key := 4
  on fail return 99
  total := stamp(.., part: edit rows[i,1])
  return total +% rows[0]
""", [WORD])
        assert [observe(fn, i)[0] for i in (0, 1)] == [42, 99]
        self.check_framed("sourceProgram", "sourceSlicePair")

    def test_renewed_fields_preserve_earlier_scalar_reads(self):
        fn = self.export("""record Box a b:word[2] derive copy forget
fn peek(view row:Box):word => row.a[0]
fn change(edit n:word, by:word):word
  n +%= by
  return n
fn pair(x y:word):word => 100 *% x +% y
fn read(row:Box, by:word):word
  old := peek(row)
  items := if old < change(edit old,by) then row.a[..] else row.b[..]
  prior := old +% items[1]
  drop items
  base := peek(row)
  return pair(prior,(if base < old then row.a[..] else row.b[..])[0])
pub fn caller(by:word):word
  row := Box([65,67],[66,69])
  return read(row,by)
""", [WORD], outputs=1)
        assert observe(fn, 0) == (13466,)
        assert observe(fn, 1) == (13365,)
        self.check_framed("sourceProgram", "sourceSafety")

    def test_tuple_uses_renewed_fields_after_an_earlier_result(self):
        fn = self.export("""record Box a b:word[2] derive copy forget
fn peek(view row:Box):word => row.a[0]
fn read(row:Box, first:bool) -> prev current:word
  old := peek(row)
  return old, (if first then row.a[..] else row.b[..])[1]
pub fn caller(first:bool) -> prev current:word
  row := Box([65,67],[66,69])
  x y := read(row,first)
  return x, y
""", [c.c_bool], outputs=2)
        assert observe(fn, True) == (65, 67)
        assert observe(fn, False) == (65, 69)
        self.check_framed("sourceProgram")

    def test_indexed_read_releases_unused_failure_loans(self):
        fn = self.export("""record Box a b:word[2] derive copy forget
fn read(box:Box, left:bool, i:word):word
  on fail return (if left then box.a[..] else box.b[..])[0]
  items := box.a[..]
  return items[i]
pub fn caller(left:bool, i:word):word
  box := Box([65,67],[66,69])
  return read(box,left,i)
""", [c.c_bool, WORD], outputs=1)
        assert observe(fn, False, 1) == (67,)
        assert observe(fn, True, 2) == (65,)
        assert observe(fn, False, 2) == (66,)
        self.check_framed("sourceProgram")

    def test_cursor_reads_and_discarded_results_on_reentry(self):
        fn = self.export("""fn step<T>(edit total:word, val x:T):T
  total +%= 1
  return x

fn size<T>(q:view<T>):word
  return q.len

fn total(cur:&compact<u8>):word !{spawn}
  whole := size(cur)
  subtotal := 0
  for i in ..2
    invoke parallel size(cur, a) | step(edit subtotal, whole, _)?
    subtotal +%= a
  return whole +% subtotal

pub fn caller(n:word):word !{spawn}
  let rows:buffer<u8>
  value := u8(7)
  buffer.repeat rows n value ?
  compact.open(cur, rows)
  using cur
  if n != 0
    first := compact.next(cur)
  return total(&cur)
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 4)] == [2, 11]
        self.check_framed("sourceOwnership", "workerSeparation")

    def test_two_workers_capture_one_reference(self):
        fn = self.export("""pub record Point x y:word derive copy forget

pub fn caller(u v:word):word !{spawn}
  p := Point(u, v)
  point := &p
  first := fn():word => point.x
  last := fn():word => point.y
  invoke parallel first(a) | last(b)?
  return a +% b
""", [WORD, WORD])
        assert observe(fn, 13, 21)[0] == 34
        self.check_framed("sourceOwnership", "workerSeparation")

    def test_parallel_readers_release_a_local_typed_view(self):
        source = """fn count<T>(xs:view<T>):word
  return xs.len
pub fn caller(edit xs:mutview<u16>, skip:word):word !{spawn}
  tail := xs[skip..]
  invoke parallel count(tail, a) | count(tail, b)?
  xs[skip] = 11
  return a + b
"""
        fn = self.export(source, [c.POINTER(c.c_uint16), c.c_size_t, WORD])
        data = (c.c_uint16 * 3)(7, 8, 9)
        assert observe(fn, data, 3, 1)[0] == 4
        assert list(data) == [7, 11, 9]
        self.check_framed("sourceOwnership", "workerSeparation")
        self.source.write_text(source.replace("return a + b", "return a + b + word(tail[0])"))
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_repeated_read_views(self):
        data = (WORD * 3)(5, 8, 2)
        mark = (c.c_uint8 * 2)(1, 2)
        for view in ("span", "view<word>"):
            fn = self.export(f"""fn pair(a b:{view}, mark:bytes):word
  return a[0] +% b[1] +% mark.len
pub fn caller(xs:{view}, mark:bytes) -> a b count:word
  invoke pair(xs, xs, mark, n)?
  return n, pair(xs, xs, mark[..1]), xs.len
""", [OUT, c.c_size_t, BYTE, c.c_size_t])
            assert observe(fn, data, 3, mark, 2) == (15, 14, 3)
            self.check_framed('typing', 'sourceOwnership', 'byteAuthority')

    def test_typed_octet_input_with_raw_load_and_store(self):
        fn = self.export("""fn peek(src:bytes):word => src[0]
fn mark(edit dst:mutbytes)
  dst[0] = 7
pub fn caller(edit src:mutview<u8>) -> old count next:word
  before := peek(src)
  invoke mark(edit src)?
  return before, src.len, peek(src[..1])
""", [BYTE, c.c_size_t])
        data = (c.c_uint8 * 2)(145, 32)
        assert observe(fn, data, len(data)) == (145, 2, 7)
        assert list(data) == [7, 32]
        a, b, d = WORD(51), WORD(52), WORD(53)
        assert not fn(c.cast(c.byref(b), BYTE), 1, c.byref(a), c.byref(b), c.byref(d))
        assert (a.value, b.value, d.value) == (51, 52, 53)
        self.check_framed("renderedViews")

    def test_caller_sees_edits_to_a_constant_field_suffix(self):
        fn = self.export("""record Row tag:word cells:word[2] derive copy forget
fn change(edit row:Row):word
  tail := edit row.cells[1..]
  tail[0] = 42
  return tail.len
pub fn caller(tag:word):word
  row := Row(tag,[11,23])
  n := change(edit row)
  return n +% row.cells[1] +% row.tag
""", [WORD], outputs=1)
        assert observe(fn, 7) == (50,)

    def test_conditional_calls_lend_whole_array_fields(self):
        fn = self.export("""record Pair a b:word[2] derive copy forget
fn stay(s:word[]) -> part:word[]@s => s[..]
pub fn caller(first:bool):word
  row := Pair([11,13],[21,23])
  xs := if first then stay(row.a) else stay(row.b)
  return xs[0]
""", [c.c_bool], outputs=1)
        assert observe(fn, True) == (11,)
        assert observe(fn, False) == (21,)
        self.check_framed("sourceProgram")

    def test_physical_slice_input_lends_the_original_array(self):
        source = """proc first<T>(xs:T[], i:word, out?:&T@xs) ok(=,out:&T@xs) err(=)
  out = &xs[i]
pub fn caller(p:bool, i:word):word
  a:u8[2] := [11,7]
  b:u8[2] := [17,19]
  bx:u8[] := b
  item := match p
    true => first(a,i)
    _ => if i == 1 then first(a,1) else first(bx,0)
  prior := item.bits
  a[0] = 19
  return prior +% a[0].bits
"""
        fn = self.export(source, [c.c_bool, WORD], outputs=1)
        assert observe(fn, True, 0) == (30,)
        assert observe(fn, False, 1) == (26,)
        assert observe(fn, False, 2) == (36,)
        assert not fn(True, 2, c.byref(WORD()))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("  prior := item.bits", "  a[0] = 19\n  prior := item.bits"))
        self.assert_rejected([VIVE, "check", self.source], "'a'", "live")

    def test_matching_returned_slices_retains_their_declared_lenders(self):
        source = """proc cut<T>(xs:T[],i:word,out?:T[]@xs) ok(=,out:T[]@xs) err(=)
  out = xs[i..]
fn select<T>(left:T[],right:T[],p:u8,i:word):T[]@left|right
  held:T[]@left := left[..]
  result := match p
    1 => cut(held,i)
    _ => cut(right,0)
  return result
pub fn caller(p:u8,i:word):word
  a := [11,7]
  b := [17,9]
  xs := a[..]
  part := select(xs,b,p,i)
  prior := part[0]
  a[0] = 19
  return prior +% a[0]
"""
        fn = self.export(source, [c.c_uint8, WORD], outputs=1)
        assert observe(fn, 1, 1) == (26,)
        assert observe(fn, 0, 2) == (36,)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("  return result", "  drop held\n  return result"))
        self.assert_rejected([VIVE, "check", self.source], "'held'", "live")
        self.source.write_text(source.replace("  prior :=", "  xs = b[..]\n  prior :="))
        self.assert_rejected([VIVE, "check", self.source], "'xs'", "live")

    def test_local_slices_share_the_selected_call_lenders(self):
        source = """fn stay(s:word[]) -> part:word[]@s => s[..]
pub fn caller(first:bool, i:word):word
  a := [3,4,5]
  b := [7,8]
  chosen := if first then stay(stay(a[i..])[1..]) else stay(b[..])
  x := chosen[0]
  b[0] = 9
  return x +% b[0]
"""
        fn = self.export(source, [c.c_bool, WORD], outputs=1)
        assert observe(fn, True, 0) == (13,)
        assert observe(fn, False, 9) == (16,)
        out = WORD(19)
        assert not fn(True, 2, c.byref(out)) and out.value == 19
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("  x := chosen[0]", "  b[0] = 1\n  x := chosen[0]"))
        self.assert_rejected([VIVE, "check", self.source], "live read")

    def test_window_choice_maps_nested_calls_to_the_actual_lenders(self):
        source = """fn tail(data:bytes) -> part:bytes@data => data[1..]
fn select(src data:bytes, first:bool) -> result:bytes@src|data
  chosen := if first then tail(tail(src)) else data
  return chosen
pub fn caller(src data:bytes, first:bool):word
  value := select(src, data, first)
  guard (if first then src[1..][1..] else data[..]) == value
  return value[0]
"""
        fn = self.export(source, [BYTE, c.c_size_t] * 2 + [c.c_bool], outputs=1)
        data = (c.c_uint8 * 3)(5, 8, 11)
        assert observe(fn, data, 3, None, 0, True) == (11,)
        assert observe(fn, None, 0, data, 3, False) == (5,)
        self.check_framed("byteAuthority")

        self.source.write_text(source.replace("@src|data", "@data"))
        self.assert_rejected([VIVE, "check", self.source], "must derive from 'data'")

    def test_writable_target_selects_a_computed_cut(self):
        fn = self.export("""fn width<F>(row:bytes, n:F):word => sizeof<F>()
pub fn caller(edit a:mutbytes, edit b:mutview<u8>, edit c:mutview<u8>, n:word) -> direct bound:word
  u := width<u16>(if n == 0 then a else (if n == 1 then b else c)[..],1)
  value:mutbytes := if n == 0 then a else (if n == 1 then b else c)[..]
  v := width<u16>(value,1)
  value[0] = 9
  return u, v
""", [BYTE, c.c_size_t] * 3 + [WORD], outputs=2)
        for i in range(3):
            cells = [(c.c_uint8 * 1)(0) for _ in range(3)]
            a, b, d = cells
            self.assertEqual(observe(fn, a, 1, b, 1, d, 1, i), (2, 2))
            self.assertEqual([row[0] for row in cells], [9 if j == i else 0 for j in range(3)])
        self.check_framed("sourceProgram")

    def test_nested_octet_grants(self):
        self.source.write_text("""pub fn caller(edit a:mutview<u8>, edit b:mutview<u8>, t:bool)
  row:view<u8> := if t then (if t then a else b)[..] else b
  row[0] = 9
""")
        self.assert_rejected([VIVE, "check", self.source], "requires a mutable typed view")
        fn = self.export("""fn select(a:bytes, edit b:mutview<u8>, c:u8[], n:word):word
  value:bytes := if n < 2 then (if n == 0 then b[..] else c) else a
  x := value[0]
  return word(x +% x)
fn packed(a:bytes, b:view<u8>, c:bytes, n:word):word
  value:bytes := if n < 2 then (if n == 0 then b[..] else c.u16le.bytes) else a
  x := value[0]
  return word(x +% x)
fn sliced(a:bytes, b:u8[], c:bytes<u16le>, n:word):word
  value:bytes<u16le> := if n < 2 then (if n == 0 then b[..][..] else c[..]) else a
  return word(value[0])
fn width<F>(row:bytes, n:F):word => sizeof<F>()
fn choose(edit a:mutbytes, edit b:mutview<u8>, edit c:mutview<u8>, n:word):word
  k := width(if n == 0 then a else b,1)
  value:mutbytes := if n < 2 then (if n == 0 then b else c) else a
  value[0] = k
  return word(value[0])
pub fn caller(n:word) -> read_result layout_result slice_result write_result:word
  aux:u8[2] := [128,2]
  first:u8[2] := [255,1]
  other:u8[2] := [193,7]
  r := select("A",edit first[..],other[..],n)
  p := packed(aux[..],first[..],other[..],n)
  s := sliced(aux[..],first[..],other[..],n)
  return r, p, s, choose(edit aux[..],edit first[..],edit other[..],n)
""", [WORD], outputs=4)
        self.assertEqual([observe(fn, n) for n in range(3)],
                         [(510, 510, 511, 8), (386, 386, 1985, 8), (130, 256, 640, 8)])
        self.check_framed("sourceProgram")

    def test_saved_word_on_a_whole_window(self):
        fn = self.export("""pub fn caller(src:bytes):word
  window := src[..]
  first := window[0]
  save window first
  let n:word
  restore n window ?
  return n
""", [BYTE, c.c_size_t], outputs=1)
        self.check_framed("selectedExecution")
        assert observe(fn, (c.c_uint8 * 2)(37, 51), 2) == (37,)
        out = WORD(81)
        assert not fn(None, 0, c.byref(out)) and out.value == 81

    def test_slice_and_view_inputs_can_select_array_values(self):
        source = """fn twice(xs:u16[]):word => word(xs[0] +% xs[0])
fn count(xs:view<u16>):word => xs.len * 100 + word(xs[0])
pub fn caller(p:bool) -> doubled selected fresh:word
  a:u16[2] := [65535,2]
  b:u16[2] := [7,8]
  v := twice(if p then a else b[..])
  n := count(if p then a else b[..])
  return v, n, count(if p then [3] else [5,9])
"""
        fn = self.export(source, [c.c_bool])
        self.assertEqual(observe(fn, True), (65534, 65735, 103))
        self.assertEqual(observe(fn, False), (14, 207, 205))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("v := twice(if p then a else b[..])",
                                              "row := if !p then b[..] else a\n  v := twice(row)"))
        self.assert_rejected([VIVE, "check", self.source], "slice<u16>", "array<u16,2>")

    def test_typed_view_selection_agrees_on_access(self):
        source = """fn read(x:view<u16>, n:word):word => n +% word(x[0] +% x[0])
pub fn caller(a:view<u16>, edit b:mutview<u16>, p:bool):word
  part:view<u16> := match p
    true => a
    false => b
  return read(if !p then b else a, word(part[0]))
"""
        half = c.c_uint16
        fn = self.export(source, [c.POINTER(half), c.c_size_t] * 2 + [c.c_bool], outputs=1)
        a, b = half(65535), half(7)
        self.assertEqual(observe(fn, c.byref(a), 1, c.byref(b), 1, True), (131069,))
        self.assertEqual(observe(fn, c.byref(a), 1, c.byref(b), 1, False), (21,))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("part:view<u16>", "part"))
        self.assert_rejected([VIVE, "check", self.source], "view<u16>", "mutview<u16>")

    def test_view_input_borrows_the_selected_result(self):
        source = """fn pass(x:bytes):bytes@x => x
fn read(row:view<u8>, n:word):word => word(row[0] +% row[0]) +% n
pub fn caller(edit a b:mutbytes, p:bool) -> direct relayed:word
  first := read(if p then a else b, a[0])
  return first, read(if p then pass(a) else pass(b), 0)
"""
        fn = self.export(source, [BYTE, c.c_size_t] * 2 + [c.c_bool], outputs=2)
        a, b = c.c_uint8(129), c.c_uint8(7)
        self.assertEqual(observe(fn, c.byref(a), 1, None, 0, True), (131, 2))
        self.assertEqual(observe(fn, c.byref(a), 1, c.byref(b), 1, False), (143, 14))
        self.check_framed("byteAuthority")

        self.source.write_text("""fn read(x:bytes):word => x[0]
pub fn caller(edit a b:mutbytes<u16le>, p:bool):word => read(if p then a else b)
""")
        self.assert_rejected([VIVE, "check", self.source], "bytes<u16le>")

    def test_nested_choices_need_a_byte_layout(self):
        template = """fn width<T:integer>(v:T):word => T.bit_width
pub fn caller(a b:bytes, p q:bool) -> count item size:word
  row := match q
    true => CHOICE
    false => a
  x := row[0]
  return row.len, word(x), width(x)
"""
        a, b = (c.c_uint8 * 2)(128, 2), (c.c_uint8 * 3)(193, 7, 91)
        for choice in ("if p then a else b.u16le[..]", "if !p then b.u16le[..] else a"):
            source = template.replace("CHOICE", choice)
            self.source.write_text(source)
            self.assert_rejected([VIVE, "check", self.source], "bytes<u16le>", "Give the result a view type")
            for target, expected in [("bytes", (2, 193, 64)), ("bytes<u16le>", (1, 1985, 64)),
                                     ("view<u8>", (2, 193, 8))]:
                fn = self.export(source.replace("row :=", f"row:{target} :="),
                                 [BYTE, c.c_size_t] * 2 + [c.c_bool] * 2)
                self.assertEqual(observe(fn, a, 2, b, 3, False, True), expected)

    def test_octet_choice_sets_the_write_width(self):
        source = """pub fn caller(edit a:mutbytes, edit b d:mutview<u8>, n:word)
  row := if n < 2 then (if n == 0 then b else d) else a
  x := row[0]
  row[0] = x +% x
"""
        inputs = [BYTE, c.c_size_t] * 3 + [WORD]
        self.source.write_text(source)
        self.assert_rejected([VIVE, "check", self.source], "mutbytes", "mutview<u8>")
        raw = self.export(source.replace("row :=", "row:mutbytes :="), inputs, outputs=0)
        typed = self.export(source.replace("row :=", "row:mutview<u8> :="), inputs, outputs=0)
        a, b, d = (c.c_uint8(255) for _ in range(3))
        args = (c.byref(a), 1, c.byref(b), 1, c.byref(d), 1, 0)
        assert not raw(*args) and (a.value, b.value, d.value) == (255, 255, 255)
        assert typed(*args) and (a.value, b.value, d.value) == (255, 254, 255)

    def test_relayed_columns_select_distinct_writable_views(self):
        source = """fragment Apply(place typed, syntax prior)
  static for target in [typed]
    prior[0] = 4
    target[0] = 9
fragment Relay(place typed, place raw)
  static for source in [raw]
    expand Apply(typed,source)
pub fn caller(edit typed:mutview<u8>,edit raw:mutbytes)
  static for target in [typed]
    expand Relay(target,raw)
"""
        fn = self.export(source, [BYTE, c.c_size_t] * 2, outputs=0)
        typed, raw = c.c_uint8(1), c.c_uint8(2)
        self.assertTrue(fn(c.byref(typed), 1, c.byref(raw), 1))
        self.assertEqual((typed.value, raw.value), (9, 4))
        self.source.write_text(source.replace("edit typed:mutview", "typed:view"))
        self.assert_rejected([VIVE, "check", self.source], "requires a mutable typed view")

    def test_fragment_column_preserves_an_earlier_writable_default(self):
        fn = self.export("""fragment Apply(place typed, syntax key, syntax held=key)
  static for target in [typed]
    target[0] = target[0] +% target[0]
    held[0] = held[0] +% held[0]
fragment Relay(place typed, place raw)
  static for source in [raw]
    expand Apply(typed,source)
fragment Send(place typed, place raw)
  static for target in [typed]
    expand Relay(target,raw)
pub fn caller(edit typed:mutview<u8>, edit raw:mutbytes)
  expand Send(typed,raw)
""", [BYTE, c.c_size_t] * 2, outputs=0)
        for byte, ok, expected in [(2, True, 4), (128, False, 128)]:
            typed, raw = c.c_uint8(255), c.c_uint8(byte)
            done = fn(c.byref(typed), 1, c.byref(raw), 1)
            self.assertEqual((done, typed.value, raw.value), (ok, 254, expected))

    def test_literal_arm_and_nested_window_have_framed_evidence(self):
        self.source.write_text("""pub fn caller(src:bytes, first:bool):word
  chosen := if first then "a.b" else src[1..][1..]
  return chosen[0]
""")
        self.check_framed("byteAuthority")

    def test_literal_lends_to_a_nested_window_choice(self):
        source = """fn tail(data:bytes<u16be>) -> part:bytes@data => data.bytes[1..]
pub fn caller(src:bytes, first:bool):word
  chosen := if first then tail("a.b".u16be) else src[1..][1..]
  return chosen[0] +% "a.b"[0]
"""
        fn = self.export(source, [BYTE, c.c_size_t, c.c_bool], outputs=1)
        assert observe(fn, None, 0, True) == (46 + 97,)
        data = (c.c_uint8 * 3)(5, 8, 13)
        assert observe(fn, data, 3, False) == (13 + 97,)
        self.check_framed("byteAuthority")
        self.source.write_text(source.replace("chosen :=", "chosen:bytes@src :="))
        self.assert_rejected([VIVE, "check", self.source], "must derive from 'src'")

    def test_select_octet_row_or_byte_result(self):
        row = c.c_uint8 * 2
        fn = self.export("""fn tail(data:bytes) -> part:bytes@data => data[1..]
pub fn caller(rows:u8[2][], i:word, first:bool):word
  chosen:bytes := if first then rows[i][..] else tail(rows[0][..])
  return chosen[0]
""", [c.POINTER(row), c.c_size_t, WORD, c.c_bool], outputs=1)
        data = (row * 2)(row(3, 5), row(7, 11))
        assert observe(fn, data, 2, 1, True) == (7,)
        assert observe(fn, data, 2, 9, False) == (5,)
        self.check_framed("byteAuthority")

    def test_packed_results_use_the_callers_cut_units(self):
        fn = self.export("""fn transfer(a:bytes<u24be>, edit b:mutbytes<u16le>, done:word) -> part:mutbytes<u16le>@b ! original:bytes<u24be>@a
  on fail fail a
  b[0] = a[0] & 255
  guard done != 0
  return edit b[..]

pub fn caller(cut n done:word) -> prior head tail:word
  data:u8[16] := [1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16]
  if try invoke transfer(data[..cut], edit data[cut,n], done, part, original)
    old := part[0]
    part[0] = 85
    return old, word(data[cut]), word(data[15])
  before := original[0]
  return before, word(data[0]), word(data[15])
""", [WORD] * 3)
        assert observe(fn, 3, 2, 1) == (3, 85, 16)
        assert observe(fn, 14, 2, 0) == (0x010203, 1, 0)
        out = [WORD(789) for _ in range(3)]
        assert not fn(3, 14, 1, *(c.byref(x) for x in out))
        assert all(x.value == 789 for x in out)
        self.check_framed("octetLoans", "sourceOwnership")

    def test_exclusive_octet_cut_respects_a_live_reader(self):
        self.source.write_text("""pub fn edit_second(edit src:mutview<u8>):word
  read := src[..2]
  write := edit src[1..]
  write[0] = u8(3)
  return word(read[1])
""")
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_typed_octet_comparison_and_packed_cut(self):
        fn = self.export("""pub fn caller(edit src:mutview<u8>, before:bytes, n value:word) -> cells little big:word
  guard src[..n] == before
  src.u24le[@1] = value
  return src[1,n].u24be.len, src.u24le[@1], src.u24be[@1]
""", [BYTE, c.c_size_t] * 2 + [WORD, WORD])
        row = (c.c_uint8 * 4)(1, 2, 3, 4)
        before = (c.c_uint8 * 4)(*row)
        assert observe(fn, row, 4, before, 3, 3, 0x050607) == (1, 0x050607, 0x070605)
        out = [WORD(81) for _ in range(3)]
        refs = [c.byref(x) for x in out]
        assert not fn(row, 4, before, 3, 3, 0, *refs)
        assert list(row) == [1, 7, 6, 5]
        before[:] = row[:]
        assert not fn(row, 4, before, 4, 4, 0x010203, *refs)
        assert list(row) == [1, 3, 2, 1]
        assert all(x.value == 81 for x in out)
        self.check_framed("renderedViews")

    def test_literal_windows_keep_their_payload_and_bounds(self):
        fn = self.export(r"""fn pick(xs ys zs:bytes) -> x y z:word
  return xs[0],ys[0],zs[0]
pub fn caller(i:word) -> x y z:word
  return pick("A.B"[i,1], b"\x41.B"[0,1], "C.D"[i,1])
""", [WORD])
        self.assertEqual(observe(fn, 2), (66, 65, 68))
        self.check_framed("sourceProgram")

    def test_repeated_reference_and_returned_loan(self):
        fn = self.export("""pub record Item n:word
fn second(a b:&Item, index:word) -> item:&Item@b
  guard index < a.n
  return &b
fn read(v:&Item, index:word) -> a b c:word
  using item := second(v, v, index)
  return item.n, v.n, index
pub fn caller(index:word) -> a b c:word
  using item := Item(42)
  return read(&item, index)
""", [WORD])
        assert observe(fn, 1) == (42, 42, 1)
        assert not fn(42, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed('typing', 'sourceOwnership', 'byteAuthority')

    def test_borrowing_through_an_alias_keeps_the_type_argument(self):
        fn = self.export("""type Held<T> = &T
type Same<T> = T
fn hold<T>(x:&T):&T@x => &x
fn step<I:integer>(x:&I):I => I(x) +% 1
fn read(x:Same<Held<u8>>):word
  v := hold(x)
  return word(step(v))
pub fn caller(n:u8) -> value inferred wide:word
  large := word(n)
  return n, read(&n), step(&large)
""", [c.c_uint8])
        assert observe(fn, 255) == (255, 0, 256)
        self.check_framed("sourceProgram")

    def test_unread_octet_loans(self):
        examples = CORE.parent / "surface/spec/examples/observations.vive"
        fn = self.export(examples.read_text() + """
fn prepare(start:word) -> cur:compact<u8>
  let data:buffer<u8>
  buffer.init data 3 ?
  on fail drop(data)
  for j in 1..4
    item := u8(j)
    buffer.put data item ?
  compact.open cur data start ?

fn first(src:bytes):word
  if src.len == 0 return 0
  return src[0]

record Pending items:compact<u8>
fn sample(src:&Pending, i:word):word => first(src.items[i..])
fn remaining<T>(xs:view<T>):word => xs.len

pub fn caller(start i:word) -> direct selected width:word
  cur := prepare(start)
  using pending := Pending(move cur)
  if try invoke unread(&pending.items, i, tail, original)
    return sample(&pending, i), first(tail), tail.len
  return 0, first(original), remaining<u8>(pending.items)
""", [WORD, WORD])
        assert observe(fn, 1, 1) == (3, 3, 1)
        assert observe(fn, 1, 3) == (0, 2, 2)
        assert observe(fn, 3, 0) == (0, 0, 0)
        self.check_framed("sourceOwnership", "typing", "byteAuthority")

    def test_whole_array_field_arguments(self):
        fn = self.export("""record Row keys:word[2] derive copy forget
fn at(xs:word[], i:word):word => xs[i]
pub fn caller(i:word) -> first second picked:word
  rows:Row[2] := [Row([2,3]),Row([5,7])]
  row := &rows[0]
  on fail return 0, 0, 0
  return at(row.keys[..], 0), at(row.keys, 1), at(rows[i].keys, 0)
""", [WORD])
        assert observe(fn, 1) == (2, 3, 5)
        assert observe(fn, 2) == (0, 0, 0)
        self.check_framed("typing", "sourceOwnership")

    def test_cursor_slice_saves_length_before_later_edit(self):
        fn = self.export("""fn advance(edit cur:compact<word>) -> item:word
  compact.next cur item ?
fn measure<T>(xs:T[], item:word):word => xs.len + item
pub fn caller() -> first after n:word
  let data:buffer<word>, cur:compact<word>
  seed := 7
  buffer.repeat data 3 seed ?
  compact.open cur data
  using cur
  first = measure<word>(cur, 0)
  on fail return first, 0, cur.len
  after = measure<word>(cur, advance(edit cur))
  return first, after, cur.len
""", [])
        assert observe(fn) == (3, 0, 2)
        self.check_framed("typing", "sourceOwnership")

    def test_word_subspan(self):
        fn = self.export("""places: word
fn head(xs:span):word
  if xs.len == 0 return 7
  return xs[0]

pub fn caller(xs:span, first last) -> a b size
  on fail goto invalid
  i := first
  invoke head(xs[i..last], x)?
  return x, head(xs[first..last]), xs.len
  invalid:
  return 0, 0, xs.len
""", [OUT, c.c_size_t, WORD, WORD])
        data = (WORD * 3)(5, 8, 2)
        assert observe(fn, data, 3, 1, 3) == (8, 8, 3)
        assert observe(fn, data, 3, 3, 3) == (7, 7, 3)
        assert observe(fn, data, 3, 1, 4) == (0, 0, 3)
        self.check_framed()

    def test_selected_window(self):
        source = """places: word
type Wire = bytes<f32be>
record Step repr C value:word derive copy forget

fn step edit cut -> result:Step
  cut += 1
  return Step(cut)
fn measure(left:Wire, a, right:Wire, b) -> code
  return left.len * 1000 + a * 100 + right.len * 10 + b
fn borrow(data:Wire) -> row:bytes@data => data.bytes
fn lend(data:Wire) -> row:Wire@data => data[..]

pub fn caller(data:Wire) -> code bits size
  cut := 1
  result := measure(lend(data)[..cut], step(edit cut).value, borrow(data).f32be[..cut], step(edit cut).value)
  value := 1.0 + borrow(data).f32be[..1][0]
  return result, value.bits, cut
"""
        fn = self.export(source, [BYTE, c.c_size_t])
        data = (c.c_uint8 * 8)(0x3f, 0x80)
        assert observe(fn, data, len(data)) == (1223, 0x40000000, 3)
        self.check_framed()

    def test_nested_selection_before_a_tested_edit(self):
        fn = self.export("""pub record Row repr C value:word derive copy forget
pub record Grid repr C rows:Row[2] derive copy forget
fn write(edit item:word, n:word)
  item = n
  guard n < 10
pub fn caller(edit grids:mutview<Grid>, g i n:word):word
  on fail return 81
  match try write(edit grids[g].rows[i].value, n)
    ok => return 1
    err => return 0
""", [OUT, c.c_size_t, WORD, WORD, WORD])
        data = (WORD * 4)()
        assert observe(fn, data, 2, 1, 0, 7)[0] == 1
        assert observe(fn, data, 2, 1, 1, 13)[0] == 0
        assert observe(fn, data, 2, 0, 2, 5)[0] == 81
        assert list(data) == [0, 0, 7, 13]
        self.check_framed()

    def test_resident_windows(self):
        fn = self.export("""places: word

fn step(edit i, mode):word
  i += 1
  guard mode != 1
  return mode

fn mark(prefix:bytes, edit suffix:mutbytes, mode)
  suffix[0] = prefix[0]
  guard mode != 2

fn stamp(value, edit suffix:mutbytes)
  suffix[0] = value

pub fn caller(index cut mode) -> result low high
  rows:u8[4][2] := ..0
  rows[0][0] = 11
  rows[1][0] = 22
  i := index
  on fail goto finish
  if mode == 4
    invoke stamp(i, edit rows[i][step(edit i, cut)..]) ?
  else if mode == 5
    stamp(i, edit rows[i][step(edit i, cut)..])
  else if mode == 3
    invoke mark rows[i][..cut] rows[i][cut..] mode ?
  else
    mark(rows[i][..cut], edit rows[i][cut..], step(edit i, mode))
  i += 10
  finish:
  return i, word(rows[0][2]), word(rows[1][2])
""", [WORD, WORD, WORD])
        assert observe(fn, 0, 2, 0) == (11, 11, 0)
        assert observe(fn, 1, 2, 1) == (2, 0, 0)
        assert observe(fn, 1, 2, 2) == (2, 0, 22)
        assert observe(fn, 1, 2, 3) == (11, 0, 22)
        # Both calls read i and select row 1 before the cut edits i.
        assert observe(fn, 1, 2, 4) == (12, 0, 1)
        assert observe(fn, 1, 2, 5) == (12, 0, 1)
        assert observe(fn, 0, 5, 0) == (0, 0, 0)
        self.check_framed()

    def test_value_before_editing_window(self):
        fn = self.export("""record Row value:word derive copy forget
fn step(edit row:Row):word
  row.value += 1
  return row.value
fn sample(val item:Row, src:bytes) -> before width:word
  return item.value, src.len
pub fn caller(data:bytes, n:word) -> before width after:word
  p := Row(n)
  invoke sample(p, data[..step(edit p)], before, width)?
  after = p.value
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 2)()
        assert observe(fn, data, len(data), 1) == (1, 2, 2)
        self.check_framed()

    def test_captured_window(self):
        fn = self.export("""record Row repr C values:word[2] derive copy forget
type Writable<T> = mutview<T>
fn change(rows:Writable<Row>, i:word):word
  rows[0].values[1] = 17
  return i

pub fn caller data:mutbytes i:word -> old now:word
  let rows:Writable<Row>
  view.open rows data 0 1 ?
  select := fn() -> value:word
    return change(rows, i)
  return rows[0].values[select()], rows[0].values[1]
""", [BYTE, c.c_size_t, WORD])
        row = (WORD * 2)(0, 42)
        assert observe(fn, c.cast(row, BYTE), c.sizeof(row), 1)[:2] == (42, 17)
        self.check_framed()

    def test_nested_module_call_leaves_namesake_view_untouched(self):
        (self.work / "ops.vive").write_text("pub fn write(at:word, src:bytes):word => at +% 90\n")
        fn = self.export("""import "ops.vive" as buf
pub fn caller(edit buf:mutbytes, n:word):word
  direct := buf.write(n, "hi")
  nested := fn(x:word):word => buf.write(x, "hi")
  return direct +% nested(n)
""", [BYTE, c.c_size_t, WORD])
        data = c.create_string_buffer(b"abc")
        assert observe(fn, c.cast(data, BYTE), 3, 1)[0] == 182
        assert data.value == b"abc"
        self.check_framed("sourceEvaluation")

    def test_returned_windows(self):
        fn = self.export("""fn split(src:bytes, cut past:word) -> front back:bytes
  return src[..cut], src[cut..past]
fn relay(src:bytes, cut past:word) -> left right:bytes
  before after := split(src, cut, past)
  return before, after
pub fn caller(src:bytes, cut past:word) -> first second byte:word
  a b := relay(src, cut, past)
  return a.len, b.len, b[0]
""", [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 4)(4, 8, 12, 16)
        assert observe(fn, data, 4, 2, 4) == (2, 2, 12)
        # Only the second grant is out of bounds.
        outputs = [WORD(n) for n in (7, 8, 9)]
        assert not fn(data, 4, 2, 5, *(c.byref(out) for out in outputs))
        assert [out.value for out in outputs] == [7, 8, 9]
        self.check_framed()

    def test_window_before_transfer(self):
        fn = self.export("""resource Offer cost:word
fn attempt(take job:Offer, src:bytes, i:word) -> item:word ! cost:word
  unpack job saved
  on fail fail saved
  return word(src[i])
pub fn caller(src:bytes, width i:word) -> accepted value returned:word
  job := Offer(9)
  on fail goto early
  if try invoke attempt(move job, src[..width], i + 1, item, error)
    return 1, item, 0
  return 0, error, 0
  early:
  unpack job saved
  return 0, 0, saved
""", [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 2)(17, 34)
        assert observe(fn, data, 2, 2, 0) == (1, 34, 0)
        assert observe(fn, data, 2, 1, 0) == (0, 9, 0)
        # The check and operand overflow both leave the offer in the caller.
        assert observe(fn, data, 2, 3, 0) == (0, 0, 9)
        assert observe(fn, data, 2, 2, 2**64 - 1) == (0, 0, 9)
        self.check_framed()

    def test_disjoint_windows_with_error_output(self):
        copy = """fn copy(left:bytes, edit right:mutbytes) -> used:word ! reason:word
  on fail fail 8
  right[0] = left[0]
  guard right.len > 1
  return left.len
"""
        fn = self.export(copy + """pub fn caller(edit data:mutbytes, width:word) -> stage size reason:word
  on fail return 0, 0, 0
  match try copy(data[..width], edit data[width,width])
    ok(n) => return 1, n, 0
    err(code) => return 2, 0, code
""", [BYTE, c.c_size_t, WORD])
        for width, result, changed in [
            (1, (2, 0, 8), [4, 4, 8, 9]),
            (2, (1, 2, 0), [4, 7, 4, 9]),
            (3, (0, 0, 0), [4, 7, 8, 9]),
        ]:
            data = (c.c_uint8 * 4)(4, 7, 8, 9)
            assert observe(fn, data, len(data), width) == result
            assert list(data) == changed
        self.check_framed("renderedViews", "renderedObjects")

        # Both kinds of stored octets regain their edited contents on refusal.
        for storage in ["data:u8[4] := ..0", """let data:buffer<u8>
  zero := u8(0)
  buffer.repeat data 4 zero?
  using data"""]:
            fn = self.export(copy + f"""fn seed(edit dst:mutbytes)
  dst[0] = 7
pub fn caller(width:word) -> status first second:word
  {storage}
  if !try seed(edit data[..]) fail
  status = 0
  on fail goto finished
  if try invoke copy(data[..width], edit data[width,width], n, reason)
    status = n
  else
    status = reason
  finished:
  return status, word(data[1]), word(data[2])
""", [WORD])
            assert observe(fn, 1) == (8, 7, 0)
            assert observe(fn, 2) == (2, 0, 7)
            assert observe(fn, 3) == (0, 0, 0)
            self.check_framed("sourceOwnership")

    def test_empty_window_beside_whole_view(self):
        for view, slot, values in [("bytes<u24be>", c.c_uint8, (1, 2, 3, 4, 5, 6)),
                                   ("view<word>", WORD, (1, 0x040506))]:
            fn = self.export(f"""fn touch(empty:{view}, edit whole:mut{view}):word
  guard empty.len == 0
  whole[0] = 9
  return whole.len
pub fn caller(edit data:mut{view}) -> width first last:word
  if try invoke touch(data[0,0], edit data, n)
    return n, data[0], data[n - 1]
  return 0, 0, 0
""", [c.POINTER(slot), c.c_size_t])
            data = (slot * len(values))(*values)
            assert observe(fn, data, len(data)) == (2, 9, 0x040506)
            assert observe(fn, data, 0) == (0, 0, 0)
            self.check_framed("renderedObjects")

    def test_returned_byte_view_of_local_array(self):
        self.source.write_text("""fn borrow(edit src:mutbytes) -> out:mutbytes@src
  return edit src[..]
pub fn caller(edit src:mutbytes) -> out:mutbytes@src
  data:u8[4] := ..0
  return borrow(edit data[..])
""")
        self.assert_rejected([VIVE, "check", self.source], "must derive from 'src'")

    def test_partial_window(self):
        fn = self.export("""places: word
fn first edit calls, rows:word[] -> total ! total
  calls +%= 1
  total = 17
  total = rows[0]
fn head(edit calls, input:word[], n):word
  return first(edit calls, input[..n])
pub fn caller input:word[], n -> success value calls
  calls = 0
  if try invoke head(calls input n got)
    return 1 got calls
  return 0 0 calls
""", [OUT, WORD, WORD])
        rows = (WORD * 1)(42)
        assert observe(fn, rows, 1, 1) == (1, 42, 1)
        assert observe(fn, rows, 1, 0) == (0, 0, 1)
        assert observe(fn, rows, 1, 2) == (0, 0, 0)
        self.check_framed()

    def test_buffer_inputs(self):
        fn = self.export("""places: word
mobile record Bank rows:buffer<word>
fn count<T> rows:T[] => rows.len
fn grow(edit rows:buffer<word>):word
  value := 9
  buffer.put rows value ?
  return rows.len
fn read rows:word[], length => rows.len + length
fn both a b:word[] => 100 * a.len + 10 * b.len + a[0] + b[b.len-1]
pub fn caller seed -> marked forwarded result
  using bank := Bank(..0)
  buffer.reserve bank.rows 4 ?
  guard count(..bank) == 0
  first := seed
  buffer.put bank.rows first ?
  one := read(&bank.rows, grow(edit bank.rows))
  two := read(..bank, grow(edit bank.rows))
  guard count(bank.rows[..1]) == 1
  invoke both(bank.rows, bank.rows[..grow(edit bank.rows)], total)?
  return one two total
""", [WORD])
        assert observe(fn, 7) == (3, 5, 356)
        self.check_framed()

        # A returned child keeps the original backing live across both calls.
        path = self.work / "loan.vive"
        declarations = """places: word
fn select rows:word[] -> result:&word@rows
  result = &rows[0]
fn edit_and_read(edit owner:buffer<word>, rows:word[]):word => rows.len
"""
        fn = self.export(declarations + """fn suffix(rows:word[], i:word) -> item:&word
  return select(rows[i..])
pub fn caller(n:word) -> before after count:word
  using rows:buffer<word> := ..0
  buffer.reserve rows 2 ?
  first := 11
  second := 17
  buffer.put rows first ?
  buffer.put rows second ?
  item := suffix(rows, n)
  old := word(item)
  rows[0] = old + 1
  return old, rows[0], rows.len
""", [WORD])
        assert observe(fn, 1) == (17, 18, 2)
        self.check_framed("sourceOwnership")

        declarations += """pub fn caller(n:word):word
  using rows:buffer<word> := ..0
"""
        for body, reason in [
            ("  item := select(rows)\n  rows[0] = 7\n  return word(item)", "live read span or reference"),
            ("  return edit_and_read(edit rows, rows)", "live read span or reference"),
        ]:
            path.write_text(declarations + body + "\n")
            self.assert_rejected([NATIVE, "export", path, "caller", "vive_caller"], reason)

    def test_repeated_slice_retains_its_backing(self):
        source = """fn pick<T>(flag:bool,a b:T[],i:word):&T@a|b
  r := if flag then &a[i] else &b[0]
  return &r
fn wrap<T>(flag:bool,xs:T[],i:word):&T@xs
  r := pick(flag,xs,xs,i)
  return &r
pub fn caller(n:u16,flag:bool,i:word):word
  row:u16[2] := [n,42]
  xs:u16[] := row[..]
  r := wrap(flag,xs,i)
  value := word(r)
  row[1] = n
  return value +% row[1].bits
"""
        fn = self.export(source, [c.c_uint16, c.c_bool, WORD])
        assert observe(fn, 65535, True, 1)[0] == 65577
        assert observe(fn, 65535, False, 2)[0] == 131070
        out = WORD(17)
        assert not fn(7, True, 2, c.byref(out), None, None) and out.value == 17
        self.check_framed("sourceOwnership")
        path = self.work / "early.vive"
        path.write_text(source.replace("  value := word(r)\n  row[1] = n",
                                       "  row[1] = n\n  value := word(r)"))
        self.assert_rejected([NATIVE, "export", path, "caller", "vive_caller"], "live read span or reference")

    def test_indexed_rows_with_numeric_fields(self):
        fn = self.export("""record Ledger<N> first:N last:N derive copy forget
fn update<N:integer>(k:word, n:N):word
  rows := [Ledger(n,n), Ledger(n,n)]
  rows[k].first = rows[k].first +% 1
  return rows[0].first.bits +% 256 *% rows[1].first.bits
pub fn caller(k:word, n:u8):word => update(k,n)
""", [WORD, c.c_uint8], outputs=1)
        assert observe(fn, 0, 255) == (255 * 256,)
        assert observe(fn, 1, 255) == (255,)
        assert not fn(2, 255, c.byref(WORD()))
        self.check_framed("sourceProgram")

    def test_aliased_array_field_in_generic_worker(self):
        fn = self.export("""record Pixel repr C value:u16 derive copy forget
type Line = Pixel[2]
type Seed = &Pixel
record Grid repr C line:Line derive copy forget
fn write<Pixel:integer>(seed:Seed, i:Pixel):word
  dup p seed
  rows:Grid[1] := [Grid([p, .(3)])]
  xs := edit rows[..]
  items := edit xs[0].line[..]
  cut := word(i)
  left, right := items[..cut], edit items[cut..]
  right[0].value = left[0].value +% 1
  return word(right[0].value)
pub fn caller(i:word):word
  p := Pixel(41)
  return write<word>(&p, i) or return 99
""", [WORD])
        assert [observe(fn, i)[0] for i in range(4)] == [99, 42, 99, 99]
        self.check_framed("sourceProgram")

    def test_incoming_reference_keeps_its_lender(self):
        self.source.write_text("""record Box key:word derive copy forget
pub fn replace(edit current:&Box, other:&Box)
  current = &other
""")
        self.assert_rejected([VIVE, "check", self.source],
                             "borrowed parameter 'current' cannot be rebound")

    def test_overlap_reports_array_field_and_count(self):
        self.source.write_text("""record Frame rows:u8[3] derive copy forget
fn mirror(src:bytes, edit dst:mutbytes)
  dst[0] = src[0]
pub fn caller(n:word)
  frame := Frame([11, 22, 33])
  invoke mirror(frame.rows[..2], edit frame.rows[1,n])?
""")
        self.assert_rejected([VIVE, "check", self.source],
                             "cannot prove frame.rows[0,2] and frame.rows[1,n] disjoint")

    def test_overlap_reports_the_view_held_on_an_indexed_field(self):
        self.source.write_text("""record Entry cells:u16[2] derive copy forget
pub fn held(i:word):word
  cells:u16[2] := [1 2]
  entry := Entry(cells)
  rows:Entry[2] := [entry entry]
  selected:view<u16> := rows[i].cells[..]
  rows[0].cells[0] = 3
  return word(selected[0])
""")
        self.assert_rejected([VIVE, "check", self.source], "Finish using 'selected'")

    def test_mixed_windows_of_an_array_field(self):
        source = """record Frame rows:u16[2] derive copy forget
fn score(cut:word):word
  frame := Frame([41, 5])
  left right := frame.rows[..cut], edit frame.rows[cut..]
  right[0] = left[0] +% 1
  return word(frame.rows[1])
pub fn caller(i:word):word => score(i) or return 99
"""
        fn = self.export(source, [WORD])
        assert [observe(fn, i)[0] for i in range(4)] == [99, 42, 99, 99]
        self.check_framed("sourceOwnership")
        self.source.write_text(source.replace("[cut..]", "[..cut]"))
        self.assert_rejected([VIVE, "check", self.source], "disjoint")

    def test_nested_loan_names_the_lender_and_live_child(self):
        for mode in ("", "edit "):
            self.source.write_text(f"""pub fn caller(edit rows:mutview<u16>, a b c:word):word
  lo mid hi := rows[..a], edit rows[a..b], rows[b..]
  left right := {mode}mid[..c], {mode}mid[c..]
  n := left.len
  mid[0] = 7
  return n + right.len + hi.len
""")
            self.assert_rejected([VIVE, "check", self.source], "'mid'", "Finish using 'right'")

    def test_two_edits_cannot_share_the_whole_indexed_field(self):
        self.source.write_text("""pub record Row repr C cells:u16[4] derive copy forget
pub fn caller(edit rows:mutview<Row>):word
  a b := edit rows[0].cells[..], edit rows[0].cells[..]
  b[0] = 9
  return b.len
""")
        self.assert_rejected([VIVE, "check", self.source], "duplicate slot")

    def test_partitioned_field_keeps_each_permission(self):
        source = """record Frame rows:u16[4] derive copy forget
fn score(a b:word):word
  frame := Frame([1,2,3,4])
  hi mid lo := frame.rows[b..], edit frame.rows[a..b], frame.rows[..a]
  if mid.len == 0
    return lo.len +% hi.len
  mid[0] = lo[0] +% hi[0]
  return word(frame.rows[a])
pub fn caller(a b:word):word => score(a,b) or return 99
"""
        fn = self.export(source, [WORD, WORD])
        assert [observe(fn, a, b)[0] for a, b in
                [(1, 3), (2, 2), (3, 2), (0, 5)]] == [5, 4, 99, 99]
        self.check_framed("sourceOwnership")
        self.source.write_text(source.replace("mid[0] =", "hi[0] ="))
        self.assert_rejected([VIVE, "check", self.source], "mutable typed view")

    def test_typed_prefix_of_a_byte_grant(self):
        fn = self.export("""record Row data:u8[4] derive copy forget
fn stamp(head:view<u8>, edit tail:mutbytes<u16be>):word
  tail[0] = u16(head[0])
  return head.len
pub fn caller(a b:word):word
  row := Row([3,7,11,13])
  n := stamp(row.data[a..b], edit row.data[b..])
  return n +% word(row.data[3])
""", [WORD, WORD])
        assert [observe(fn, start, 2)[0] for start in (0, 1)] == [5, 8]
        self.check_framed("sourceOwnership", "octetLoans")

    def test_indexed_window_saves_a_shared_cut_before_its_count_edits_it(self):
        fn = self.export("""pub record Row repr C cells:u16[3] derive copy forget
fn count(edit a:word):word
  a +%= 1
  return 1
fn mark(head:view<u16>, edit item:mutview<u16>):word
  item[0] = 9
  return head.len
pub fn caller(edit rows:mutview<Row>, i:word, edit a:word):word
  on fail return 99
  return mark(rows[i].cells[..a], edit rows[i].cells[a,count(edit a)])
""", [c.POINTER(c.c_uint16), c.c_size_t, WORD, OUT])
        data = (c.c_uint16 * 3)()
        a = WORD(2)
        assert observe(fn, data, 1, 0, c.byref(a))[0] == 2
        assert a.value == 3 and list(data) == [0, 0, 9]
        assert observe(fn, data, 1, 0, c.byref(a))[0] == 99
        assert a.value == 4 and list(data) == [0, 0, 9]
        self.check_framed("sourceOwnership")

    def test_partitioned_field_arguments(self):
        source = """record Frame data:u16[4] derive copy forget
fn stamp(hi:view<u16>, edit mid:mutview<u16>, bias:word, lo:view<u16>):word
  guard mid.len > 0
  mid[0] = hi[0] +% lo[0]
  return mid.len +% bias
fn score(a b:word):word
  tab := Frame([1,2,3,4])
  invoke stamp(tab.data[b..], edit tab.data[a..b], 7, tab.data[..a], n)?
  return n +% word(tab.data[a])
pub fn caller(a b:word):word
  return score(a,b) or return 99
"""
        fn = self.export(source, [WORD, WORD])
        assert [observe(fn, a, b)[0] for a, b in
                [(1, 3), (2, 2), (3, 2), (1, 5)]] == [14, 99, 99, 99]
        self.check_framed("sourceOwnership")

    def test_workers_hold_the_same_row_through_parent_and_index_aliases(self):
        fn = self.export("""pub record Row repr C data:u16[3] derive copy forget
fn next(edit i:word):word
  i +%= 1
  return 7
fn read(x:view<u16>, tag:word):word => x.len +% tag
fn mark(edit y:mutview<u16>):word
  if y.len > 0
    y[0] = 9
  return y.len
pub fn caller(edit rows:mutview<Row>, edit i:word, a:word):word !{spawn}
  place entries = rows, pos = i
  on fail return 99
  invoke parallel read(rows[i].data[..a],next(edit i),left) | mark(edit entries[pos].data[a..],right)?
  return left +% 10 *% right
""", [c.POINTER(c.c_uint16), c.c_size_t, OUT, WORD])
        rows = (c.c_uint16 * 6)()
        i = WORD(1)
        assert observe(fn, rows, 2, c.byref(i), 1)[0] == 28
        assert list(rows) == [0, 0, 0, 0, 9, 0] and i.value == 2
        assert observe(fn, rows, 2, c.byref(i), 1)[0] == 99
        assert i.value == 2
        self.check_framed("sourceOwnership", "workerSafety")

    def test_window_checks_each_row_before_its_next_index(self):
        source = """record Row data:word[3] derive copy forget
record Box cells:Row[2] derive copy forget
fn tick(edit pos:word, j:word):word
  pos++
  return j
fn read(src:slice<word>):word => src[1]
pub fn caller(i j:word):word
  rows:Box[2] := ..0
  rows[0].cells[0].data[1] = 7
  pos := i
  on fail return pos
  part:slice<word> := rows[pos].cells[tick(edit pos, j)].data[0,2]
  x := part[1]
  y := read(rows[i].cells[word(j)].data[..])
  return pos + x + y
"""
        fn = self.export(source, [WORD, WORD])
        self.check_framed()
        assert [observe(fn, i, j)[0] for i, j in ((0, 0), (0, 2), (2, 0))] == [15, 1, 2]

    def test_reused_nested_editors_keep_distinct_grants(self):
        fn = self.export("""pub record Row repr C data:u8[4] spare:u8[4] score:word derive copy forget
pub record Book repr C pages:Row[2] derive copy forget
fn stamp(head:bytes, edit tail:mutbytes, rest:bytes, edit score:word):word
  tail[0] = head[0]
  score += 1
  return tail.len +% rest.len
fn left(edit books:mutview<Book>, i n:word):word
  place row = books[0].pages[i]
  return stamp(row.data[..n], edit row.data[n..3], row.data[3..], edit row.score)
pub fn caller(edit books:mutview<Book>, i a b:word):word
  x := left(edit books,i,a)
  place row = books[0].pages[i]
  y := stamp(row.spare[..b], edit row.spare[b..3], row.spare[3..], edit row.score)
  z := stamp(row.data[..b], edit row.data[b..3], row.data[3..], edit row.score)
  return x +% y +% z
""", [OUT, c.c_size_t, WORD, WORD, WORD])
        rows = (WORD * 4)()
        data = (c.c_uint8 * 32).from_buffer(rows)
        data[16], data[20] = 41, 12
        assert observe(fn, rows, 1, 1, 1, 2)[0] == 7
        assert data[16:24] == [41, 41, 41, 0, 12, 0, 12, 0] and rows[3] == 3
        self.check_framed("sourceProgram")

    def test_joined_windows_keep_distinct_stores(self):
        fn = self.export("""pub record Row repr C data:u8[4] derive copy forget
fn paint(edit part:mutbytes, tag:word):word
  part[0] = tag
  return part.len
pub fn caller(edit a b:mutview<Row>, i j cut:word):word !{spawn}
  on fail return 99
  invoke parallel paint(edit a[i].data[..cut],42,n) | paint(edit b[j].data[cut..],17,m)?
  return n +% m
""", [BYTE, c.c_size_t, BYTE, c.c_size_t, WORD, WORD, WORD])
        left, right = (c.c_uint8 * 8)(), (c.c_uint8 * 8)()
        assert observe(fn, left, 2, right, 2, 1, 0, 2)[0] == 4
        assert left[4] == 42 and right[2] == 17 and left[6] == 0
        assert observe(fn, left, 2, right, 2, 0, 2, 2)[0] == 99 and left[0] == 0
        self.check_framed("sourceProgram", "workerSeparation")

    def test_nested_grants_follow_distinct_arrays_and_typed_subscripts(self):
        fn = self.export("""pub record Block repr C data:u8[8] derive copy forget
pub record Row repr C left:Block[2] right:Block[2] derive copy forget
fn stamp(edit head tail:mutbytes<u16be>):word
  head[0] = 258
  tail[0] = 772
  return head.len +% tail.len
pub fn caller(edit rows:mutview<Row>, i:i32, j:u8, cut:word):word
  on fail return 99
  return stamp(edit rows[i].left[j].data.u16be[..cut], edit rows[i].right[j].data.u16be[cut..])
""", [BYTE, c.c_size_t, c.c_int32, c.c_uint8, WORD])
        data = (c.c_uint8 * 32)()
        assert observe(fn, data, 1, 0, 1, 1)[0] == 4
        assert data[8:10] == [1, 2] and data[26:28] == [3, 4]
        assert observe(fn, data, 1, -1, 0, 1)[0] == 99
        self.check_framed("sourceProgram")

    def test_nested_fields_share_the_edited_row(self):
        fn = self.export("""pub record Page repr C left:u8[4] right:u8[4] derive copy forget
pub record Book repr C pages:Page[2] cover:u8[4] derive copy forget
fn advance(edit i:word, edit j:word):word
  i += 1
  j += 1
  return j
fn stamp(src:bytes, tag:word, edit cover:mutbytes, edit dst:mutbytes):word
  cover[0] = tag
  dst[0] = src[0]
  return dst[0]
pub fn caller(edit books:mutview<Book>, edit i:word, edit j:word):word
  on fail return 88
  return stamp(books[i].pages[j].left[..], advance(edit i, edit j), edit books[i].cover[..], edit books[i].pages[j].right[..])
""", [BYTE, c.c_size_t, OUT, OUT])
        data = (c.c_uint8 * 40)()
        data[28] = 7
        i, j = WORD(1), WORD(1)
        assert observe(fn, data, 2, c.byref(i), c.byref(j))[0] == 7
        assert (i.value, j.value, data[32], data[36]) == (2, 2, 7, 2)
        self.check_framed("sourceOwnership")

    def test_closure_captures_a_partitioned_row_for_editing(self):
        self.source.write_text("""pub record Row repr C data:u16[4] derive copy forget
fn stamp(head:view<u16>, edit tail:mutview<u16>):word
  tail[0] = head[0]
  return tail.len
pub fn caller(edit rows:mutview<Row>, i cut:word):word
  write := fn():word => stamp(rows[i].data[..cut], edit rows[i].data[cut..])
  return write()
""")
        self.check_framed()

    def test_resident_cuts_keep_bound_edits_on_preflight_refusal(self):
        fn = self.export("""record Box n:word derive copy forget
record Row data:u8[5] jobs:Box[1] derive copy forget
fn shift(edit a:word, b:word):word
  a = b
  return 7
fn mark(head:view<u8>, tag:word, edit mid:mutbytes<u16be>, tail:view<u8>, edit saved:word):word
  saved = head.len +% tail.len
  mid[0] = u16(tag)
  return mid.len
pub fn caller(edit a:word, b:word):word
  rows := [Row([0,0,0,0,0], [Box(0)])]
  on fail return 99
  match try mark(rows[0].data[..a], shift(edit a,b), edit rows[0].data[a..4], rows[0].data[4..], edit rows[0].jobs[0].n)
    ok(n) => return n +% rows[0].jobs[0].n +% word(rows[0].data[2])
    err => return 90 +% rows[0].jobs[0].n
""", [OUT, WORD])
        for first, next_cut, expected in [(0, 1, 9), (2, 1, 99), (1, 4, 92)]:
            a = WORD(first)
            assert observe(fn, c.byref(a), next_cut)[0] == expected
            assert a.value == next_cut
        self.check_framed("sourceOwnership")

    def test_packed_cuts_share_a_snapshot_with_a_field_edit(self):
        source = """pub record Row repr C n:word data:u8[8] derive copy forget
fn stamp(head:bytes<u16be>, edit body:mutbytes<u16be>, rest:bytes<u16be>, edit saved:word, mode:word):word
  saved = head.len +% rest.len
  body[0] = 258
  if mode == 2
    fault()
  guard mode == 0
  return body.len
pub fn caller(edit rows:mutview<Row>, i a b mode:word):word
  on fail return 99
  match try stamp(rows[i].data.u16be[..a], edit rows[i].data.u16be[a..b], rows[i].data.u16be[b..], edit rows[i].n, mode)
    ok(n) => return n
    err => return 98
"""
        fn = self.export(source, [OUT, c.c_size_t, WORD, WORD, WORD, WORD])
        row = (WORD * 2)(9, 0)
        result = WORD(100)
        assert not fn(row, 1, 0, 1, 2, 2, c.byref(result), None, None)
        assert list(row) == [9, 0] and result.value == 100
        assert observe(fn, row, 1, 0, 1, 2, 1)[0] == 98
        assert row[0] == 3 and bytes(row)[10:12] == bytes([1, 2])
        self.check_framed("sourceOwnership")
        self.source.write_text(source.replace("mutbytes<u16be>", "mutbytes<u16le>"))
        self.assert_rejected([VIVE, "check", self.source], "expected mutbytes<u16le>, found mutbytes<u16be>")

    def test_reading_a_resident_window_length_precedes_a_later_edit(self):
        source = """pub record Row repr C score:word data:u8[5] derive copy forget
fn bump(edit i:word):word
  i = 1
  return 7
fn paint(edit data:mutbytes<u16be>, n:word, edit score:word):word
  data[0] = 258
  score = n
  guard n == 0
  return data.len
pub fn caller(edit rows:mutview<Row>, edit i:word):word
  on fail return 99
  if try invoke paint(edit rows[i].data.u16be[..], bump(edit i), edit rows[i].score, out)
    return out
  return 88
"""
        for cut, index in [("[..]", 2), ("[0,2]", 1)]:
            fn = self.export(source.replace("[..]", cut), [OUT, c.c_size_t, OUT])
            row, i = (WORD * 2)(10, 0), WORD(2)
            assert observe(fn, row, 1, c.byref(i))[0] == 99
            assert i.value == index and list(row) == [10, 0]
            i.value = 0
            assert observe(fn, row, 1, c.byref(i))[0] == 88
            assert i.value == 1 and row[0] == 7 and bytes(row)[8:10] == bytes([1, 2])
            self.check_framed("sourceOwnership")

    def test_whole_packed_projections_keep_trailing_bytes_in_an_edited_row(self):
        source = """type Cell = bytes<u16be>
pub record Row repr C n:word body:u8[5] head:u8[3] derive copy forget
fn stamp(head:bytes<u16be>, edit data:mutbytes<u16be>, edit n:word, mode:word):word
  n = head.bytes.len +% data.bytes.len
  data[0] = head[0]
  data.bytes[4] = head.bytes[2]
  if mode == 2
    fault()
  guard mode == 0
  return data.len
pub fn caller(edit rows:mutview<Row>, i mode:word):word
  on fail return 99
  return stamp(rows[i].head.Cell, edit rows[i].body.Cell, edit rows[i].n, mode)
"""
        fn = self.export(source, [OUT, c.c_size_t, WORD, WORD])
        row = (WORD * 2)(9, 0)
        payload = (c.c_uint8 * 8).from_buffer(row, 8)
        payload[:] = [4, 5, 6, 7, 8, 1, 2, 3]
        before = bytes(row)
        out = WORD(71)
        assert not fn(row, 1, 0, 2, c.byref(out), None, None)
        assert bytes(row) == before and out.value == 71
        assert observe(fn, row, 1, 0, 1)[0] == 99
        assert row[0] == 8 and list(payload) == [1, 2, 6, 7, 3, 1, 2, 3]
        assert observe(fn, row, 1, 0, 0)[0] == 2
        self.check_framed("sourceOwnership")
        self.source.write_text(source.replace("mutbytes<u16be>", "mutbytes<u16le>"))
        self.assert_rejected([VIVE, "check", self.source], "expected mutbytes<u16le>, found mutbytes<u16be>")

    def test_nested_packed_fields_share_the_array_across_an_index_edit(self):
        fn = self.export("""pub record Row repr C left:u8[3] right:u8[3] tail:u8[3] derive copy forget
pub record Group repr C rows:Row[2] derive copy forget
fn next(edit i:word, edit j:word):word
  i = 1
  j = 1
  return 1
fn store(a:bytes<u16be>, n:word, edit b:mutbytes<u16be>, edit tail:mutbytes<u16be>):word
  b[0] = a[0]
  tail.bytes[2] = 57
  return n +% b.bytes.len +% tail.bytes.len
pub fn caller(edit groups:mutview<Group>, edit i:word, edit j:word):word
  return store(groups[i].rows[j].left.u16be[..], next(edit i, edit j),
               edit groups[i].rows[j].right.u16be[..], edit groups[i].rows[j].tail.u16be)
""", [BYTE, c.c_size_t, OUT, OUT])
        data = (c.c_uint8 * 36)(5, 6)
        expect = bytearray(data)
        expect[3:5] = expect[:2]  # groups[0].rows[0].right
        expect[17] = 57  # groups[0].rows[1].tail[2]
        i, j = WORD(0), WORD(0)
        assert observe(fn, data, 2, c.byref(i), c.byref(j))[0] == 6
        assert i.value == j.value == 1
        assert bytes(data) == expect
        self.check_framed("sourceOwnership")

    def test_workers_lend_whole_packed_fields_of_a_nested_array(self):
        header = """pub record Row repr C a:u8[3] b:u8[3] derive copy forget
pub record Group repr C rows:Row[2] derive copy forget
fn next(edit i:word):word
  i = 1
  return 5
fn mark(edit dst:mutbytes<u16be>, n:word):word
  dst.bytes[2] = n
  return dst.len
pub fn caller(edit groups:mutview<Group>, edit i:word):word !{spawn}
"""
        left = "edit groups[0].rows[i].a.u16be, next(edit i)"
        right = "edit groups[0].rows[i].b.u16be, 8"
        for body in [f"""  invoke parallel mark({left}, x) | mark({right}, y)?
  return x +% y
""", f"""  scope
    x := spawn mark({left})
    y := foreground mark({right})
    return (await x) +% y
"""]:
            fn = self.export(header + body, [BYTE, c.c_size_t, OUT])
            data, i = (c.c_uint8 * 12)(), WORD(0)
            assert observe(fn, data, 1, c.byref(i))[0] == 2 and i.value == 1
            expect = bytearray(12)
            expect[2], expect[11] = 5, 8
            assert bytes(data) == expect
            self.check_framed("dispatchEntry", "workerSeparation")

    def test_partition_indexed_octets_across_an_edit(self):
        source = """pub record Row repr C data:u8[5] derive copy forget
fn advance(edit i:word):word
  i += 1
  return i
fn stamp(lo:bytes, bias:word, edit mid:mutbytes<u16be>, hi:view<u8>):word
  mid[0] = 258
  guard hi.len > 0
  return lo.len +% mid.len +% hi.len +% bias
pub fn caller(edit rows:mutview<Row>, edit i:word, a b:word):word
  on fail return 88
  if try invoke stamp(rows[i].data[..a], advance(edit i), edit rows[i].data[a..b], rows[i].data[b..], out)
    return out
  return 99
"""
        fn = self.export(source, [BYTE, c.c_size_t, OUT, WORD, WORD])
        for row, stop, result, next_row, written in [
                (0, 3, 5, 1, True), (0, 5, 99, 1, True),
                (0, 6, 88, 1, False), (2, 3, 88, 2, False)]:
            data = (c.c_uint8 * 10)()
            i = WORD(row)
            assert observe(fn, data, 2, c.byref(i), 1, stop)[0] == result
            assert i.value == next_row
            assert bytes(data) == (bytes([0, 1, 2]) + bytes(7) if written else bytes(10))
        self.check_framed("sourceOwnership")
        self.source.write_text(source.replace("edit rows[i]", "edit rows[b]"))
        self.assert_rejected([VIVE, "check", self.source], "'rows' has a live")

    def test_readers_share_a_cut_on_both_sides_of_an_edit(self):
        for a, low in [("a", 1), ("", 0)]:
            fn = self.export(f"""fn count(full:bytes, edit tail:mutbytes, short:bytes) -> size:word ! reason:word
  on fail fail 91
  tail[0] = 9
  guard short.len > 0
  return full.len +% short.len
pub fn caller(edit data:mutbytes, a b n:word):word
  on fail return 99
  match try count(data[{a}..b], edit data[b..], data[{a or "0"},n])
    ok(size) => return size
    err(code) => return code
""", [BYTE, c.c_size_t, WORD, WORD, WORD])
            data = (c.c_uint8 * 6)()
            assert observe(fn, data, 6, low, 4, 5 - low)[0] == 99 and not any(data)
            assert observe(fn, data, 6, low, 4, 2)[0] == 6 - low and data[4] == 9
            data[4] = 0
            assert observe(fn, data, 6, low, 4, 0)[0] == 91 and data[4] == 9
            self.check_framed("sourceOwnership", "byteAuthority")

    def test_empty_roles_at_a_repeated_cut(self):
        self.source.write_text("""fn len(empty full:bytes, edit tail:mutbytes):word
  for i in 0..tail.len
    tail[i] = 7
  return empty.len +% full.len
pub fn caller(edit data:mutbytes, cut:word):word
  return len(data[..0], data[..cut], edit data[cut..])
""")
        self.check_framed("renderedExport")
        fn = self.export("""fn count(short:bytes, edit vacant:mutbytes, full:bytes, edit tail:mutbytes):word
  tail[0] = 7
  return short.len +% vacant.len +% full.len
pub fn caller(edit data:mutbytes, a b:word):word
  return count(data[a,0], edit data[a,0], data[a..b], edit data[b..])
""", [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 6)()
        assert observe(fn, data, 6, 1, 4)[0] == 3 and data[4] == 7
        self.check_framed("byteAuthority", "renderedExport")

    def test_nested_workers_share_the_array_and_select_each_field_in_order(self):
        (self.work / "wire.vive").write_text("""type Cell = bytes<u16be>
pub record Row repr C left:u8[4] right:u8[4] derive copy forget
pub record Grid repr C rows:Row[2] derive copy forget
pub fn advance(edit i j:word):word
  i +%= 1
  j +%= 1
  return j
pub fn count(x:Cell, tag:word):word => x.len +% tag
pub fn paint(edit x:mutbytes<u16be>):word
  x[0] = 258
  return x.len
pub family Work name layout
  pub fn {name}(edit grid:mutview<Grid>, edit i j:word):word !{spawn}
    scope
      a := spawn count(grid[i].rows[j].left.Cell[..1], advance(edit i, edit j))
      b := spawn paint(edit grid[i].rows[j].left.{layout}[1..])
      c := foreground paint(edit grid[i].rows[j].right.Cell[..])
      return (await a) +% (await b) +% c
""")
        source = """import "wire.vive" (Row,Grid,Work)
type Pair = bytes<u16be>
instantiate Work caller Pair
"""
        fn = self.export(source, [BYTE, c.c_size_t, OUT, OUT])
        data, i, j = (c.c_uint8 * 16)(), WORD(), WORD()
        assert observe(fn, data, 1, c.byref(i), c.byref(j))[0] == 5
        assert (i.value, j.value) == (1, 1)
        want = bytes(2) + bytes([1, 2]) + bytes(8) + bytes([1, 2]) + bytes(2)
        assert bytes(data) == want
        i.value, result = 0, WORD(37)
        assert not fn(data, 1, c.byref(i), c.byref(j), c.byref(result), None, None)
        assert (i.value, j.value, result.value) == (1, 2, 37) and bytes(data) == want
        self.check_framed("sourceTaskObservations", "dispatchEntry", "workerSeparation")
        self.source.write_text(source.replace("Pair", "Cell").replace("u16be", "u32le"))
        self.assert_rejected([VIVE, "check", self.source])

    def test_reused_worker_cut_pins_its_sibling_index(self):
        fn = self.export("""pub record Row repr C left:u8[4] middle:u8[4] right:u8[4] derive copy forget
pub record Grid repr C rows:Row[2] derive copy forget
fn next(edit j:word):word
  j +%= 1
  return j
fn first(head:bytes, n:word, edit side:mutbytes):word
  side[0] = 1
  return head.len +% n
fn last(edit middle tail:mutbytes):word
  middle[0] = 3
  tail[0] = 2
  return 1
pub fn caller(edit grid:mutview<Grid>, edit j:word):word !{spawn}
  invoke parallel first(grid[0].rows[j].left[..2], next(edit j), edit grid[0].rows[1].right[..], a) | last(edit grid[0].rows[j].middle[..], edit grid[0].rows[j].left[2..], b)?
  return a +% b
""", [BYTE, c.c_size_t, OUT])
        data, j = (c.c_uint8 * 24)(), WORD()
        assert observe(fn, data, 1, c.byref(j))[0] == 4 and j.value == 1
        assert bytes(data) == bytes([0, 0, 2, 0, 3]) + bytes(15) + bytes([1, 0, 0, 0])
        self.check_framed("dispatchEntry", "workerSeparation")

    def test_worker_keeps_two_earlier_field_selections(self):
        fn = self.export("""pub record Row repr C x:u8[2] y:u8[2] z:u8[2] derive copy forget
fn next(edit i:word):word
  i +%= 1
  return i
fn mark(edit a:mutbytes, n:word)
  a[0] = n
fn finish(edit z y x:mutbytes)
  z[0] = 3
  y[0] = 4
  x[0] = 5
pub fn caller(edit rows:mutview<Row>, edit i:word):word !{spawn}
  scope
    a := spawn mark(edit rows[i].x[..1], next(edit i))
    b := spawn mark(edit rows[i].y[..1], next(edit i))
    foreground finish(z: edit rows[i].z[..], y: edit rows[i].y[1..], x: edit rows[i].x[1..])
    await a
    await b
    return i
""", [BYTE, c.c_size_t, OUT])
        data, i = (c.c_uint8 * 12)(), WORD()
        assert observe(fn, data, 2, c.byref(i))[0] == 2
        assert bytes(data) == bytes([1, 5, 0, 0, 0, 0, 0, 0, 2, 4, 3, 0])
        self.check_framed("sourceTaskObservations", "workerSeparation")

    def test_workers_cut_a_byte_view_in_packed_cells(self):
        fn = self.export("""type Cell = bytes<u16be>
fn count(x:Cell):word => x.len
fn stamp(edit x:mutbytes<u16be>)
  x[0] = 258
pub fn caller(edit data:mutbytes, n:word):word !{spawn}
  invoke parallel count(data.Cell[..n], a) | stamp(edit data.u16be[n..])?
  return a
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 5)(9, 8, 7, 6, 5)
        assert observe(fn, data, 5, 1)[0] == 1 and bytes(data) == bytes([9, 8, 1, 2, 5])
        self.check_framed("dispatchEntry", "workerSeparation")

    def test_opened_member_keeps_the_other_parents_cuts(self):
        fn = self.export("""pub record Row repr C cells:u16[2] derive copy forget
fn write(edit mid:mutbytes, tail:bytes, fields:view<u16>):word
  mid[0] = 9
  return tail.len +% word(fields[0])
pub fn caller(edit data:mutbytes, rows:view<Row>, i a b:word):word
  on fail return 99
  return write(edit data[a..b], data[b..], rows[i].cells[..])
""", [BYTE, c.c_size_t, c.c_void_p, c.c_size_t, WORD, WORD, WORD])
        data = (c.c_uint8 * 3)()
        row = (c.c_uint16 * 2)(7, 12)
        assert observe(fn, data, 3, row, 1, 1, 1, 2)[0] == 99 and not any(data)
        assert observe(fn, data, 3, row, 1, 0, 1, 2)[0] == 8 and data[1] == 9
        self.check_framed("sourceOwnership", "byteAuthority")

    def test_invoke_splits_two_names_for_one_place(self):
        source = """fn use(edit mid:mutbytes, rest:bytes):word
  mid[0] = 9
  return rest.len
pub fn caller(edit data:mutbytes, a b:word):word
  place row = data
  place boundary = b
  invoke use(edit data[a..b], row[boundary..], n)?
  return n
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 3)()
        assert observe(fn, data, 3, 1, 2)[0] == 1 and list(data) == [0, 9, 0]
        self.check_framed()
        self.source.write_text(source.replace("row[boundary..]", "row[a..]"))
        self.assert_rejected([VIVE, "check", self.source], "disjoint")

    def test_readers_can_share_the_end_of_a_prefix(self):
        fn = self.export("""fn count(edit tail:mutbytes, part full:bytes):word
  if tail.len > 0
    tail[0] = 9
  return part.len *% 10 +% full.len
pub fn caller(edit data:mutbytes, first cut:word):word
  on fail return 99
  a := count(edit data[cut..cut], data[cut..cut], data[cut..])
  b := count(edit data[cut..], data[first..cut], data[..cut])
  return a +% b
""", [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 6)()
        assert observe(fn, data, 6, 5, 4)[0] == 99 and not any(data)
        assert observe(fn, data, 6, 1, 4)[0] == 36 and data[4] == 9
        self.check_framed("sourceOwnership", "byteAuthority")

    def test_leading_readers_can_overlap_across_a_cut(self):
        fn = self.export("""fn count(a b c:bytes, edit tail:mutbytes):word
  tail[0] = 7
  return a.len *% 100 +% b.len *% 10 +% c.len
pub fn caller(edit data:mutbytes, mid cut:word):word
  on fail return 99
  return count(data[..=mid], data[1..=mid], data[mid..cut], edit data[cut..])
""", [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 6)()
        assert observe(fn, data, 6, 2, 2)[0] == 99 and not any(data)
        assert observe(fn, data, 6, 2, 4)[0] == 322 and data[4] == 7
        self.check_framed("sourceOwnership", "byteAuthority")

    def test_tuple_keeps_inclusive_and_empty_cuts(self):
        fn = self.export("""fn suffix(edit data:mutbytes, cut:word):word
  a b c d := data[..cut], data[cut..cut], edit data[cut..cut], data[cut..]
  return d.len
pub fn caller(edit data:mutbytes, a b:word):word
  on fail return 99
  n := suffix(edit data,b)
  head mid tail := data[..=a], data[a..b], edit data[b..]
  tail[0] = 9
  return n +% head.len +% mid.len
""", [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 4)()
        assert observe(fn, data, 4, 0, 0)[0] == 99 and not any(data)
        assert observe(fn, data, 4, 1, 2)[0] == 5 and data[2] == 9
        self.check_framed("sourceOwnership", "byteAuthority")

    def test_workers_keep_the_first_selected_row_across_an_index_edit(self):
        client = """pub record Row repr C data:u8[8] derive copy forget
fn advance(edit i:word):word
  i +%= 1
  return i
fn size(x:bytes, tag:word):word => x.len +% tag
fn paint(edit x:mutbytes<u16be>):word
  x[0] = 258
  return x.len
pub fn caller(edit rows:mutview<Row>, edit i:word, cut:word):word !{spawn}
"""
        for body in ("""  scope
    job := spawn size(rows[i].data[1..cut], advance(edit i))
    n := foreground paint(x: edit rows[i].data[cut..7])
    return (await job) +% n
""", """  invoke parallel size(rows[i].data[1..cut], advance(edit i), a) | paint(rows[i].data[cut..7], b)?
  return a +% b
""", """  match parallel size(rows[i].data[1..cut], advance(edit i)) | paint(edit rows[i].data[cut..7])
    ok(a),ok(b) => return a +% b
    ok(a),err => return a
    err,ok(b) => return b
    err,err => return 99
    unstarted => return 99
"""):
            fn = self.export(client + body, [BYTE, c.c_size_t, OUT, WORD])
            rows, i = (c.c_uint8 * 16)(), WORD()
            assert observe(fn, rows, 2, c.byref(i), 3)[0] == 5
            assert i.value == 1 and bytes(rows) == bytes(3) + bytes([1, 2]) + bytes(11)
            rows, i, result = (c.c_uint8 * 16)(), WORD(), WORD(37)
            assert not fn(rows, 2, c.byref(i), 8, c.byref(result), None, None)
            assert i.value == 1 and not any(rows) and result.value == 37
            self.check_framed("sourceOwnership", "workerSeparation", "byteAuthority")

    def test_workers_on_strided_rows(self):
        fn = self.export("""table order u8
  0 2 1 3
fn mark(edit data:mutbytes, first width pitch count mask:word)
  let i:word
  ctz i mask
  lane := order[i]
  let row:mutbytes
  bytes.window row data first width pitch count lane ?
  if row.len != 0
    row[0] = 37
  drop(row)
pub fn caller(edit data:mutbytes, cut first width pitch count mask:word):word !{spawn}
  invoke parallel mark(edit data[..cut], first,width,pitch,count,mask) | mark(edit data[cut..], first,width,pitch,count,1)?
  return data.len
""", [BYTE, c.c_size_t] + [WORD] * 6)
        data = (c.c_ubyte * 12)()
        assert observe(fn, data, 12, 6, 4, 2, -2, 3, 4)[0] == 12
        assert [i for i, x in enumerate(data) if x] == [2, 10]
        data = (c.c_ubyte * 12)()
        result = WORD(19)
        assert not fn(data, 12, 6, 3, 2, -2, 3, 1, c.byref(result), None, None)
        assert observe(fn, data, 12, 6, 999, 0, -2, 3, 2)[0] == 12
        assert not any(data)
        for mask in (8, 0):
            data = (c.c_ubyte * 12)()
            assert not fn(data, 12, 6, 4, 2, -2, 3, mask, c.byref(result), None, None)
            assert result.value == 19 and data[10] == 37 and sum(data) == 37
        self.check_framed("workerSeparation", "dispatchEntry", "interleaving")

    def test_workers_can_both_read_a_writable_parent(self):
        fn = self.export("""fn peek(xs:bytes):word
  return xs[0]
fn mark(edit ys:mutbytes, part:bytes)
  ys[0] = part[0]
pub fn caller(edit xs ys:mutbytes, skip:word):word !{spawn}
  rest := xs[skip..]
  invoke parallel peek(xs, a) | mark(edit ys, rest)?
  return a
""", [BYTE, c.c_size_t] * 2 + [WORD])
        xs = (c.c_uint8 * 4)(17, 3, 31, 19)
        ys = (c.c_uint8 * 2)(0, 9)
        assert observe(fn, xs, 4, ys, 2, 2)[0] == 17
        assert list(xs) == [17, 3, 31, 19] and list(ys) == [31, 9]
        self.check_framed("workerSeparation", "dispatchEntry", "interleaving")

    def test_workers_match_a_copied_and_a_borrowed_variant(self):
        fn = self.export("""record Point value:word weight:word derive copy forget
variant Mark = Missing | Scored point:Point derive copy forget
fn score(take mark:Mark):word
  match mark
    Missing => return 1
    Scored(p) => return p.value +% p.weight
fn describe(mark:&Mark) -> kind weight:word
  kind = mark.tag
  match mark
    Missing => weight = 9
    Scored(p) => weight = p.weight
pub fn caller(x:word) -> total kind:word !{spawn}
  let mark:Mark
  if x == 0
    mark = Missing()
  else
    mark = Scored(Point(x, 3))
  row := mark
  invoke parallel score(move row, a) | describe(&mark, kind, b)?
  total = a +% b
""", [WORD])
        assert observe(fn, 0)[:2] == (10, 0)
        assert observe(fn, 7)[:2] == (13, 1)
        self.check_framed("workerSeparation", "scheduledReturn", "dispatchEntry", "interleaving")

    def test_worker_reads_and_returns_a_mobile_record(self):
        fn = self.export("""pub record Score code:word fallback:word derive copy forget
mobile resource Job score:Score
fn choose(edit job:Job) -> n:word
  code := job.score.code
  unpack job score
  saved := score
  pack job score
  if code == 0
    n = saved.fallback
  else
    n = code
fn idle()
  return
pub fn caller(code:word):word !{spawn}
  job := Job(Score(code, 9))
  on fail
    unpack job old
    fail
  invoke parallel choose(edit job, n) | idle()?
  unpack job original
  return n +% original.code
""", [WORD])
        assert observe(fn, 0)[0] == 9
        assert observe(fn, 13)[0] == 26
        self.check_framed("workerSeparation", "scheduledReturn", "dispatchEntry", "interleaving")

    def test_workers_compare_both_halves(self):
        for kind, cell, last in (("bytes", c.c_uint8, 4), ("view<u16>", c.c_uint16, 259), ("word[]", WORD, 4)):
            fn = self.export(f"""fn equal(a b:{kind}):word
  return a == b
pub fn caller(a b:{kind}, n:word):word !{{spawn}}
  same := a == b
  invoke parallel equal(a[..n], b[..n], prefix) | equal(a[n..], b[n..], suffix)?
  return prefix + suffix + same
""", [c.POINTER(cell), c.c_size_t] * 2 + [WORD])
            a = (cell * 3)(1, 2, 3)
            b = (cell * 3)(1, 2, last)
            assert observe(fn, a, 3, a, 3, 0)[0] == 3
            assert observe(fn, a, 3, b, 3, 2)[0] == 1
            assert observe(fn, a, 3, a, 2, 2)[0] == 1
            self.check_framed("dispatchEntry", "interleaving")

    def test_workers_narrow_read_only_ranges(self):
        fn = self.export("""fn indexed(xs:word[], i:word):word
  return xs[i]
fn window(xs:word[], lo hi:word):word
  tail := xs[lo..]
  part := tail[..hi]
  return indexed(part, 1)
fn first(xs:span, lo:word):word
  tail := xs[lo..]
  weights:word[3] := .(1 2 3)
  scale := weights[lo..]
  return tail[0] *% scale[0]
pub fn caller(xs:word[], ys:span, lo hi:word):word !{spawn}
  invoke parallel window(xs, lo, hi, l) | first(ys, lo, r)?
  return l +% r
""", [c.POINTER(WORD), c.c_size_t] * 2 + [WORD, WORD])
        xs, ys = (WORD * 4)(3, 5, 7, 9), (WORD * 3)(17, 19, 23)
        assert observe(fn, xs, 4, ys, 3, 1, 2)[0] == 45
        result = WORD(71)
        for lo, hi in ((1, 1), (2, 3), (3, 0)):
            assert not fn(xs, 4, ys, 3, lo, hi, c.byref(result), None, None)
            assert result.value == 71
        self.check_framed("workerSeparation", "dispatchEntry", "interleaving")

    def test_partition_spans_worker_arguments(self):
        source = """fn mark(edit lo:mutbytes)
  if lo.len > 0
    lo[0] = 8
fn copy(mid:bytes, edit hi:mutbytes)
  if mid.len > 0 && hi.len > 0
    hi[0] = mid[0]
pub fn caller(edit data:mutbytes, a b:word):word !{spawn}
  invoke parallel copy(data[a..b], edit data[b..]) | mark(edit data[..a])?
  return data.len
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 4)(1, 2, 3, 4)
        assert observe(fn, data, 4, 1, 2)[0] == 4
        assert list(data) == [8, 2, 2, 4]
        self.check_framed("workerSeparation", "dispatchEntry")
        self.source.write_text(source.replace("edit data[b..]", "edit data[a..]"))
        self.assert_rejected([VIVE, "check", self.source], "disjoint")

    def test_partition_keeps_bounds_before_an_edit(self):
        for ty, scalar in [("word", WORD), ("i16", c.c_int16)]:
            fn = self.export(f"""fn skip(edit cut:{ty}):{ty}
  cut = cut +% 1
  return cut
fn mark(lo:bytes, tag:{ty}, edit mid:mutbytes, hi:bytes):word
  mid[0] = u8(tag)
  return lo.len +% mid.len +% hi.len
pub fn caller(edit data:mutbytes, start limit:{ty}):word
  cut := start
  return mark(data[..cut], skip(edit cut), edit data[cut..limit], data[limit..])
""", [BYTE, c.c_size_t, scalar, scalar])
            data = (c.c_uint8 * 4)(4, 5, 6, 7)
            assert observe(fn, data, 4, 1, 3)[0] == 3
            assert list(data) == [4, 5, 2, 7]
            self.check_framed("sourceOwnership")

    def test_partial_partition_checks_the_earlier_endpoint(self):
        fn = self.export("""fn change(edit cut:word next:word):word
  cut = next
  return cut
fn stamp(edit left:mutbytes, tag:word, edit right:mutbytes):word
  left[0] = tag
  right[0] = tag
  return left.len +% right.len
pub fn caller(edit data:mutbytes, start high next:word):word
  cut := high
  return stamp(edit data[start..cut], change(edit cut,next), edit data[cut..])
""", [BYTE, c.c_size_t, WORD, WORD, WORD])
        data = (c.c_uint8 * 6)()
        assert observe(fn, data, 6, 1, 3, 4)[0] == 4
        assert list(data) == [0, 4, 0, 0, 4, 0]
        value = WORD(99)
        assert not fn(data, 6, 1, 3, 2, c.byref(value), None, None)
        assert value.value == 99 and list(data) == [0, 4, 0, 0, 4, 0]
        self.check_framed("sourceOwnership")

    def test_returned_alias_keeps_the_shared_prefix_live(self):
        fn = self.export("""fn split(edit data:mutbytes, cut:word) -> head:bytes tail:mutbytes
  place body = data
  return data[..cut], body[cut..]
pub fn caller(edit data:mutbytes, cut:word):word
  head tail := split(edit data,cut)
  tail[0] = head[head.len - 1]
  return tail.len
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 4)(2, 7, 11, 13)
        assert observe(fn, data, 4, 2)[0] == 2
        assert list(data) == [2, 7, 7, 13]
        self.check_framed("sourceOwnership")

    def test_returned_partition_keeps_the_original_byte_offsets(self):
        fn = self.export("""pub record Row repr C data:u8[8] derive copy forget
fn split(edit rows:mutview<Row>, i a b:word) -> lo mid hi:mutbytes<u16be>
  return rows[i].data[..a], rows[i].data[a..b], rows[i].data[b..]
pub fn caller(edit rows:mutview<Row>, i a b:word):word
  on fail return 99
  lo mid hi := split(edit rows,i,a,b)
  mid[0] = 258
  return lo.len +% mid.len +% hi.len
""", [BYTE, c.c_size_t, WORD, WORD, WORD])
        for a, b, length in [(2, 6, 4), (3, 6, 3), (4, 6, 4), (5, 6, 99), (2, 9, 99)]:
            data = (c.c_uint8 * 8)()
            assert observe(fn, data, 1, 0, a, b)[0] == length
            want = bytearray(8)
            if length != 99:
                want[a:a+2] = bytes([1, 2])
            assert bytes(data) == want
        self.check_framed("sourceOwnership")

    def test_returned_partition_separates_workers(self):
        fn = self.export("""fn split<T>(edit xs:mutview<T>, cut:word) -> lo mid hi:mutview<T>
  return xs[..1], xs[1..cut], xs[cut..]
fn write(edit xs:mutview<u32>)
  xs[0] = 27
pub fn caller(edit data:mutview<u32>, cut:word):word !{spawn}
  lo mid hi := split(edit data,cut)
  invoke parallel write(edit lo) | write(edit hi)?
  return mid.len
""", [c.POINTER(c.c_uint32), c.c_size_t, WORD])
        data = (c.c_uint32 * 4)(1, 2, 3, 4)
        assert observe(fn, data, 4, 3)[0] == 2
        assert list(data) == [27, 2, 3, 27]
        self.check_framed("workerSeparation", "dispatchEntry")

    def test_workers_on_exchanged_lenders(self):
        class Packet(c.Structure):
            _fields_ = [("data", c.c_uint16 * 3), ("tags", c.c_uint32 * 2)]

        fn = self.export("""record Packet repr C data:u16[3] tags:u32[2] derive copy forget

fn order<T>(edit a b:mutview<T>, flip:word) -> x y:mutview<T>@a|b
  if flip != 0
    x y = edit b[..], edit a[..]
  else
    x y = edit a[..], edit b[..]
  return x, y

fn fields(edit p q:mutview<Packet>, flip cut:word) -> x:mutview<u16>@p|q y:mutview<u32>@p|q
  a b := order(edit p, edit q, flip)
  l r := order(edit a[..cut], edit b[cut..], 1)
  return l[0].data[..], r[0].tags[..]

fn paint<T>(edit xs:mutview<T>, ink:T)
  xs[1] = ink

pub fn caller(edit p q:mutview<Packet>, flip cut:word):word !{spawn}
  x y := fields(edit p, edit q, flip, cut)
  total := x.len +% y.len
  invoke parallel paint(edit x, 12) | paint(edit y, 34)?
  return total
""", [c.POINTER(Packet), c.c_size_t] * 2 + [WORD, WORD])
        for flip in (0, 1):
            p, q = (Packet * 3)(), (Packet * 2)()
            assert observe(fn, p, 3, q, 2, flip, 1)[0] == 5
            first, second = (q, p) if flip else (p, q)
            assert first[0].tags[1] == 34 and second[1].data[1] == 12
            assert first[1].data[1] == second[0].tags[1] == 0
        before = bytes(p), bytes(q)
        outputs = [WORD(91) for _ in range(3)]
        for args in ((p, 3, q, 2, 0, 3), (p, 3, p, 3, 0, 1)):
            assert not fn(*args, *(c.byref(out) for out in outputs))
            assert outputs[0].value == 91 and (bytes(p), bytes(q)) == before
        self.check_framed("workerSeparation", "dispatchEntry")

    def test_worker_writes_through_a_packed_record_field(self):
        class Packet(c.Structure):
            _fields_ = [("data", c.c_uint8 * 7), ("tags", c.c_uint32 * 2)]

        fn = self.export("""record Packet repr C data:u8[7] tags:u32[2] derive copy forget

fn paint(edit rows:mutview<Packet>, i start ink:word)
  whole := edit rows[..]
  lane:mutbytes<u24be> := edit whole[i].data[..]
  rest := edit lane[start..]
  rest[0] = ink

pub fn caller(edit p:mutview<Packet>, cut i start ink:word):word !{spawn}
  invoke parallel paint(edit p[..cut], i, start, ink) | paint(edit p[cut..], 0, 0, 0x112233)?
  return 7
""", [c.POINTER(Packet), c.c_size_t] + [WORD] * 4)
        p = (Packet * 3)()
        p[1].data[6] = 91
        assert observe(fn, p, 3, 2, 1, 1, 0xAABBCC)[0] == 7
        assert list(p[1].data) == [0, 0, 0, 0xAA, 0xBB, 0xCC, 91]
        assert list(p[2].data) == [0x11, 0x22, 0x33, 0, 0, 0, 0]

        out = [WORD(89) for _ in range(3)]
        for cut, ink, sibling in ((2, 1 << 24, 0x11), (4, 42, 0)):
            p = (Packet * 3)()
            assert not fn(p, 3, cut, 1, 1, ink, *(c.byref(v) for v in out))
            assert out[0].value == 89 and p[1].data[3] == 0
            assert p[2].data[0] == sibling
        self.check_framed("dispatchEntry", "interleaving", "workerSeparation")

    def test_workers_share_a_snapshot_of_a_nested_record(self):
        class Stamp(c.Structure):
            _fields_ = [("tick", WORD), ("code", c.c_uint16)]

        class Event(c.Structure):
            _fields_ = [("outer", WORD), ("stamp", Stamp)]

        fn = self.export("""pub record Stamp repr C tick:word code:u16 derive copy forget
pub record Event repr C outer:word stamp:Stamp derive copy forget

fn step(edit events:mutview<Event>, sample:ref<Event>, pos:word)
  event := events[pos]
  events[pos].stamp.tick = sample.stamp.tick +% event.stamp.tick

pub fn caller(edit events:mutview<Event>, pick cut pos:word):word !{spawn}
  sample := events[pick]
  invoke parallel step(edit events[..cut], &sample, pos) | step(edit events[cut..], &sample, 0)?
  return events.len
""", [c.POINTER(Event), c.c_size_t, WORD, WORD, WORD])
        events = (Event * 2)(Event(41, Stamp(2, 7)), Event(42, Stamp(5, 8)))
        assert observe(fn, events, 2, 0, 1, 0)[0] == 2
        assert [(e.outer, e.stamp.tick, e.stamp.code) for e in events] == [(41, 4, 7), (42, 7, 8)]
        before = bytes(events)
        outputs = [WORD(91) for _ in range(3)]
        assert not fn(events, 2, 2, 1, 0, *(c.byref(v) for v in outputs))
        assert outputs[0].value == 91 and bytes(events) == before
        assert not fn(events, 2, 0, 1, 1, *(c.byref(v) for v in outputs))
        assert outputs[0].value == 91 and [e.stamp.tick for e in events] == [4, 11]
        self.check_framed("workerSeparation", "dispatchEntry", "interleaving")

    def test_workers_exchange_nested_record_members(self):
        class Stamp(c.Structure):
            _fields_ = [("tick", WORD), ("code", c.c_uint16)]

        class Envelope(c.Structure):
            _fields_ = [("left", Stamp), ("tag", c.c_uint16), ("right", Stamp)]

        fn = self.export("""pub record Stamp repr C tick:word code:u16 derive copy forget
pub record Envelope repr C align 8 left:Stamp tag:u16 right:Stamp derive copy forget

fn swap(edit event:Envelope, sample:Stamp, edit dst:mutview<Stamp>):word
  result := sample.tick +% word(event.tag)
  before := event.left
  event.tag +%= 1
  event.left = event.right
  event.right = before
  dst[0] = before
  return result

pub fn caller(edit a b:Envelope, edit dst:mutview<Stamp>):word !{spawn}
  unpack a lo key hi
  first := lo
  last := hi
  pack a hi key lo
  invoke parallel swap(edit a, first, edit dst[..1], x) | swap(edit b, last, edit dst[1..], y)?
  return x +% y
""", [c.POINTER(Envelope)] * 2 + [c.POINTER(Stamp), c.c_size_t])
        a = Envelope(Stamp(3, 4), 65535, Stamp(5, 6))
        b = Envelope(Stamp(11, 12), 19, Stamp(13, 14))
        dst = (Stamp * 2)()
        assert observe(fn, c.byref(a), c.byref(b), dst, 2)[0] == 65562
        assert [(s.tick, s.code) for s in dst] == [(5, 6), (11, 12)]
        assert (a.left.tick, a.left.code, a.tag, a.right.tick, a.right.code) == (3, 4, 0, 5, 6)
        assert (b.left.tick, b.left.code, b.tag, b.right.tick, b.right.code) == (13, 14, 20, 11, 12)
        self.check_framed("dispatchEntry", "interleaving")

    def test_workers_convert_shared_floats_and_edit_typed_rows(self):
        class Sample(c.Structure):
            _fields_ = [("value", c.c_float), ("active", c.c_bool)]

        fn = self.export("""pub record Sample repr C value:f32 active:bool derive copy forget

fn adjust(edit samples:mutview<Sample>, base:ref<Sample>)
  sample := samples[0]
  offset := u16(base.value)
  sample.value = f32(offset) + sample.value
  sample.active = !base.active
  samples[0] = sample

pub fn caller(edit samples:mutview<Sample>):word !{spawn}
  base := samples[0]
  invoke parallel adjust(edit samples[..1], &base) | adjust(edit samples[1..], &base)?
  return samples.len
""", [c.POINTER(Sample), c.c_size_t])
        rows = (Sample * 2)(Sample(1.5, False), Sample(2, False))
        assert observe(fn, rows, 2)[0] == 2
        assert [(s.value, s.active) for s in rows] == [(2.5, True), (3, True)]
        rows[0].value = 65536
        before = bytes(rows)
        result = WORD(91)
        assert not fn(rows, 2, c.byref(result), None, None)
        assert result.value == 91 and bytes(rows) == before
        self.check_framed("dispatchEntry", "interleaving")

    def test_workers_edit_array_members_using_a_shared_copy(self):
        class Stamp(c.Structure):
            _fields_ = [("tick", WORD), ("code", c.c_uint16)]

        class Event(c.Structure):
            _fields_ = [("size", WORD), ("stamps", Stamp * 2)]

        fn = self.export("""pub record Stamp repr C tick:word code:u16 derive copy forget
pub record Event repr C size:word stamps:Stamp[2] derive copy forget

fn update(edit dst:mutview<Event>, sample:ref<Event>, index:word)
  row := dst[0]
  row.size = sample.stamps.len
  row.stamps[index].tick +%= sample.stamps[1].tick
  dst[0] = row

pub fn caller(edit rows:mutview<Event>, index:word):word !{spawn}
  sample := rows[0]
  invoke parallel update(edit rows[..1], &sample, index) | update(edit rows[1..], &sample, 0)?
  return rows.len
""", [c.POINTER(Event), c.c_size_t, WORD])
        rows = (Event * 2)(Event(0, (Stamp(2, 1), Stamp(5, 2))),
                           Event(0, (Stamp(7, 3), Stamp(11, 4))))
        assert observe(fn, rows, 2, 1)[0] == 2
        assert [r.size for r in rows] == [2, 2]
        assert [s.tick for r in rows for s in r.stamps] == [2, 10, 12, 11]
        result = WORD(91)
        assert not fn(rows, 2, 2, c.byref(result), None, None)
        assert result.value == 91
        assert [(s.tick, s.code) for r in rows for s in r.stamps] == [(2, 1), (10, 2), (22, 3), (11, 4)]
        self.check_framed("dispatchEntry", "interleaving")

    def test_workers_on_a_split_field_and_its_sibling(self):
        class Page(c.Structure):
            _fields_ = [("left", c.c_uint16 * 4), ("right", c.c_uint32 * 4)]

        class Book(c.Structure):
            _fields_ = [("pages", Page * 2)]

        fn = self.export("""record Page repr C left:u16[4] right:u32[4] derive copy forget
record Book repr C pages:Page[2] derive copy forget
fn choose(edit books:mutview<Book>, i j cut:word) -> lo:view<u16> hi:mutview<u16> other:mutview<u32>
  pages := edit books[i].pages[..]
  part := edit pages[j].left[..]
  return part[..cut], edit part[cut..], edit pages[j].right[..]
fn copy(lo:view<u16>):word
  return word(lo[0])
fn mark(edit other:mutview<u32>, edit tail:mutview<u16>)
  other[0] = 17
  tail[0] = 28
pub fn caller(edit books:mutview<Book>, i j cut:word):word !{spawn}
  lo hi other := choose(edit books, i, j, cut)
  invoke parallel copy(lo, n) | mark(edit other, edit hi)?
  return n
""", [c.POINTER(Book), c.c_size_t, WORD, WORD, WORD])
        books = (Book * 2)()
        page = books[1].pages[0]
        page.left[0] = 43
        assert observe(fn, books, 2, 1, 0, 2)[0] == 43
        assert list(page.left) == [43, 0, 28, 0]
        assert list(page.right) == [17, 0, 0, 0]
        result = WORD(91)
        assert not fn(books, 2, 0, 1, 4, c.byref(result), None, None)
        assert result.value == 91 and books[0].pages[1].right[0] == 17
        self.check_framed("workerSeparation", "dispatchEntry", "interleaving")

    def test_discarded_windows_share_their_element_type(self):
        source = """fn left<T:integer>(xs:T[],edit bill:word) -> a:T, rest:T[]@xs
  bill += T.bit_width
  return 3,xs
fn right<U:integer>(xs:U[],edit bill:word) -> b:u8, rest:U[]@xs
  bill += U.bit_width
  return 4,xs
pub fn caller(p:word):word
  bill := 0
  let x:u8
  x _ = match p
    0 => left([3],edit bill)
    _ => right([4],edit bill)
  return bill
"""
        views = source.replace("T[]", "view<T>").replace("U[]", "view<U>")
        for code in (source, views):
            self.source.write_text(code)
            self.assert_rejected([VIVE, "check", self.source], "Discarded result 2", "Specify type arguments")
            fn = self.export(code.replace("=> right(", "=> right<u8>("), [WORD], outputs=1)
            assert [observe(fn, k)[0] for k in (0, 1)] == [8, 8]
            self.check_proofs("sourceProgram", "sourceOwnership")

    def test_match_selects_a_resident_array_view(self):
        class Row(c.Structure):
            _fields_ = [("cells", c.c_uint16 * 2)]

        source = """record Row repr C cells:u16[2] derive copy forget
fn mark(edit calls:word, i:word):word
  calls += 1
  return i
pub fn caller(a b:view<Row>, use:bool, i:word):word
  calls := 0
  on fail return 100 + calls
  spare := b[0].cells[..]
  row := match use
    true => a[mark(edit calls,i)].cells[..]
    false => spare
  return calls +% word(row[0] +% row[0])
"""
        fn = self.export(source, [c.POINTER(Row), c.c_size_t] * 2 + [c.c_bool, WORD], outputs=1)
        a, b = Row((65535, 0)), Row((7, 0))
        args = c.byref(a), 1, c.byref(b), 1
        self.assertEqual(observe(fn, *args, True, 0), (65535,))
        self.assertEqual(observe(fn, *args, False, 1), (14,))
        self.assertEqual(observe(fn, *args, True, 1), (101,))
        self.check_framed("sourceProgram")
        bare = source.replace("a[mark(edit calls,i)].cells[..]", "if i == 0 then a[i].cells else spare")
        self.source.write_text(bare)
        self.assert_rejected([VIVE, "check", self.source], "array<u16,2>", "view<u16>")
        mutable = source.replace("a b:view<Row>", "edit a b:mutview<Row>")
        self.source.write_text(mutable.replace("spare := b", "spare := edit b"))
        self.assert_rejected([VIVE, "check", self.source], "mutview<u16>", "view<u16>")

    def test_workers_with_returned_record_fields(self):
        class Row(c.Structure):
            _fields_ = [("counts", c.c_uint16 * 3), ("flags", c.c_uint32 * 2)]

        fn = self.export("""record Row repr C counts:u16[3] flags:u32[2] derive copy forget
fn fields(edit xs:mutview<Row>, i j:word) -> counts:mutview<u16>@xs flags:mutview<u32>@xs
  return xs[i].counts[..], xs[j].flags[..]
fn count(edit xs:mutview<u16>)
  xs[2] = 7
fn mark(edit xs:mutview<u32>)
  xs[0] = 9
pub fn caller(edit xs:mutview<Row>, i j:word):word !{spawn}
  a b := fields(edit xs,i,j)
  invoke parallel count(edit a) | mark(edit b)?
  return a.len +% b.len
""", [c.POINTER(Row), c.c_size_t, WORD, WORD])
        for j in (0, 1):
            rows = (Row * 2)()
            assert observe(fn, rows, 2, 0, j)[0] == 5
            assert rows[0].counts[2] == 7 and rows[j].flags[0] == 9
        self.check_framed("workerSeparation", "dispatchEntry")

    def test_workers_with_reordered_loans_from_two_parents(self):
        fn = self.export("""fn paint(edit a b:mutbytes)
  a[0] = 1
  b[0] = 2
fn mark(edit x:mutview<u16>, edit z:mutbytes)
  x[0] = 3
  z[0] = 4
fn split(edit xs:mutbytes, edit ys:mutview<u16>, a b reverse:word) -> lo:mutbytes@xs side:mutview<u16>@ys mid hi:mutbytes@xs
  if reverse > 0
    lo side mid hi = edit xs[a..b], edit ys[..], edit xs[..a], edit xs[b..]
  else
    lo side mid hi = edit xs[..a], edit ys[..], edit xs[a..b], edit xs[b..]
  return lo, side, mid, hi
pub fn caller(edit xs:mutbytes, edit ys:mutview<u16>, a b reverse:word):word !{spawn}
  l y m h := split(edit xs, edit ys, a, b, reverse)
  invoke parallel paint(edit l, edit h) | mark(edit y, edit m)?
  return l.len +% m.len +% h.len
""", [BYTE, c.c_size_t, c.POINTER(c.c_uint16), c.c_size_t, WORD, WORD, WORD])
        for flip, expected in [(0, [1, 4, 7, 2]), (1, [4, 1, 7, 2])]:
            data = (c.c_uint8 * 4)(5, 6, 7, 8)
            other = (c.c_uint16 * 2)(9, 10)
            assert observe(fn, data, 4, other, 2, 1, 3, flip)[0] == 4
            assert list(data) == expected and list(other) == [3, 10]
        self.check_framed("workerSeparation", "dispatchEntry")

    def test_workers_with_independent_lenders(self):
        fn = self.export("""fn suffix(edit xs:mutview<u16>, n:word) -> tail:mutview<u16>@xs
  return xs[n..]
fn borrow(edit xs:mutview<u16>, n:word) -> tail:mutview<u16>@xs
  return suffix(edit xs,n)
fn first(edit xs:mutbytes)
  xs[0] = 5
fn last(edit xs:mutview<u16>)
  xs[0] = 9
pub fn caller(edit data:mutbytes, edit rows:mutview<u16>, a b:word):word !{spawn}
  lo rest := edit data[..a], data[a..]
  hi := borrow(edit rows,b)
  invoke parallel first(edit lo) | last(edit hi)?
  return rest.len +% hi.len
""", [BYTE, c.c_size_t, c.POINTER(c.c_uint16), c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 2)(1, 2)
        rows = (c.c_uint16 * 3)(3, 4, 5)
        assert observe(fn, data, 2, rows, 3, 1, 2)[0] == 2
        assert list(data) == [5, 2] and list(rows) == [3, 4, 9]
        self.check_framed("workerSeparation", "dispatchEntry")

    def test_reuse_workers_after_a_conditional_split(self):
        fn = self.export("""fn split<T>(edit rows:mutview<T>, hint:view<T>, step:word) -> l r:mutview<T>@rows
  guard step <= hint.len
  return rows[..step],rows[step..]

fn bump(edit xs:mutview<u16>)
  if xs.len > 0
    xs[0] = xs[0] +% 1

pub fn caller(edit data:mutview<u16>, pivot step:word):word !{spawn}
  lo hi := edit data[..pivot], edit data[pivot..]
  rest := 99
  if try invoke split(edit lo, hi, step, a, b)
    invoke parallel bump(edit a) | bump(edit hi)?
    invoke parallel bump(edit hi) | bump(edit a)?
    rest = b.len
  invoke parallel bump(edit lo) | bump(edit hi)?
  return rest
""", [c.POINTER(c.c_uint16), c.c_size_t, WORD, WORD])
        data = (c.c_uint16 * 4)(1, 2, 3, 4)
        assert observe(fn, data, 4, 2, 1)[0] == 1
        assert list(data) == [4, 2, 6, 4]
        assert observe(fn, data, 4, 1, 2)[0] == 99
        assert list(data) == [5, 3, 6, 4]
        self.check_framed("workerSeparation", "dispatchEntry")

    def test_interleaved_window_parents(self):
        source = """record Frame rows:u16[2] derive copy forget
fn score(cut:word):word
  frame := Frame([6, 3])
  extra:word[1] := [9]
  left hint right := frame.rows[..cut], extra[..1], edit frame.rows[cut..]
  right[0] = left[0] +% 2
  return word(frame.rows[1]) +% hint[0]
pub fn caller(i:word):word => score(i) or return 99
"""
        fn = self.export(source, [WORD])
        assert [observe(fn, i)[0] for i in range(4)] == [99, 17, 99, 99]
        self.check_framed("sourceOwnership")
        self.source.write_text(source.replace("[cut..]", "[..cut]"))
        self.assert_rejected([VIVE, "check", self.source], "disjoint")

    def test_whole_windows(self):
        fn = self.export("""places: word
record Row pair:word[2] derive copy forget
fn next(edit i) -> n
  n = i
  i +%= 1
fn width(xs:word[]) -> n => xs.len
fn marked(xs:word[], offset) -> n => xs.len + offset
fn write(edit dst:mutbytes, n)
  dst[0] = n
pub fn caller(edit dst:mutbytes) -> a b c
  rows:Row[1] := ..0
  i := 0
  n := width(rows[next(edit i)].pair[..])
  part := width(rows[0].pair[..next(edit i)])
  j := 0
  guard marked(rows[next(edit j)].pair[j..], next(edit j)) == 2, j == 2
  pair := rows[0].pair[..]
  invoke width pair[0,part] used ?
  invoke write(edit dst[..],n)?
  seen := dst[..]
  return i, n, seen.len + used
""", [BYTE, c.c_size_t])
        data = (c.c_uint8 * 3)(7, 8, 9)
        assert observe(fn, data, len(data)) == (2, 2, 4)
        assert list(data) == [2, 8, 9]
        assert not fn(None, 0, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed()

    def test_packed_window_edit(self):
        source = """places: word
packed Samples runs:u24be last:u8[8]
fn middle(edit data:mutbytes<Samples>, count) -> cells:mutbytes<u24be>@data
  return edit data[3,count].runs
fn advance(edit cells:mutbytes<u24be>, before)
  cells[0] += cells.bytes.len - before
fn step(edit n) -> before
  before = n
  n = n +% 1
pub fn caller(edit data:mutbytes<Samples>, count) -> accepted visits value
  i := 0
  on fail return 0, i, 0
  data[step(edit i),count].runs[step(edit i)] += step(edit i)
  data[0,count].runs[1] += 1
  data[0,count].last = i
  advance(edit data[3,4].runs, step(edit i))
  cells := middle(edit data, 4)
  return 1, i, cells[0]
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 9)()
        assert observe(fn, data, 9, 10) == (0, 1, 0)
        assert observe(fn, data, 9, 5) == (0, 2, 0)
        assert observe(fn, data, 9, 9) == (1, 4, 4)
        assert bytes(data) == bytes([0, 0, 0, 0, 0, 4, 0, 0, 3])
        self.check_framed()

    def test_nested_window(self):
        source = """places: word
packed Block samples:u24be
fn tick(edit visits) -> next
  visits += 1
  return visits
fn write_one(edit dst:mutbytes<u24be>, value)
  dst[0] = value
pub fn caller(edit data:mutbytes<Block>, size index) -> total steps last
  visits := 0
  on fail return 0, visits, 0
  write_one(edit data[1,size].samples[index,1], tick(edit visits))
  total = 0
  for sample in data[visits,size].samples
    total += sample
    visits += 1
  return total, visits, data[1,size].samples[index,1].bytes[2]
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 8)(*range(8))
        # The byte clip and checked product precede tick. The call checks
        # the final interval after evaluating its remaining operands.
        assert observe(fn, data, 8, 8, 0) == (0, 0, 0)
        assert observe(fn, data, 8, 7, 2**64 // 3 + 1) == (0, 0, 0)
        assert observe(fn, data, 8, 7, 2) == (0, 1, 0)
        assert list(data) == list(range(8))
        assert observe(fn, data, 8, 7, 1) == (0x010204, 3, 1)
        assert list(data) == [0, 1, 2, 3, 0, 0, 1, 7]
        self.check_framed()

    def test_inclusive_window_checks_order_before_later_edits(self):
        fn = self.export("""fn tick(edit visits:word):word
  visits += 1
  return visits
fn measured(data:bytes, stamp:word):word => data.len + stamp
pub fn caller [wrapping] (src:bytes, start stop:word) -> size visits last:word
  visits = start
  on fail return 0, visits, 0
  n := measured(src[tick(edit visits)..=stop], tick(edit visits))
  head := src[..=stop]
  return n, visits, head[stop]
""", [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 4)(11, 22, 33, 44)
        assert observe(fn, data, 4, 0, 1) == (3, 2, 22)
        assert observe(fn, data, 4, 0, 3) == (5, 2, 44)
        assert observe(fn, data, 4, 0, 4) == (0, 2, 0)
        assert observe(fn, data, 4, 0, 0) == (0, 1, 0)
        assert observe(fn, data, 4, 0, 2**64 - 1) == (0, 1, 0)
        self.check_framed()

    def test_endpoint_window(self):
        source = """places: word
packed Block samples:u24be
fn tick(edit visits) -> next
  visits += 1
  return visits
fn measured(xs:bytes<u24be>, stamp) -> n => xs.len + stamp
pub fn caller [wrapping] (row:Block, start stop) -> n steps sum
  visits := start
  on fail return 0, visits, 0
  used := measured(row.samples[tick(edit visits)..stop], tick(edit visits))
  invoke measured(row.samples[stop..], 0, tail) ?
  for x in row.samples[stop..]
    tail += x
  return used, visits, tail
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 8)(*range(8))
        # The start and order check precede the second tick. Final fit follows it.
        assert observe(fn, data, 8, 2**64 - 1, 2) == (0, 2**64 - 1, 0)
        assert observe(fn, data, 8, 0, 0) == (0, 1, 0)
        assert observe(fn, data, 8, 0, 3) == (0, 2, 0)
        assert observe(fn, data, 8, 0, 1) == (2, 2, 0x030406)
        assert observe(fn, data, 8, 0, 2) == (3, 2, 0)
        self.check_framed()

    def test_typed_window_selection(self):
        fn = self.export("""pub record Row keys:word[2] stamp:word derive copy forget
fn step(edit clock:word, v:word):word
  clock += 1
  return v
fn head(row:&Row, keys:view<word>):word => row.stamp +% keys[0]

pub fn caller(lo hi idx:word) -> result calls width:word
  using rows:buffer<Row> := ..0
  buffer.reserve rows 4 ?
  for i in ..4
    row := Row([i i], 10)
    buffer.put rows row ?
  clock := 0
  on fail goto refused
  r := &rows[step(edit clock, lo)..step(edit clock, hi)][step(edit clock, idx)]
  invoke head(r, rows[lo..hi][idx].keys[..1], value)?
  return value, clock, rows[lo..hi].len
  refused:
  return 0, clock, 99
""", [WORD, WORD, WORD])
        assert observe(fn, 1, 4, 2) == (13, 3, 3)
        assert observe(fn, 1, 3, 0) == (11, 3, 2)
        assert observe(fn, 1, 3, 2) == (0, 3, 99)
        assert observe(fn, 2, 2, 0) == (0, 3, 99)
        assert observe(fn, 1, 5, 0) == (0, 2, 99)
        assert observe(fn, 3, 2, 0) == (0, 2, 99)
        self.check_framed("typing", "sourceOwnership")

    def test_chosen_window_receivers(self):
        for ty in ("bytes", "view<word>", "span"):
            self.source.write_text(f"""pub fn caller(xs:u8[], a b:{ty}, n:word):word
  return xs[..n].len +% (if n == 0 then a else b)[..1][0]
""")
            self.check_framed()

    def test_span_or_owner_window(self):
        fn = self.export("""fn issue(a b:word) -> item:owner
  owner.from item a b ?
pub fn caller(xs:span, mode start i:word) -> value width:word
  using box := issue(31, 41)
  using other := &box
  using left := xs
  using chosen := if mode == 0 then left else other[start..]
  return chosen[i], chosen.len
""", [OUT, c.c_size_t, WORD, WORD, WORD])
        data = (WORD * 3)(5, 8, 2)
        assert observe(fn, data, 3, 0, 9, 1)[:2] == (8, 3)
        assert observe(fn, data, 3, 1, 1, 0)[:2] == (41, 1)
        assert not fn(data, 3, 1, 3, 0, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed("typing", "sourceOwnership", "workerSafety")

    def test_shared_child_windows(self):
        fn = self.export("""fn span_count(a b:word[]):word
  return 10 *% a.len +% b.len

type Part<T> = mutslice<T>
fn flip(edit two:Part<word>)
  slice.swap two 0 1 ?

fn visit(edit left:mutslice<word>, edit right:Part<word>, lo hi:word):word
  let seen:word
  if lo < hi
    seen = span_count(left[..], right[lo..hi])
    part := right[lo..hi]
    seen += part[0]
  else
    invoke span_count(left[..], right[lo..hi], seen)?
  if right.len > 1
    flip(edit right[..2])
  return seen

pub fn caller(cut lo hi:word) -> first last seen:word
  using rows:buffer<word> := ..0
  buffer.reserve rows 5 ?
  for i in ..5
    x := i *% 3
    buffer.put rows x ?
  let observed:word
  if try split.call(visit, rows, cut, lo, hi, observed)
    return rows[0], rows[4], observed
  fail
""", [WORD, WORD, WORD])
        assert observe(fn, 0, 1, 3) == (3, 12, 5)
        assert observe(fn, 2, 1, 3) == (0, 12, 31)
        assert observe(fn, 3, 1, 2) == (0, 9, 43)
        assert observe(fn, 2, 3, 3) == (0, 12, 20)
        assert observe(fn, 5, 0, 0) == (0, 12, 50)
        for lo, hi in [(0, 4), (2, 1)]:
            assert not fn(2, lo, hi, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed("sourceOwnership", "sourceSlicePair")

    def test_child_window_transfer(self):
        # Invalid bounds keep the ticket. An entered refusal consumes it and keeps the edits.
        text = """type Child = mutslice<word>
fn turn<T>(edit part:mutslice<T>)
  slice.reverse part ?

fn flip(edit part:Child, sibling:word[], take ticket:owner)
  using ticket
  reverse := fn(edit row:Child)
    guard sibling[0] == 1
    turn(edit row)
  reverse(edit part[..])
  fail

fn visit(left:Child, edit right:Child, size:word)
  let ticket:owner
  owner.new ticket 1 ?
  on fail goto invalid
  if try flip(edit right[1,size], left[..], move ticket)
    fail
  return
  invalid:
  drop(ticket)
  fail

pub fn caller(size:word) -> entered middle last:word
  using rows:buffer<word> := ..0
  buffer.reserve rows 5 ?
  for i in ..5
    x := i
    buffer.put rows x ?
  turn(edit rows[..2])
  if try split.call(visit, rows, 1, size)
    return 1, rows[2], rows[4]
  return 0, rows[2], rows[4]
"""
        pair = text.replace("edit part:Child,", "edit part spare:Child,").replace(
            "right[1,size],", "right[1,size], edit right[..1],")
        for program in (text, pair):
            fn = self.export(program, [WORD])
            self.check_framed("sourceOwnership", "sourceSlicePair")
            assert observe(fn, 3) == (1, 4, 2)
            assert observe(fn, 2) == (1, 3, 4)
            assert observe(fn, 0) == (1, 2, 4)
            for size in (4, 2**64 - 1):
                assert observe(fn, size) == (0, 2, 4)
        saved = self.export(self.saved(text), [WORD])
        assert observe(saved, 3) == (1, 4, 2)
        assert observe(saved, 4) == (0, 2, 4)
        self.source.write_text(text.replace("left[..]", "right[..]"))
        self.assert_rejected([VIVE, "check", self.source], "'right' has a live read")

    def test_disjoint_child_windows(self):
        text = """type Part = mutslice<word>
fn turn<T>(edit left right:mutslice<T>, edit step:word)
  step = 1
  slice.reverse left ?
  guard right.len != 1
  slice.reverse right ?

fn reset(edit first:word, count:word):word
  first = 0
  return count

fn inside(edit part:Part, a b c d:word, edit step:word)
  visit := fn(edit l r:Part)
    turn(edit l, edit r, edit step)
  first := a
  if try visit(edit part[first..b], edit part[c,reset(edit first, d)])
    step = 2

pub fn caller(a b c d:word) -> entered middle last:word
  using rows:buffer<word> := ..0
  buffer.reserve rows 5 ?
  for i in ..5
    x := i
    buffer.put rows x ?
  step := 0
  if try inside(edit rows[1..], a, b, c, d, edit step)
    return step, rows[2], rows[4]
  return 0, rows[2], rows[4]
"""
        fn = self.export(text, [WORD] * 4)
        self.check_framed("sourceOwnership", "sourceSlicePair")
        assert observe(fn, 2, 4, 0, 2) == (2, 1, 3)
        assert observe(fn, 0, 2, 2, 1) == (1, 1, 4)
        assert observe(fn, 0, 0, 0, 4) == (2, 3, 1)
        for bounds in ((1, 4, 0, 2), (2, 2, 0, 4), (2, 4, 3, 2**64-1)):
            assert observe(fn, *bounds) == (0, 2, 4)

    def test_captured_child_length(self):
        fn = self.export("""fn append(edit rows:buffer<word>):word
  value := 1
  buffer.put rows value ?
  return rows.len

fn measure(edit left right:mutslice<word>, total:word, edit cut:word)
  cut = total
  cut += left.len + right.len

pub fn caller() -> first second last:word
  using rows:buffer<word> := ..0
  buffer.reserve rows 2 ?
  cut := append(edit rows)
  cut -= 1
  measure(edit rows[..cut], edit rows[cut..], 0, edit cut)
  before := cut
  measure(edit rows[..cut], edit rows[cut..], append(edit rows), edit cut)
  return before, cut, rows.len
""", [])
        self.check_framed("sourceOwnership", "sourceSlicePair")
        assert observe(fn) == (1, 3, 2)

    def test_repetition_uses_the_written_count_and_seed(self):
        body = """  let rows:buffer<word>
  if !try buffer.repeat(rows, 3, 0x2) fail
  using rows
  return rows.len, rows[0], rows[2]
"""
        signature = "pub fn caller() -> count first last:word\n"
        assert observe(self.export(signature + body, [])) == (3, 2, 2)
        self.source.write_text("extern c fn inspect n:word = inspect\n" + signature +
                               "  inspect(3)\n  inspect(2)\n" + body)
        self.check_framed()

    def test_split_literals_after_a_provider_call(self):
        call = "visit(edit rows[..1], edit rows[1..], 1)"
        split = "split.call visit rows 0x2 1?"
        self.source.write_text(f"""extern c fn inspect n:word = inspect
fn visit(edit left right:mutslice<word>, count:word)
  inspect(count)
pub fn caller(edit rows:buffer<word>)
  inspect(1)
  {call}
  {split}
""")
        self.check_framed("sourceSlicePair")
        for transfer in ("invoke " + call + "?", split):
            self.source.write_text(f"""proc visit(edit left right:mutslice<word>, edit count:word) ok(=) err(=)
  count = 2
pub fn caller(edit rows:buffer<word>)
  {transfer}
""")
            self.assert_rejected([VIVE, "check", self.source], "a word literal requires a verified read-only")

    def test_receive_preserves_other_literal_inputs_and_child_bounds(self):
        source = """import std.channel
proc pull(edit part:mutslice<word>, seed:word, @rx) ok(part,seed,@rx) err(part,seed,@rx)
  dst := 0
  channel.recv(dst)?
  part[0] = seed +% dst

pub proc caller(edit rows:buffer<word>, @rx) ok(rows,@rx) err(rows,@rx)
  invoke pull(edit rows[..], 42, @rx)?
"""
        self.source.write_text(source)
        self.check_framed("sourceProgram", "sourceSlicePair")
        self.source.write_text(source.replace("channel.recv(dst)", "channel.recv(seed)"))
        self.assert_rejected([VIVE, "check", self.source], "read-only scalar parameter", "channel.recv")

    def test_borrowed_frame_in_child_windows(self):
        (self.work / "lib.vive").write_text("""pub frame Cursor pos:word value:word
  expose pos
pub proc next(edit item:word, %Cursor) ok(=) err(=)
  item = value
  pos = 1
pub proc mark(edit xs:mutslice<word>, edit ys:mutslice<word>, %Cursor) ok(=) err(=)
  ys[0] = xs[0] +% value
  pos = 0
""")
        self.source.write_text("""import "lib.vive" (Cursor as G, next, mark)
pub proc caller(edit rows:buffer<word>, %G) ok(=) err(=)
  write := fn()
    edit rows[pos] as item ?
      invoke next(edit item, %G)?
    invoke mark(edit rows[..pos], edit rows[pos..], %G)?
  write()
""")
        self.check_framed("sourceProgram")

    def test_child_window_grants(self):
        header = """type Child = mutslice<word>
fn count(edit data:mutview<word>):word
  return data.len

fn visit(edit left right:Child):word
"""
        for body in ("return count(edit right[..])", "return count(right[..])",
                     "let n:word\n  invoke count(right[..], n)?\n  return n"):
            self.source.write_text(header + "  " + body + "\n")
            self.assert_rejected([VIVE, "check", self.source], "S_CALL", "edit data", "split.call")
        self.source.write_text(header + "  part := edit right[..]\n  return part.len\n")
        self.assert_rejected([VIVE, "check", self.source], "shared slice", "split.call")
        self.source.write_text(header.replace("mutview<word>", "word[]") + "  return count(edit right[..])\n")
        self.assert_rejected([VIVE, "check", self.source], "edit data", "Bind the slice")

    def test_forwarded_pair_outputs(self):
        fn = self.export("""record Row amount:word derive copy forget

fn pick<T>(left right:mutslice<T>, index:word) -> item:T
  using data := right[..]
  item = data[index]

fn backwards<T>(left right:mutslice<T>, index:word) -> item:T
  return pick(right, left, index)

pub fn caller(index:word) -> first second size:word
  using rows:buffer<Row> := ..0
  buffer.reserve rows 2 ?
  a := Row(3)
  b := Row(19)
  buffer.put rows a ?
  buffer.put rows b ?
  split.call pick rows 1 .. x ?
  ranges.call(backwards, rows, 0, 1, 1, 2, ..) ?
  return x.amount, item.amount, rows.len
""", [WORD])
        assert observe(fn, 0) == (19, 3, 2)
        assert not fn(1, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed("sourceOwnership", "sourceSlicePair")

    def test_forwarded_pair_refusal(self):
        text = """type Part = mutslice<word>
fn length(edit left right:Part) -> value:word ! code:word
  if left.len == 0 fail 91
  return right.len

fn inspect(edit a b:Part, edit result:word)
  result = match try length(edit b, edit a)
    err(x) => x
    ok(v) => v

pub fn caller(cut:word) -> answer first last:word
  using rows:buffer<word> := ..0
  buffer.reserve rows 5 ?
  for i in ..5
    x := i
    buffer.put rows x ?
  result := 0
  split.call(inspect, rows, cut, result)?
  return result, rows[0], rows[4]
"""
        # Refusing the raw range grant must also release the transferred ticket.
        ranges = text.replace("edit result:word)", "edit result:word, take ticket:owner)\n  using ticket").replace(
            "split.call(inspect, rows, cut, result)?", """let ticket:owner
  owner.new ticket 1 ?
  ranges.call(inspect, rows, 0, cut, cut, 5, result, ticket)?""")
        for program in (text, ranges):
            fn = self.export(program, [WORD])
            assert observe(fn, 2) == (2, 0, 4)
            assert observe(fn, 5) == (91, 0, 4)
            assert not fn(6, *(c.byref(WORD()) for _ in range(3)))
            self.check_framed("sourceOwnership", "sourceSlicePair")
        self.source.write_text(text.replace("inspect, rows, cut, result", "length, rows, cut, result, code"))
        self.assert_rejected([VIVE, "check", self.source], "before creating 'code'", "Forward existing children")

    def test_indexed_edit_of_a_peer_field(self):
        (self.work / "storage.vive").write_text("pub opaque mobile record Row open in caller.vive n:word derive copy forget\n")
        for carrier in ("mutslice<Row>", "buffer<Row>"):
            self.source.write_text(f"""import storage (Row)
pub fn caller(edit rows:{carrier} i n:word)
  rows[i].n += n
""")
            self.check_framed("sourceProgram")

    def test_mutable_child_place(self):
        fn = self.export("""places: word
mobile record Row count:word values:buffer<word>
type Window = mutslice<Row>

fn append(edit values:buffer<word>, prior:&word):word
  let n:word
  ref.word n prior
  buffer.reserve values 1 ?
  buffer.put values n ?
  return values[0]

fn observe(edit count:word, edit row:&Row)
  count += row.count

fn visit(edit left right:Window, n index:word):word
  place row = right[index]
  row.count += n
  shared := right[..]
  read:word := 0
  if try invoke observe read &shared[index]
    drop shared
  else
    drop shared
    fail
  guard read == row.count
  if n & 1 != 0 then return append(edit row.values, &row.count)
  let result:word
  if try invoke append row.values &row.count result then return result
  fail

pub fn caller(n index:word) -> first last appended:word
  using rows:buffer<Row> := ..0
  buffer.reserve rows 2 ?
  for i in ..2
    using on fail row := Row(i ..0)
    buffer.put rows row ?
  let count:word
  if try split.call(visit, rows, 1, n, index, count)
    return rows[0].count, rows[1].count, count
  fail
""", [WORD, WORD])
        for n in (11, 22):
            assert observe(fn, n, 0) == (0, n + 1, n + 1)
        assert not fn(11, 1, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed()

    def test_loop_advance_after_renewing_field_loans(self):
        for interval in ("..2", "..=1"):
            fn = self.export(f"""record Pair left right:word[2] derive copy forget
fn inspect(view row:Pair, first:bool)
  guard first
fn sum(view row:Pair, first:bool):word
  total := 0
  for j in {interval}
    part := if first then row.left[..] else row.right[..]
    total +%= part[j]
    if try invoke inspect(row,first)
      total +%= 1
  return total
pub fn caller(which:word):word
  row := Pair([11,13],[21,23])
  return sum(row,which == 0)
""", [WORD], outputs=1)
            assert observe(fn, 0) == (26,)
            assert observe(fn, 1) == (44,)
            self.check_framed("sourceTraversal")


if __name__ == "__main__":
    unittest.main()
