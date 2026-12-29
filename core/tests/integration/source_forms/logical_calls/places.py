"""Indexed places, selected receivers and lexical coordinates."""
import ctypes as c
import subprocess
import unittest

from caller import BYTE, Caller, SURFACE, VIVE, WORD, observe


class Places(Caller):
    def test_opening_reserves_each_parent_until_reassembly(self):
        source = """record Pair a b:word derive copy forget
record Box item:Pair cost:word derive copy forget
fn sell(k:word,edit paid:word):Pair
  paid +%= 8
  if k == 0 fail
  return Pair(k,11)
pub fn caller(k:word) -> price due billed:word
  box := Box(Pair(3,4),0)
  place old = box.item
  on fail return old.a,old.b,box.cost
  with edit old as x y
    old.a = 5
    fresh := sell(k,edit box.cost)
    x y = fresh.a,fresh.b
  return old.a,old.b,box.cost
"""
        fields = "x y = fresh.a,fresh.b"
        fn = self.export(source, [WORD])
        self.check_framed("sourceOwnership")
        assert observe(fn, 0) == (5, 4, 8)
        assert observe(fn, 7) == (7, 11, 8)
        for replacement in ("old,box.cost = fresh,9", "box = Box(fresh,8)",
                            "invoke sell(k,edit box.cost,old)?"):
            self.source.write_text(source.replace(fields, replacement))
            self.assert_rejected([VIVE, "check", self.source], "place is open", "after the scope")

    def test_zero_field_opening_reserves_explicit_exit_result(self):
        source = """variant Ticket = Closed | Open amount:word derive copy forget
fn issue(k:word) -> ticket:Ticket ! ticket
  ticket = Closed()
  with edit ticket as Closed()?
    if k == 0 fail
    return
pub fn caller(k:word):word
  on fail return 41
  t := issue(k)
  return match t
    Closed => 1
    Open(n) => n
"""
        fn = self.export(source, [WORD], outputs=1)
        self.check_framed("sourceOwnership")
        assert observe(fn, 7) == (1,)
        relay = "rows:word[1] := [9]\n    edit rows[0] as n?\n      if k == 2 return Open(n)"
        for before, after in (("return", "return Open(17)"), ("fail", "fail Open(73)"), ("return", relay)):
            self.source.write_text(source.replace(before, after, 1))
            self.assert_rejected([VIVE, "check", self.source], "place is open")

    def test_move_keeps_a_new_result_separate_from_the_open_fields(self):
        source = """record Pair a b:word derive copy forget
fn supply(k:word,edit fee:word) -> next:Pair ! next
  fee +%= 8
  if k == 0 fail Pair(9,10)
  return Pair(7,8)
fn issue(k:word,edit fee:word) -> result:Pair ! result
  result = Pair(3,4)
  let fresh:Pair
  with move result as x y
    x = 5
    if !try invoke supply(k,edit fee,fresh)
      x y = fresh.a,fresh.b
      fail
  return fresh
pub fn caller(k:word) -> amount paid:word
  fee := 0
  result := Pair(91,92)
  on fail return 1000 +% result.a *% 100 +% result.b,fee
  result = issue(k,edit fee)
  return result.a *% 100 +% result.b,fee
"""
        fn = self.export(source, [WORD], outputs=2)
        self.check_framed("sourceOwnership")
        assert observe(fn, 0) == (1910, 8)
        assert observe(fn, 1) == (708, 8)
        for before, after in (("fee,fresh)", "fee,result)"), ("      fail\n", "      fail fresh\n"),
                              ("  return fresh", "    return fresh")):
            self.source.write_text(source.replace(before, after))
            self.assert_rejected([VIVE, "check", self.source], "place is open", "result")

    def test_indexed_group_owner_and_captured_record_field(self):
        fn = self.export("""record Box value:owner
signature Data take value:owner
pub fn caller(i:word):word
  using box := Box(owner.from(3))
  worker := fn(..g:Data):word
    using g.value
    g.value[0] = box.value[0] +% g.value[0]
    return g.value[i]
  own := owner.from(7)
  return worker(move own)
""", [WORD], outputs=1)
        self.check_framed()
        assert observe(fn, 0) == (10,)
        assert not fn(1, c.byref(WORD()))

    def test_inner_column_selects_the_byte_to_write_after_a_relay(self):
        source = """bytefields Left 2 tag:u8@0
bytefields Right 2 tag:u8@1
fragment Write(place data, syntax layouts)
  static for key in layouts
    bytes.write data {key}.tag 77 ?
fragment Relay(place data, syntax key=Right)
  expand Write(data,[key])
pub fn caller(edit src:mutbytes):word
  expand Relay(src,Right)
  return 77
"""
        for call, short, expected in (
            ("Relay(src,Right)", 1, [5, 77]),
            ("Relay(src)", 1, [5, 77]),
            ("Relay(src,Left)", 0, [77, 11]),
        ):
            text = source.replace("Relay(src,Right)", call)
            fn = self.export(text, [BYTE, c.c_size_t], outputs=1)
            self.check_framed("sourceOwnership")
            data = (c.c_uint8 * 2)(5, 11)
            assert not fn(data, short, c.byref(WORD())) and list(data) == [5, 11]
            assert observe(fn, data, 2) == (77,) and list(data) == expected

    def test_quoted_pieces_join_after_selecting_the_code_and_field(self):
        source = """codes Left_Code = N=2
bytefields Left_Tag 4 tag:u8@0
bytefields Right_Tag 4 tag:u8@1
fragment Label(place data, syntax key)
  data.u16le[@word({key}_Code::N)] = 513
fragment Write(place data, syntax `key`, syntax tail)
  bytes.write data {`key`}_{tail}.tag 77 ?
pub fn caller(edit src:mutbytes):word
  expand Label(src,`Left`)
  static for (Right,suffix) in [(`Left`,`Tag`)]
    expand Write(src,Right,suffix)
  return 77
"""
        fn = self.export(source, [BYTE, c.c_size_t], outputs=1)
        self.check_framed("sourceProgram", "sourceOwnership")
        data = (c.c_uint8 * 4)(5, 11, 17, 19)
        assert observe(fn, data, 4) == (77,) and list(data) == [77, 11, 1, 2]
        self.source.write_text(source.replace("Left_Tag 4 tag", "Left_Tag 4 other"))
        self.assert_rejected([VIVE, "check", self.source], "unknown byte field 'Left_Tag.tag'")

    def test_quoted_destinations_preserve_subtraction(self):
        source = """record Row `saved-price`:word derive copy forget
fn give(n:word) -> value:word
  value = n
pub fn caller(key pair:word):word
  invoke give(9, `key-pair`)?
  set(`delta-value`, key - pair)
  a:word[2] := [`key-pair`, `delta-value`]
  edit a[0] as item -> `saved-value`:word?
    yield item
  row := Row(0)
  set(row.`saved-price`, `saved-value`)
  return row.`saved-price` +% `delta-value`
"""
        fn = self.export(source, [WORD, WORD], outputs=1)
        self.assertEqual(observe(fn, 10, 2), (17,))
        for destination in ("key - pair", "row.saved - price"):
            self.source.write_text(source.replace("set(row.`saved-price`", f"set({destination}"))
            self.assert_rejected([VIVE, "check", self.source], "hyphenated name")

    def test_quoted_static_cell_selects_exactly_one_layout(self):
        fn = self.export("""codes Check_Beta = N=3
bytefields Lane_ 2 tag:u8@0
bytefields Beta 4 tag:u8@0
bytefields Lane_Beta 3 tag:u8@0
fragment Write(place data, place width, syntax key)
  static for item in [Lane_{key}]
    data.u8[item.extent] = 71
  sizes:word[1] := [static for item in [Lane_{key}] => item.extent]
  static n := Check_{key}::N
  static if n == 3 && n in [Check_{key}::N]
    width = sizes[0]
pub fn caller(edit src:mutbytes):word
  size := 0
  expand Write(src,size,`Beta`)
  return size
""", [BYTE, c.c_size_t], outputs=1)
        self.check_framed("sourceProgram", "sourceOwnership")
        data = (c.c_uint8 * 4)(5, 11, 17, 19)
        assert not fn(data, 3, c.byref(WORD())) and list(data) == [5, 11, 17, 19]
        assert observe(fn, data, 4) == (3,) and list(data) == [5, 11, 17, 71]

    def test_indexed_alias_of_default_worker_group(self):
        fn = self.export("""signature Data take value:owner
fragment Bind(place i, syntax f, syntax key=grp)
  f := fn(..{key}:Data):word
    using {key}.value
    place item = {key}.value
    return item[i]
pub fn caller(i:word):word
  expand Bind(i, worker)
  arg := owner.from(23)
  return worker(move arg)
""", [WORD], outputs=1)
        self.check_framed()
        assert observe(fn, 0) == (23,)
        assert not fn(1, c.byref(WORD()))

    def test_borrowed_scalar_shares_the_edited_row_selection(self):
        source = """methods paint
pub record Row repr C a b:word derive copy forget
fn bump(edit i:word):word
  i +%= 1
  return i
fn paint(input:&word, n:word, edit output:word)
  output = input +% n
pub fn caller(edit rows:mutview<Row>, edit i:word):word
  on fail return 99
  CALL
  return 1
"""
        for call, shared in (
            ("paint(rows[i].a, bump(edit i), edit rows[i].b)", False),
            ("invoke paint(rows[i].a, bump(edit i), rows[i].b)?", False),
            ("paint(&rows[i].a, bump(edit i), edit rows[i].b)", True),
            ("invoke paint(&rows[i].a, bump(edit i), rows[i].b)?", True),
            ("rows[i].a.paint(bump(edit i), edit rows[i].b)", True),
        ):
            with self.subTest(call=call):
                fn = self.export(source.replace("CALL", call),
                                 [c.POINTER(WORD), c.c_size_t, c.POINTER(WORD)], outputs=1)
                rows, i = (WORD * 4)(7, 0, 9, 0), WORD(2)
                assert observe(fn, rows, 2, c.byref(i)) == (99,)
                assert i.value == (3 if shared else 2)
                assert list(rows) == [7, 0, 9, 0]
                i.value = 0
                assert observe(fn, rows, 2, c.byref(i)) == (1,)
                assert i.value == 1
                assert list(rows) == ([7, 8, 9, 0] if shared else [7, 0, 9, 8])
                self.check_framed("sourceOwnership")

    def test_selected_child_of_a_cell_resident(self):
        fn = self.export("""methods increment
places: word
record Child score len:word derive copy forget
record Row child(*):Child derive copy forget
type Holder = cell<Row>
fn increment(edit value:word)
  value += 4
fn read(box.score:&Holder) => score
pub fn caller(n) -> direct selected extent
  row := Row(Child(n, 9))
  let box:Holder
  cell.new(box, row)?
  using box
  box.score.increment()
  return box[0].score, read(&box), box[0].len
""", [WORD])
        assert observe(fn, 6) == (10, 10, 9)
        self.check_framed("renderedDestruction")

    def test_key_queries_release_field_loans_and_keep_named_references(self):
        source = """record Row id:word derive forget

pub fn caller(n:word):word
  key := 3
  row := Row(n)
  held := &key
  ref.cmp(order, &row.id, held)
  ref.eq(same, held, &row.id)
  row.id = key
  ref.hash(actual, &row.id)
  ref.hash(expected, held)
  if actual != expected fail
  return order +% 3 *% same
"""
        fn = self.export(source, [WORD])
        assert [observe(fn, n)[0] for n in (2, 3, 4)] == [0, 4, 2]
        self.check_framed()

    def test_selected_column_preserves_the_other_inputs_lender(self):
        source = """signature Pair left:&owner right:&owner
fragment Read(place dst, syntax columns, syntax peer)
  static for key in columns
    pick := fn(..g:Pair):&owner@g.{peer}
      return &g.{peer}
    using a := owner.from(11)
    using b := owner.from(19)
    using loan := pick(&a, &b)
    dst = loan[0]
pub fn caller() -> result:word
  expand Read(result, [left], right)
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (19,))
        self.source.write_text(source.replace("return &g.{peer}", "return &g.{key}"))
        self.assert_rejected([VIVE, "check", self.source], "must derive")

    def test_temporary_query_leaves_an_independent_loan_live(self):
        source = """record Row value:owner
fn find(data:&Row, query:&owner, limit:word) -> item:&owner@data
  guard query[0] < limit
  return &data.value
pub fn caller(n:word):word
  using row := Row(owner.from(n +% 10))
  on fail return 9
  hit := find(row, owner.from(n), 5 - n)
  return hit[0]
"""
        fn = self.export(source, [WORD])
        assert [observe(fn, n)[0] for n in (0, 2, 3, 6)] == [10, 12, 9, 9]
        self.check_framed()

        fn = self.export(source.replace("find(row,", "find(Row(owner.from(n)),"), [WORD])
        assert [observe(fn, n)[0] for n in (0, 2, 3, 6)] == [0, 2, 9, 9]
        self.check_framed()

    def test_tested_edit_checks_the_store_and_index_selected_by_aliases(self):
        fn = self.export("""fn bump(edit x:word):word
  x +%= 1
  return x
pub fn caller(i j:word):word
  rows := [7,8]
  place cells = rows, pos = i
  on fail return 79
  if j > 0
    rows := [9,10,11]
    i := j
    match try bump(edit cells[pos])
      ok(n) => return n +% i
      err => return 80
  return 0
""", [WORD, WORD])
        assert observe(fn, 0, 3)[0] == 11
        assert observe(fn, 2, 1)[0] == 79
        self.check_framed()

    def test_omitted_end_uses_the_selected_residents_length(self):
        source = """record Row data:buffer<word>
fn mark(edit v:mutview<word>)
  v[v.len - 1] = 7
pub fn caller(i j:word):word
  on fail return 79
  using rows := slots.init<Row>(2)
  for k in 0..2
    v := buffer.init<word>(3)
    using on fail v
      for n in 0..3-k
        buffer.put(v, 0)?
    slots.put(rows, k, Row(move v))?
  place p = i
  if j < 2
    i := j
    mark(edit rows[p].data[1..])
    return rows[0].data[1] +% 10 *% rows[0].data[2] +% 100 *% rows[1].data[1]
  return 0
"""
        frame = source.replace("place p = i", "place data = rows[i].data").replace(
            "mark(edit rows[p].data[1..])", "invoke mark(edit data[1..])?")
        for body in (source, frame):
            fn = self.export(body, [WORD, WORD])
            assert observe(fn, 0, 1)[0] == 70
            assert observe(fn, 1, 0)[0] == 700
            self.check_framed()

    def test_edit_after_protocol_cut_needs_a_writable_place(self):
        inputs = "edit count:word, view step:word"
        for row in ("@txn:fresh, " + inputs, inputs + ", @txn:fresh"):
            for call in ("edit.call(write, rows, 0, @txn:left, 1, 2)", "invoke write(edit rows[0], @txn:left, 1, 2)"):
                self.source.write_text(f"""import std.transaction
proc write(edit cell:word, {row}) ok(=) err(=)
  count = step
pub proc caller(@txn:fresh) ok(=) err(=)
  rows:word[1] := ..0
  {call}?
""")
                self.assert_rejected([VIVE, "check", self.source], "a word literal requires a verified read-only")

    def test_storage_group_width_preserves_edit_permissions(self):
        for fields, actuals in (("%Pair", "x, y"), ("view x y:word", "%Pair")):
            self.source.write_text(f"""frame Pair x:word y:word
proc write(edit cell:word, {fields}, edit count:word, view step:word) ok(=) err(=)
  count = step
pub proc caller(edit rows:buffer<word>, %Pair) ok(=) err(=)
  edit.call(write, rows, 0, {actuals}, 5, 7)?
""")
            self.assert_rejected([VIVE, "check", self.source], "a word literal requires a verified read-only")

    def test_refused_put_keeps_the_copy_until_a_call_edits_it(self):
        fn = self.export("""fn change(edit value:word)
  value +%= 1
  fail
pub fn caller(n:word):word
  using rows := slots.init<word>(1)
  item := n
  if try slots.put(rows, n, item) return 42 + rows[0]
  if item != n return 100
  if try change(edit item) return 200
  if item == n return 300
  return item
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 7, 2**64 - 1)] == [42, 8, 0]
        self.check_framed("sourceProgram", "selectedExecution")

    def test_inferred_cells_preserve_member_types_and_producer_failure(self):
        fn = self.export("""record Flag ready:bool derive forget
pub fn caller(n:word):word
  on fail return 91
  cell.new(status, Flag(n == 7).ready)?
  let ready:bool
  cell.take(status, ready)
  cell.new(pair, [n, word(ready)])?
  cell.take(pair, words)
  if try cell.new(box, owner.from(words[0] + 1))
    cell.take(box, data)
    using data
    return data[0] +% words[1]
  return 77
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 7, 2**64 - 1)] == [1, 9, 91]
        self.check_framed("sourceOwnership", "selectedExecution")

    def test_failed_offer_preserves_the_destination_ticket(self):
        fn = self.export("""type Rows = owner[1]
pub fn caller(n:word):word
  let cur:array<Rows,prefix>, source:Rows
  array.begin(cur)
  using on fail cur
    prefix.put(cur, owner.from(n))?
    if try prefix.put(cur, owner.from(7))
      drop(cur)
      return 100
    array.close(source, cur)?
  using source
  let pool:destinations<u8>
  slots.prepare(pool, 1)?
  out := &pool
  if try slots.claim(ticket, out, 0)
    on fail
      slots.cancel(out, ticket)
      slots.finish(empty, pool)
      using empty
      return empty.len
    slots.fill(out, ticket, u8(source[0][0]))
  slots.finish(rows, pool)
  using rows
  return word(rows[0]) + 1
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 7, 255, 256)] == [1, 8, 256, 0]
        self.check_framed("sourceOwnership", "destinationOwnership", "selectedExecution")
        self.source.write_text(self.source.read_text().replace("      slots.cancel(out, ticket)\n", ""))
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_put_consumes_scalar_results_and_preserves_their_sources(self):
        fn = self.export("""record Entry value:word derive forget
pub fn caller(n:word):word
  using rows := buffer.init<word>(2)
  k := n
  buffer.put(rows, k)?
  buffer.take(rows, k)?
  buffer.put(rows, k.bits[0,64])?
  buffer.put(rows, Entry(k).value)?
  return k +% rows[0] +% rows[1]
""", [WORD])
        assert [observe(fn, k)[0] for k in (0, 4, 2**64 - 1)] == [0, 12, 2**64 - 3]
        self.check_framed("sourceOwnership", "selectedExecution")

    def test_fill_copies_a_temporary_after_reading_the_count(self):
        fn = self.export("""opaque record Item value:u8 derive copy
fn make(edit count:word, key:word) -> out:Item
  count++
  guard key < 4
  return Item(u8(count))
pub fn caller(key:word):word
  count := 0
  on fail return 90 +% count
  let mask:word[2], cells:Item[2], rows:buffer<Item>
  array.fill(mask, 3)
  array.fill(cells, Item(u8(key & mask[1])))
  using cells
  seen := &cells[0]
  set(count, seen.value)
  if try buffer.repeat(rows, count, make(edit count, key))
    using rows
    if rows.len == 0 then return count
    return rows.len * 10 + word(rows[0].value)
  return count
""", [WORD])
        assert [observe(fn, n)[0] for n in range(6)] == [1, 12, 23, 34, 91, 92]
        self.check_framed("sourceOwnership", "selectedExecution")

    def test_reserved_fill_reads_index_and_count_before_the_seed(self):
        fn = self.export("""import std.vector as v
record Cell repr C value:word derive copy forget
fn tick(edit i:word):word
  i++
  return i
pub fn caller(n:word):word
  using rows := buffer.init<Cell>(2)
  v.extend_to(edit rows, 2, Cell(9))
  i := 0
  if try v.fill_reserved(edit rows, i, tick(edit i) -% n, Cell(tick(edit i)))
    return 10 * i + rows[0].value
  return 100 * i + rows[0].value
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 1, 2)] == [22, 29, 209]
        self.check_framed("sourceOwnership", "selectedExecution", "renderedFills")

    def test_quoted_imports_and_storage_fills_keep_distinct_effects(self):
        (self.work / "ops.vive").write_text("""pub fn fill(rows:&buffer<word>, lo hi seed:word)
  guard lo <= hi
pub fn extend_to(rows:&buffer<word>, stop seed:word)
  guard stop <= rows.capacity
""")
        fn = self.export("""import std.vector as v
import ops as buffer
pub fn caller(n:word):word
  using rows := buffer.init<word>(2)
  v.extend_to(edit rows, 1, 1)
  v.fill_reserved(edit rows, 0, 1, 10)
  seed := 7
  buffer.`fill`(rows,0,1,seed)
  if !try buffer.`extend_to`(rows,n,seed) return 9
  guard rows.len == 1, rows[0] == 10
  if !try buffer.fill rows 0 1 seed return 6
  buffer.extend_to(rows,n,8)?
  return rows.len * 10 + rows[rows.len - 1]
""", [WORD])
        assert [observe(fn, n)[0] for n in (1, 2, 3)] == [17, 28, 9]
        self.check_framed("renderedFills")

    def test_quoted_fill_names_select_receiver_methods(self):
        fn = self.export("""record Run limit:word derive copy forget
fn Run_fill(r:Run, n:word)
  guard n < r.limit
fn Run_extend_to(r:Run, n:word)
  guard n > 0
pub fn caller(n:word):word
  buffer := Run(3)
  if try buffer.`fill`(n)
    on fail return 8
    buffer.`extend_to`(n)
    using rows := buffer.init<Run>(1)
    buffer.extend_to(rows,1,Run(1))?
    buffer.fill(rows,0,1,Run(7))?
    return rows[0].limit
  return 9
""", [WORD])
        assert [observe(fn, i)[0] for i in (0, 1, 3)] == [8, 7, 9]
        self.check_framed()

    def test_repeat_keeps_a_seed_that_requires_disposal(self):
        fn = self.export("""opaque record Entry value:word derive copy
pub fn caller(n:word):word
  using seed := Entry(11)
  let rows:buffer<Entry>
  if try buffer.repeat(rows, n, seed)
    using rows
    if n == 0 then return seed.value
    rows[0].value = 23
    return rows[n - 1].value + seed.value
  return 90 + seed.value
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 1, 2, 2**64 - 1)] == [11, 34, 22, 101]
        self.check_framed("sourceOwnership", "selectedExecution")

    def test_move_captures_its_source_before_computing_the_destination(self):
        fn = self.export("""fn step(edit i:word):word
  i++
  return i
pub fn caller(n:word):word
  i := 0
  on fail return 90 +% i
  using t := slots.init<word>(4)
  slots.put(t, i.bits[0,3], 7)?
  if try slots.move(t, i, t, step(edit i) + n)
    slots.take(t, if n < 1 then 1 else i + n, x)?
    return x + i
  slots.take(t, 0b0, kept)?
  return kept * 10 + i
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 2, 3, 2**64 - 1)] == [8, 8, 71, 91]
        self.check_framed()
        self.source.write_text(self.source.read_text().replace("step(edit i) + n", "i[0,3]"))
        self.assert_rejected([VIVE, "check", self.source], "cannot open")

    def test_put_captures_index_before_evaluating_offer(self):
        fn = self.export("""fn make(edit i:word, n:word) -> item:owner
  i++
  guard n < 3
  return owner.from(i)
pub fn caller(n:word):word
  i := 0
  on fail return 90 +% i
  using vec := slots.init<owner>(n)
  if n == 2
    slots.put(vec, 0, owner.from(7))?
  if try slots.put(vec, i, make(edit i, n))
    return 10 * i + vec[0][0]
  last := owner.from(i)
  if try slots.put(vec, n -% 1, last)
    return vec[0][0] + vec[1][0]
  using last
  return last[0]
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 1, 2, 3, 2**64 - 1)] == [1, 11, 8, 91, 90]
        self.check_framed()

    def test_offering_length_reads_storage_and_moves_a_declared_field(self):
        fn = self.export("""record State<T> history:buffer<word> len:T
pub fn caller(n:word):word
  using cells := slots.init<owner>(1)
  using state := State<owner>(buffer.init<word>(2), owner.from(17))
  repeat 2
    buffer.put(state.history, state.history.len)?
  spare := owner.from(39)
  if try slots.put(cells, n, state.len)
    state.len = move spare
  else drop spare
  return state.history[1] + state.len[0]
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 1)] == [40, 18]
        self.check_framed()

    def test_take_as_offer_distinguishes_each_refusal(self):
        fn = self.export("""pub fn caller(n:word):word
  using table := slots.init<owner>(1)
  using stack := buffer.init<owner>(1)
  if n != 3 then buffer.put(stack, owner.from(73))?
  on fail return 90 +% stack.len
  if try slots.put(table, n - 1, buffer.take(stack))
    using item := slots.take(table, 0)
    return item[0]
  return stack.len
""", [WORD])
        self.check_framed("sourceOwnership")
        assert [observe(fn, n)[0] for n in range(4)] == [91, 73, 0, 90]

    def test_cursor_offer_distinguishes_exhaustion_and_missing_hole(self):
        source = """pub fn caller n:word -> out:word
  rows := buffer.init<owner>(1)
  using on fail rows
    if n != 0 then buffer.put(rows, owner.from(73))?
  compact.open(cur, rows)
  using cur
  on fail return 99
  if n == 1
    if try compact.keep(cur, compact.next_back(cur)) return 100
    return 101
  if try compact.keep(cur, compact.next(cur))
    using last := compact.last(cur)
    return last[0]
  return 102
"""
        fn = self.export(source, [WORD])
        self.check_framed("sourceOwnership", "selectedExecution")
        assert [observe(fn, n)[0] for n in range(3)] == [99, 101, 73]

        self.source.write_text(source.replace("return last[0]", "using next := compact.next(cur)\n    return last[0]"))
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_variant_field_tag_requires_visible_cases(self):
        provider = self.source.with_name("provider.vive")
        model = """pub variant Side = Empty | Item key:owner
pub fn make(key:word):Side
  if key == 0 return Side.Empty()
  ticket := owner.from(key)
  return Side.Item(move ticket)
"""
        provider.write_text(model)
        fn = self.export("""import provider (Side,make)
record Bundle side:Side
proc pick(read row:Bundle,n?:word) ok = n err =
  set n row.side.tag
  return ok
end
pub fn caller(x:word):word
  side := make(x)
  using row := Bundle(move side)
  return pick(row)
""", [WORD])
        self.check_framed("sourceOwnership")
        assert [observe(fn, n)[0] for n in (0, 3)] == [0, 1]

        provider.write_text(model.replace("pub variant", "pub opaque variant"))
        self.assert_rejected([VIVE, "check", self.source], "before projecting its payload")

    def test_storage_queries_and_nominal_fields(self):
        source = """record Named len capacity:word derive copy forget
record Bundle items:buffer<word> names:Named
proc dimensions(read row:Bundle,n?:word) ok = n err =
  locals limit width extra:word
  set n row.items.len
  read.place limit row.items capacity
  set width row.names.len
  read.place extra row names capacity
  mul n n 10
  add n n limit
  mul n n 100
  add n n width
  add n n extra
  return ok
end
pub fn caller(count:word):word
  items := buffer.init<word>(4)
  using on fail items
    for i in 0..count
      buffer.put(items,i)?
  using row := Bundle(move items,Named(3,17))
  return dimensions(row)
"""
        opened = (source.replace("read row:", "edit row:")
                        .replace("dimensions(row)", "dimensions(edit row)")
                        .replace("set n row.items.len", "buffer.len n row.items")
                        .replace("row.items capacity", "row.items.capacity"))
        for text in (source, opened):
            fn = self.export(text, [WORD])
            self.check_framed("sourceOwnership")
            assert [observe(fn, n)[0] for n in (0, 2, 4)] == [420, 2420, 4420]

        self.source.write_text(source.replace("read.place limit row.items capacity",
                                              "read.place row.names.len row.items capacity\n  set limit 4"))
        self.assert_rejected([VIVE, "check", self.source], "input 'row' requires edit")

    def test_last_kept_through_a_read_only_cursor(self):
        source = """record Pending items:compact<word>
proc recent(read row:Pending, n?:word) ok = n err =
  locals item:ref<word>
  compact.last item row.items ?
  ref.word n item
  return ok
end
fn kept(cursor:&compact<word>) -> item:&word@cursor
  return compact.last(cursor)
fn prepare(start:word) -> cur:compact<word>
  let data:buffer<word>
  buffer.init data 3 ?
  on fail drop(data)
  for j in 1..4
    item := j *% 11
    buffer.put data item ?
  compact.open cur data start ?
pub fn caller(start:word):word
  cur := prepare(start)
  using row := Pending(move cur)
  if try invoke recent(row, direct)
    shared := kept(&row.items)
    let n:word
    ref.word n shared
    return n +% direct
  return 0
"""
        fn = self.export(source, [WORD])
        self.check_framed("sourceOwnership", "nativeCompaction")
        assert [observe(fn, n)[0] for n in range(4)] == [0, 22, 44, 66]

        self.source.write_text(source.replace("ref.word n shared", "using moved := compact.next(row.items)\n    ref.word n shared"))
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_cursor_infers_fresh_destinations_on_each_transition(self):
        fn = self.export("""pub fn caller n:word -> out:word
  rows := buffer.init<word>(1)
  using on fail rows
    buffer.put(rows, 73)?
  if !try compact.open(cur, rows, n)
    drop rows
    return 99
  compact.len(count, cur)
  using on fail cur
    if try compact.next(cur, item)
      compact.keep(cur, item)?
    compact.last(view, cur)?
    drop view
  if !try compact.close(done, cur)
    drop cur
    return 91
  using done
  return done[0] + count
""", [WORD])
        self.check_framed()
        assert [observe(fn, n)[0] for n in range(3)] == [74, 73, 99]

    def test_repeated_take_reopens_a_fresh_scalar(self):
        source = """pub fn caller n:word -> out:word
  using rows := buffer.init<word>(n)
  for i in ..n
    cell.new(box, i)?
    cell.take(box, digit)
    buffer.put(rows, digit +% 1)?
  h := 0
  while try buffer.take(rows, item)
    h = h *% 7 +% item
  return h
"""
        fn = self.export(source, [WORD])
        self.check_framed("sourceOwnership", "selectedExecution")
        assert [observe(fn, n)[0] for n in (0, 4)] == [0, 1534]

        self.source.write_text(source.replace("  while try", "  let item:word\n  while try"))
        self.assert_rejected([VIVE, "check", self.source], "must be vacant")

    def test_repeated_take_widens_on_success_and_retains_the_prior_scalar(self):
        fn = self.export("""record Rack cells:slots<u8>
fragment Extract n:word local rack
  using rack := Rack(slots.init<u8>(2))
  last := 91
  on fail return last
  for i in ..2
    slots.put(rack.cells, i, u8(42 + i))?
    last = slots.take(rack.cells, i * n)
  return last
pub fn caller(n:word):word
  expand Extract n
""", [WORD])
        self.check_framed()
        assert [observe(fn, n)[0] for n in range(3)] == [42, 43, 42]

    def test_put_disposes_a_temporary_record_on_refusal(self):
        fn = self.export("""record Bucket hits:word data:buffer<word>
pub fn caller(n:word):word
  on fail return 99
  using table := slots.init<Bucket>(n)
  raw := buffer.init<word>(1)
  using on fail raw
    buffer.put(raw, n + 1)?
  slots.put(table, 0, Bucket(0, move raw))?
  return table[0].data[0]
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 1, 4, 2**64 - 1)] == [99, 2, 5, 99]
        self.check_framed()

        self.source.write_text("""resource Duty data:owner
pub fn caller(edit vec:buffer<Duty>, n:word)
  buffer.put(vec, Duty(owner.from(n)))?
""")
        self.assert_rejected([VIVE, "check", self.source], "has no implicit disposer")

    def test_storage_initializers_use_context_and_vacant_places(self):
        (self.work / "ops.vive").write_text("pub fn init<T>(n:word):word => n +% 2\n")
        source = """import "ops.vive" as buffer
fn cap(vec:&buffer<word>):word => vec.capacity
pub fn caller(n:word):word
  on fail return 99
  using vec:buffer<word> := buffer.init(n + 1)
  using cells := slots.init<word>(vec.capacity)
  item := buffer.`init`<word>(n)
  slots.put cells n item ?
  return cells[n] + cap(buffer.init(cells.len))
"""
        fn = self.export(source, [WORD])
        assert [observe(fn, n)[0] for n in (0, 4, 2**64 - 1)] == [3, 7, 99]
        self.check_framed()

        self.source.write_text(source.replace("using cells :=", "using cells:slots<owner> :="))
        self.assert_rejected([VIVE, "check", self.source], "requires a slots<word> destination")
        self.source.write_text(source.replace("  using cells", "  vec = buffer.init(n)\n  using cells"))
        self.assert_rejected([VIVE, "check", self.source], "must be vacant")

    def test_owner_allocation_saves_values_before_later_edits(self):
        fn = self.export("""fn advance(edit pos:word):word
  pos += 1
  return pos
pub fn caller(n:word):word
  pos := n
  on fail return 99
  using data := owner.from(pos, advance(edit pos), pos)
  using zero := owner.new(data.len)
  return zero[2] + 100 * data[0] + 10 * data[1] + data[2]
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 4, 2**64 - 1)] == [11, 455, 99]
        self.check_framed()

    def test_owner_allocations_survive_colliding_exports(self):
        (self.work / "fill.vive").write_text("pub fragment Fill place dst place n\n  dst = owner.from(n)\n")
        (self.work / "ops.vive").write_text("pub fn from(n:word):word => n +% 1\npub fn new(n:word):word => n +% 2\n")
        fn = self.export("""import "fill.vive" (Fill)
import "ops.vive" as owner
pub fn caller(n:word):word
  let data:owner
  expand Fill data n
  using data
  using zero := owner.new(1)
  return data[0] +% zero[0] +% owner.`from`(n) +% owner.`new`(n)
""", [WORD])
        assert observe(fn, 7)[0] == 24
        self.check_framed()

    def test_update_and_read_an_owner_field(self):
        fn = self.export("""record Row data:owner
fn advance(edit pos:word):word
  old := pos
  pos++
  return old
fn read(row:&Row, i:word):word => row.data[i]
pub fn caller(n i:word):word
  using row := Row(owner.from(n, i))
  on fail return 99
  pos := i
  row.data[advance(edit pos)] +%= pos
  return read(&row, i)
""", [WORD, WORD])
        assert [observe(fn, 41, i)[0] for i in (0, 1, 2)] == [42, 3, 99]
        self.check_framed()

    def test_nested_view_edit_preserves_writeback_and_padding(self):
        fn = self.export("""pub record Row repr C count:word tag:u8 derive copy forget
pub record Box repr C rows:Row[2] derive copy forget
fn bump(edit count:word, stop:word) -> b:word
  count +%= 1
  guard count < stop
  b = count
fn forward(edit boxes:mutview<Box>, i stop:word):word
  return bump(edit boxes[0].rows[i].count, stop)
pub fn caller(edit boxes:mutview<Box>, i stop:word):word
  on fail return 99
  a := forward(edit boxes,i,stop)
  b := bump(edit boxes[0].rows[i].count, stop)
  return a +% b
""", [c.POINTER(WORD), c.c_size_t, WORD, WORD])
        tag_and_padding = 0xFFEEDDCCBBAA9988
        row = (WORD * 4)(0, 0, 5, tag_and_padding)
        assert observe(fn, row, 1, 1, 7)[0] == 99
        assert list(row) == [0, 0, 7, tag_and_padding]
        assert observe(fn, row, 1, 1, 10)[0] == 17
        assert list(row) == [0, 0, 9, tag_and_padding]
        self.check_framed("renderedObjects", "renderedRelease")

    def test_reused_editor_keeps_type_arguments_absent_from_its_frame(self):
        fn = self.export("""pub record Row repr C count:word derive copy forget
fn add<T:integer>(edit count:word):word
  n:T := 255
  n +%= 1
  count +%= n.bits
  return count
fn wide(edit rows:mutview<Row>, i:word):word
  return add<u16>(edit rows[i].count)
pub fn caller(edit rows:mutview<Row>, i:word):word
  on fail return 99
  x := add<u8>(edit rows[i].count)
  y := wide(edit rows,i)
  z := add<u16>(edit rows[i].count)
  return x +% y +% z
""", [c.POINTER(WORD), c.c_size_t, WORD])
        rows = (WORD * 2)(8, 2)
        assert observe(fn, rows, 2, 1)[0] == 774
        assert list(rows) == [8, 514]
        self.check_framed("sourceProgram", "renderedObjects", "renderedRelease")

    def test_nested_slot_edit_preserves_writes_on_refusal(self):
        fn = self.export("""variant Table = Open rows:slots<slots<word>> | Closed
fn replace(edit item:word, value:word) -> old:word
  saved := item
  item = value
  guard value != 0
  old = saved
pub fn caller(i j value:word) -> status previous current:word
  rows := slots.init<slots<word>>(2)
  using on fail rows
    using on fail row := slots.init<word>(2)
      slots.put(row, 0, 7)?
      slots.put(rows, 0, row)?
  using table := Table.Open(move rows)
  ok := 0
  before := 0
  with edit table as Open(store)?
    on fail return 2, 0, store[0][0]
    if try invoke replace(edit store[i][j], value, prior)
      ok = 1
      before = prior
  with edit table as Open(store)?
    return ok, before, store[0][0]
""", [WORD, WORD, WORD])
        assert observe(fn, 0, 0, 9) == (1, 7, 9)
        assert observe(fn, 0, 0, 0) == (0, 0, 0)
        for i, j in ((1, 0), (0, 1), (2, 0), (0, 2)):
            assert observe(fn, i, j, 9) == (2, 0, 7)
        self.check_framed("sourceProgram")

    def test_resident_word_read_checks_outer_slot_before_inner_index(self):
        fn = self.export("""record Row data:owner
fn at(edit steps:word, i:word):word
  steps++
  return i
pub fn caller(i j:word):word
  let rows:slots<Row>
  slots.init rows 2 ?
  using rows
  using on fail row := Row(owner.from(7, 13))
    slots.put rows 0 row ?
  steps := 0
  on fail return steps * 100
  x := rows[at(edit steps, i)].data[at(edit steps, j)]
  let old:Row
  slots.take rows i old ?
  drop old
  return steps * 100 + x
""", [WORD, WORD])
        assert [observe(fn, *ij)[0] for ij in ((0, 1), (0, 2), (1, 0), (2, 0))] == [213, 200, 100, 100]
        self.check_framed()

        self.source.write_text("""fn erase(edit items:slots<owner>):word
  let old:owner
  slots.take items 0 old ?
  drop old
  return 0
pub fn caller(edit items:slots<owner>):word => items[0][erase(edit items)]
""")
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_field_and_fresh_method_place(self):
        fn = self.export("""record Page repr C view:word derive copy forget
fn Page_read(page:&Page) -> value:word
  guard page.view != 0
  return page.view
pub fn caller(n:word) -> ok input out:word
  using page := Page(n)
  if try invoke Page_read(&page, value: view)
    return 1 n view
  return 0 n 0
""", [WORD])
        assert observe(fn, 17) == (1, 17, 17)
        assert observe(fn, 0) == (0, 0, 0)
        self.check_framed()

    def test_indexed_methods(self):
        fn = self.export("""methods write
record Cell repr C value:word derive copy forget

fn advance(edit i:word) -> old:word
  old = i
  i +%= 1

fn Cell_value(c:&Cell) -> n:word => c.value + 10
fn write(edit c:Cell, n:word)
  c.value = n

pub fn caller(start:word) -> left right end:word
  cells:Cell[2] := ..0
  i := start
  other := start ^ 1
  edit.call write cells other 20 ?
  cells[advance(edit i)].write(advance(edit i))
  return cells[0].value(), cells[1].value, i

""", [WORD])
        assert observe(fn, 0) == (11, 20, 2)
        assert observe(fn, 1) == (30, 2, 3)
        self.check_framed()

    def test_tested_method(self):
        fn = self.export("""record Inbox repr C capacity attempts:word derive copy forget
record Lane repr C inbox:Inbox derive copy forget
fn Inbox_receive(edit inbox:Inbox, take msg:buffer<u8>) -> first:word ! msg
  inbox.attempts += 1
  guard msg.len <= inbox.capacity
  first = word(msg[0])
  drop(msg)

pub fn caller(index:word) -> attempts status value:word
  lanes:Lane[2] := ..0
  lanes[0].inbox.capacity = 1
  let msg:buffer<u8>
  one := 1
  seed := u8(37)
  buffer.repeat msg one seed ?
  let first:word
  using on fail msg
    on fail
      v := word(msg[0])
      drop(msg)
      return 0, 2, v
    if !try invoke Inbox_receive(edit lanes[index].inbox, move msg, first)
      v := word(msg[0])
      n := lanes[1].inbox.attempts
      drop(msg)
      return n, 0, v
  return lanes[0].inbox.attempts, 1, first
""", [WORD])
        assert observe(fn, 0) == (1, 1, 37)
        assert observe(fn, 1) == (1, 0, 37)
        assert observe(fn, 2) == (0, 2, 37)
        self.check_framed("sourceResidentEdit", "sourceOwnership")

    def test_edit_call_checks_the_written_transaction_cut(self):
        source = '''import std.transaction
proc write(edit n:word, @txn:fresh) ok(n,@txn:fresh) err(n,@txn:fresh)
  n +%= 1

pub proc caller(@txn:fresh) ok(@txn:fresh) err(@txn:fresh)
  rows:word[1] := ..0
  edit.call(write, rows, 0, @txn:left)?
'''
        indexed = source.replace("edit.call(write, rows, 0,", "invoke write(edit rows[0],")
        inferred = indexed.replace(", @txn:left", "")
        self.source.write_text(inferred.replace("write(edit n:word", "write<fresh:integer>(edit n:fresh"))
        self.check_framed("sourceProgram", "sourceResidentEdit")
        for program in (source, indexed):
            self.source.write_text(program)
            self.check_framed("sourceProgram")
            self.source.write_text(program.replace("@txn:left", "@txn:right"))
            self.assert_rejected([VIVE, "check", self.source], "does not supply the declared protocol state")

    def test_expanded_permission_needs_a_whole_effect_name(self):
        source = """extern c threadsafe fn flush(id:word) = external_flush effect sync@id
fragment Flush syntax action place fd
  permit[action@fd] invoke flush(fd)?
pub fn caller(fd:word)
  expand Flush sync fd
"""
        self.source.write_text(source)
        self.check_framed("sourceProgram")
        for split in (source.replace("sync@id", "sy nc@id"),
                      source.replace("action@", "action nc@").replace("Flush sync", "Flush sy")):
            self.source.write_text(split)
            self.assert_rejected([VIVE, "check", self.source], "keep the name or integer together")
        self.source.write_text(source.replace("permit[action@", "action[sync@").replace("Flush sync", "Flush permit"))
        self.assert_rejected([VIVE, "check", self.source], "write 'permit' directly")

    def test_provider_family_supplies_the_type_to_a_written_query(self):
        source = """pub family Make name C
  pub extern c fn name() -> n:word = sizeof(C) value
instantiate Make width uint64_t
pub fn caller():word => width()
"""
        width = self.export(source, [], "--trust-foreign-module", self.source, outputs=1)
        self.assertEqual(observe(width), (c.sizeof(WORD),))
        self.source.write_text(source.replace("sizeof(C)", "C(uint64_t)").replace("width uint64_t", "width sizeof"))
        self.assert_rejected([VIVE, "check", self.source], "write 'sizeof' directly")

    def test_permission_after_imported_frame_selects_the_visible_place(self):
        lib = self.work / "lib.vive"
        worker = """pub frame Pair left:word target:word
  expose left
extern c threadsafe fn flush(id:word) = external_flush effect sync@id
pub proc via(%Pair, view user:word) ok(=) err(=)
  invoke flush(user)?
"""
        lib.write_text(worker)
        self.source.write_text("""import "lib.vive" (Pair as G, via)
pub proc caller(%G, view target:word) ok(=) err(=)
  permit[sync@target] invoke via(%G, target)?
""")
        self.check_framed("sourceProgram")
        lib.write_text(worker.replace("flush(user)", "flush(target)"))
        self.assert_rejected([VIVE, "check", self.source], "outside the permitted resources")

    def test_permission_names_the_explicit_input_in_a_shadowing_scope(self):
        source = """frame G left:word right:word
extern c threadsafe fn flush(id:word) = external_flush effect sync@id
fn via(a b c:word)
  invoke flush(c)?
pub proc caller(%G)
  scope
    left := 19
    permit[sync@left] invoke via(%G, left)?
"""
        self.source.write_text(source)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("flush(c)", "flush(a)"))
        self.assert_rejected([VIVE, "check", self.source], "outside the permitted resources")

    def test_permission_prefers_the_most_specific_projected_input(self):
        for roles, args in (("edit pair:Pair, raw:word", "box.pair, box.pair.right"),
                            ("raw:word, edit pair:Pair", "box.pair.right, box.pair")):
            source = f"""extern c threadsafe fn flush(id:word) = external_flush effect sync@id
pub record Pair left right:word derive copy forget
pub record Box pair:Pair derive copy forget
fn via({roles})
  invoke flush(raw)?
pub fn caller(edit box:Box)
  permit[sync@box.pair.right] invoke via({args})?
"""
            self.source.write_text(source)
            self.check_framed("sourceProgram")
            self.source.write_text(source.replace("flush(raw)", "flush(pair.right)"))
            self.assert_rejected([VIVE, "check", self.source], "outside the permitted resources")

    def test_staged_word_binds_defaults_and_outputs_on_success_only(self):
        source = """fn bump(edit a:word, k:word=6) -> out:word
  a +%= k
  if a > 12
    fail
  return 2 *% a
pub fn caller(n:word):word
  saved := 7
  if try invoke bump(n => saved, out:value)
    return saved +% value +% 100 *% n
  return saved +% n
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 1)[0] == 121
        assert observe(fn, 10)[0] == 17
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("n => saved", "n, =>, saved"))
        self.assert_rejected([VIVE, "check", self.source], "one argument")

    def test_staged_word_reads_a_field_before_a_later_edit(self):
        fn = self.export("""record Pair left right:word derive copy forget
record Box pair(*):Pair derive copy forget
fn bump(edit x:word, amount:word):word
  x +%= amount
  return x
fn change(edit p:Box):word
  p.left = 19
  return 2
pub fn caller(n:word):word
  p := Box(Pair(n,37))
  invoke bump(p.left => p.right, change(edit p), out)?
  return p.left +% p.right +% out
""", [WORD])
        assert observe(fn, 4)[0] == 31
        self.check_framed("sourceProgram")

    def test_permission_after_a_writeback_counts_one_input(self):
        source = """extern c threadsafe fn flush(id:word) = external_flush effect sync@id
proc via(edit a:word, view b c d:word) ok(=) err(=)
  invoke flush(b)?
pub fn caller(left target x y:word):word
  permit[sync@target] invoke via(left => saved, target, x, y)?
  return saved
"""
        self.source.write_text(source)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("flush(b)", "flush(d)"))
        self.assert_rejected([VIVE, "check", self.source], "outside the permitted resources")

    def test_joined_frames_assert_part_of_the_derived_grant(self):
        source = """import std.channel
import std.transaction
proc left(edit n:mutbytes, @tx, view k:u8, @txn:fresh) ok(=) err(=)
  n[0] = k
proc right<T:integer>(@rx, edit x:T) ok(=) err(=)
  x = 0
pub proc caller(@tx, @rx, @txn:fresh, edit rows:mutbytes) ok(=) err(=) !{spawn}
  k:u8 := 42
  x := 3
  invoke parallel left(edit rows[..], .., @tx) | right(edit x, @txn:left)?
"""
        self.source.write_text(source)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("@txn:left", "@txn:right"))
        self.assert_rejected([VIVE, "check", self.source], "disagrees with worker signatures")

    def test_indexed_refusal_consumes_an_offer(self):
        for header, offer in [
            ("fn write(edit cell:u8, view flag:word, take token:owner) -> token, out:u8", "move token"),
            ("proc write(edit cell:u8, view flag:word, token:owner, out) ok(=,out:u8) err(cell,flag)", "token"),
            ("frame Offer token:owner\n"
             "proc write(edit cell:u8, view flag:word, %Offer, out) ok(=,out:u8) err(cell,flag,%Offer.empty)", "token"),
        ]:
            fn = self.export(f"""{header}
  cell = 3
  if flag != 0
    drop token
    fail
  out = 42

pub fn caller(i n:word):word
  rows:u8[1] := ..0
  let token:owner
  owner.from token 6 ?
  using on fail token
    on fail
      drop token
      return 99
    if try invoke write(edit rows[i], n, {offer}, out)
      drop token
      return word(out)
  return word(rows[0])
""", [WORD, WORD])
            assert [observe(fn, i, n)[0] for i, n in [(0, 0), (0, 1), (1, 0)]] == [42, 3, 99]
            self.check_framed("sourceResidentEdit", "sourceOwnership")

    def test_leading_grant_keeps_storage_positions(self):
        source = """import std.channel
proc write(@tx, edit cell:word, out?:word) ok(=,out) err(=)
  cell = 42
  out = cell
proc put(@tx, edit part:mutslice<word>, view n:word) ok(=) err(=)
  part[0] = n
pub proc caller(@tx, edit values:buffer<word>) ok(=) err(=)
  rows:word[1] := ..0
  n := write(edit rows[0])
  invoke put(edit values[..], .., @tx)?
"""
        bind = "n := write(edit rows[0])"
        for stmt in (bind, "edit.call(write, rows, 0, n)?", "edit.call(write, rows, 0, .., @tx)?\n  n := out"):
            self.source.write_text(source.replace(bind, stmt))
            self.check_framed("sourceResidentEdit", "sourceSlicePair", "sourceProgram")
        self.source.write_text(source.replace(", .., @tx)", ", .., missing: @tx)"))
        self.assert_rejected([VIVE, "check", self.source])

    def test_imported_group_crosses_indexed_edits_and_a_child_window(self):
        (self.work / "ops.vive").write_text('''pub frame G hidden:owner resident:word
  expose resident
pub proc put(%G, edit target:u8)
  target = u8(resident)
  resident +%= 1
pub proc mark(edit part:mutslice<word>, %G)
  part[0] = resident
''')
        self.source.write_text('''import "ops.vive" (G as Inputs, put, mark)
record Pair a:u8 b:u8 derive copy forget
pub proc caller(%Inputs, total?:word) ok(=,total) err(=)
  rows:Pair[1] := ..0
  invoke put(%Inputs, edit rows[0].a)?
  invoke put(%Inputs, edit rows[0].b)?
  using counts:buffer<word> := ..0
  buffer.reserve counts 1 ?
  seed := 0
  buffer.put counts seed ?
  invoke mark(edit counts[..], %Inputs)?
  total = word(rows[0].a) +% word(rows[0].b) +% counts[0]
''')
        self.check_framed("sourceResidentEdit", "sourceOwnership", "sourceProgram")

    def test_indexed_lexical_call_edits_captures_only_after_selection(self):
        source = """pub fn caller(i `else`:word):word
  rows:word[1] := ..0
  hits := 0
  mark := fn(edit cell hits:word)
    cell = 42
    hits +%= 1
    guard `else` == 0
  forward := fn():word
    on fail return 90 +% hits
    if try mark(edit rows[i], ..)
      return rows[0] +% hits
    return 10 +% rows[0] +% hits
  return forward()
"""
        direct = source.replace("mark(edit rows[i], ..)", "edit.call(mark, rows, i, ..)")
        for text, missing in [(source, 90), (direct, 10)]:
            fn = self.export(text, [WORD, WORD])
            assert [observe(fn, i, skip)[0] for i, skip in [(0, 0), (0, 1), (1, 0)]] == [43, 53, missing]
            self.check_framed("sourceProgram", "sourceResidentEdit", "sourceOwnership")

    def test_forwarding_a_captured_field_for_edit(self):
        fn = self.export("""record Totals hits:word readings:owner

fn bump(edit n:word)
  n +%= 1

pub fn caller(seed:word):word
  using counts := Totals(seed, owner.from(13))
  update := fn()
    bump(edit counts.hits)
  update()
  return counts.hits +% counts.readings[0]
""", [WORD])
        assert observe(fn, 28)[0] == 42
        self.check_framed("sourceProgram", "sourceOwnership")

    def test_missing_resident_settles_consumed_owners(self):
        fn = self.export("""pub fn caller(k:word):word
  let cache ticket:owner
  owner.from cache 6 ?
  mark:word[2] := [7,8]
  using on fail cache
    owner.from ticket 9 ?
  on fail return 100 +% mark[1]
  edit mark[k] as n?
    drop cache
    drop ticket
    n += 1
    if k == 1 yield fail
  return mark[k]
""", [WORD])
        assert [observe(fn, i)[0] for i in (0, 1, 2)] == [8, 109, 108]
        self.check_framed("sourceResidentEdit", "sourceOwnership")

    def test_signed_coordinates(self):
        for policy in ("checked", "wrapping"):
            fn = self.export(f"""places: word
arithmetic {policy}
record Row repr C value:word derive copy forget
fn pick(edit count, index:i8) -> selected:i8
  count += 1
  return index
fn combine(cell:&Row, other):word => cell.value + other
pub fn caller(i:i8) -> accepted value visits
  cells:Row[129] := ..0
  visits = 0
  on fail return 0 0 visits
  cells[pick(edit visits, i) + 1].value = 7
  item := cells[i + 1].value
  value = combine(&cells[i + 1], item)
  accepted = 1
""", [c.c_int8])
            for i in range(-128, 128):
                assert observe(fn, i) == ((1, 14, 1) if -1 <= i < 127 else (0, 0, 1))
            self.check_framed()

    def test_computed_places(self):
        fn = self.export("""places: word
arithmetic wrapping
type LE16 = bytes<u16le>
record Cursor repr C index derive copy forget

fn next(edit i) -> prior
  prior = i
  i++

pub fn caller(edit row:mutbytes, start) -> pos before after
  cursor := Cursor(start)
  place i = cursor.index, first = row[i], aligned = row.LE16[next(edit i) + 1], second = row[i]
  place odd = row.u16le[@2 * i - 1], unused = row.u64le[@i + 100]
  snapshot := i
  i++
  first = 21
  second = 42
  aligned = 0x1234
  prior := odd
  odd = 0xabcd
  return snapshot prior aligned
""", [BYTE, c.c_size_t, WORD])
        for i in range(1, 4):
            row = (c.c_uint8 * (2 * i + 4))()
            assert observe(fn, row, len(row), i) == (i + 1, 0x3400, 0x12ab)
            assert bytes(row) == bytes(i) + bytes([21, 42]) + bytes(i - 1) + b"\xcd\xab\x12"
        self.check_framed()

    def test_indexed_places(self):
        fn = self.export("""record Cell repr C low high extra:word derive copy forget
fn advance(edit low high:word, amount:word)
  low += amount
  high += 1

fn Cell_mark(edit cell:Cell)
  cell.low = 12

pub fn caller(start:word) -> sum left right:word
  cells:Cell[2] := ..0
  i := start
  place pending = cells[i], unused = cells[100]
  place cells[i](low high)
  extra := 2
  i = start ^ 1
  high = extra
  if i < 2
    cells:Cell[2] := ..0
    i:word := 9
    place current = pending, current(low high)
    low = 7
  for lane in ..2
    place cells[lane](..)
    for step in ..2
      advance(edit low high, lane + step)
  let old:Cell[2]
  move cells old
  cells = ..0
  pending.mark()
  if try invoke advance(.., amount: 1)
    return old[start].low + old[start].high, cells[0].low, cells[1].low
  fail
""", [WORD])
        assert observe(fn, 0) == (12, 13, 0)
        assert observe(fn, 1) == (14, 0, 13)
        self.check_framed()

    def test_nested_cursor(self):
        fn = self.export("""places: word
fn step(edit pos, col):word
  pos += 1
  return col

fn read_first row:word[] => row[0]
fn pick(rows:slots<buffer<word>>, edit pos, col):word
  if col >= 2 return read_first(&rows[step(edit pos, col - 2)])
  return rows[pos][step(..)]

pub fn caller start col -> ok pos value
  using rows:slots<buffer<word>> := ..0
  slots.reserve rows 2 ?
  v := 81
  data:buffer<word> := ..0
  using on fail data
    buffer.reserve data 1 ?
    buffer.put data v ?
    slots.put rows 0 data ?
  pos = start
  if try invoke pick(rows pos col found)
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
record Cell repr C low high:word derive copy forget
signature edit: cells[which](low):Cell[2]
signature Chosen cells edit which:word
fn step ..Chosen
  which ^= 1
  low = 9

fn read cells[j].high:Cell[2], j:word => high

pub fn caller start -> left right seen
  cells:Cell[2] := ..0
  cells[1].high = 42
  which := start
  if try invoke step(..)
    return cells[0].low, cells[1].low, read(cells, which)
  return which, cells[0].low, cells[1].low
""", [WORD])
        assert observe(fn, 0) == (9, 0, 42)
        assert observe(fn, 1) == (0, 9, 0)
        # The refusal at the write keeps the edit that preceded it.
        assert observe(fn, 3) == (2, 0, 0)
        self.check_framed()

    def test_indexed_octets(self):
        fn = self.export("""methods pack_count
places: word
type LE16 = bytes<u16le>
record Initial repr C LE16:u32[1] derive copy forget
record Row repr C data:u8[6] calls:word derive copy forget
type Holder = cell<Row>
signature edit: box(..):Holder

fn next(box):word
  before := calls
  box.calls += 1
  data[0] = 7
  return before

fn change(box saved):word
  data[2] = 0
  return saved

fn apply box offset
  saved := data.LE16[next(..)]
  data.LE16[next(..)] += change(..)
  data.u16be[@offset] = data.LE16[1]

fn pack_count(edit value:word):word
  value = value << 16
  return value

pub fn caller offset -> success value visits
  row:Row := ..0
  init:Initial[1] := ..0
  init[0].LE16[0] = 0x04030201
  row.data.u32le[0] = init[0].LE16[0]
  let box:Holder
  cell.new box row ?
  using box
  ok := 0
  if try invoke apply(edit box, offset) then ok = 1
  snapshot := box.data.u32le[0]
  packed := box.calls.pack_count() | box[0].data.u16be[@4]
  return ok snapshot packed
""", [WORD])
        assert observe(fn, 4) == (1, 0x06040207, 0x20604)
        assert observe(fn, 5) == (0, 0x06040207, 0x20000)
        self.check_framed()

    def test_byte_positions(self):
        fn = self.export("""places: word
type Half = bytes<u16be>
fn next(edit n):word
  before := n
  n += 1
  return before
fn combine a b => a + b
fn read row:Half => combine(row[@1] row[1])

pub fn caller(edit data:mutbytes, pos) -> ok visits value
  i := 0
  on fail return 0, i, 0
  data.Half[@pos + next(edit i)] += next(edit i)
  return 1, i, read(data.Half)
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
        assert observe(fn, data, 5, 4) == (0, 1, 0)
        assert observe(fn, data, 5, 1) == (1, 2, 0x0204 + 0x0404)
        assert bytes(data) == bytes([1, 2, 4, 4, 5])
        self.check_framed()

    def test_slot_header(self):
        fn = self.export("""places: word
record Cell repr C value:word derive copy forget
type Cells = slots<Cell>
fn read_slot(edit cells[i].value:Cells, i mode:word):word
  if mode == 0 return 19
  if mode == 2
    slots.reserve cells 1 ?
    item := Cell(40)
    slots.put cells i item ?
  return value

pub fn caller mode -> present found used
  using cells:Cells := ..0
  if try invoke read_slot cells 0 mode v return 1, v, mode
  return 0, 0, mode
""", [WORD])
        assert observe(fn, 0) == (1, 19, 0)
        assert observe(fn, 1) == (0, 0, 1)
        assert observe(fn, 2) == (1, 40, 2)
        self.check_framed()

    def test_packed_update_keeps_the_captured_row(self):
        fn = self.export("""record Row data:u8[2] derive copy forget
fragment Count(place packet)
  packet.u16be[0] += 1
pub fn caller(i:word) -> lo hi original:word
  rows:Row[2] := ..0
  place packet = rows[i].data
  scope
    rows:Row[2] := ..0
    packet.u16be[0] += 1
    expand Count(packet)
  return rows[0].data[1], rows[1].data[1], i
""", [WORD])
        assert observe(fn, 0) == (2, 0, 0)
        assert observe(fn, 1) == (0, 2, 1)
        self.check_framed("sourceProgram")

    def test_captured_index_survives_inner_names(self):
        fn = self.export("""fragment Count(place row)
  row += 1
pub fn caller(i:word) -> lo hi original:word
  rows:word[2] := [10,20]
  place entry = rows[i]
  scope
    i := 1
    entry += 1
    expand Count(entry)
  return rows[0], rows[1], i
""", [WORD])
        assert observe(fn, 0) == (12, 20, 0)
        assert observe(fn, 1) == (10, 22, 1)
        self.check_framed("sourceProgram")

    def test_relayed_quoted_selection_respects_the_live_field(self):
        source = """record Row left right:word derive copy forget
fragment Update(place row, syntax columns)
  static for field in columns
    row.{field} = 7
pub fn caller():word
  row := Row(1, 2)
  hold := &row.left
  static for `T` in [right]
    expand Update(row, [`T`])
  return word(hold) *% 10 +% row.right
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (17,))
        self.source.write_text(source.replace("hold := &row.left", "hold := &row.right"))
        self.assert_rejected([VIVE, "check", self.source], "live read")

    def test_quoted_column_cells_and_selectors(self):
        fn = self.export("""record Row view:word derive copy forget
pub fn caller(k:word):word
  `left-row` := Row(k)
  right := Row(1)
  a b := each [`left-row`.`view` right.view]
  if all [`left-row` right].`view` == `a` return b
  return a +% b
""", [WORD])
        assert [observe(fn, k)[0] for k in (1, 2)] == [1, 3]
        self.check_framed("sourceProgram")

    def test_quoted_statement_places(self):
        fn = self.export("""record Limits lo hi:word derive copy forget
pub fn caller(edit `out-bytes`:mutbytes, k:word) -> value:word
  read `out-bytes`[0] u8(start)
  `range` := Limits(1,3)
  place `range`(lo hi)
  `true`:word[2] := [lo,hi]
  edit `true`[k] as n?
    n += start
  first `if`:word := 0
  if k == 1 then first = `if` = `true`[k]
  else `if` = `true`[k]
  write `out-bytes`[1] u8(`if`)
  value = first
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 2)(10, 0)
        assert observe(fn, data, 2, 0)[0] == 0 and data[1] == 11
        assert observe(fn, data, 2, 1)[0] == 13 and data[1] == 13
        self.check_framed("sourceProgram", "sourceResidentEdit")
        saved = self.export(self.saved(self.source.read_text()), [BYTE, c.c_size_t, WORD])
        assert observe(saved, data, 2, 0)[0] == 0 and data[1] == 11

    def test_quoted_index_and_field_in_place_groups(self):
        fn = self.export("""record Cell view:word derive copy forget
fn bump(edit left `else`:word)
  left +%= 2
  `else` +%= 3
fn digits(a b:word):word => a *% 10 +% b
pub fn caller(n:word) -> first second total:word
  cells:Cell[2] := ..0
  `if` := n & 1
  other := n
  cells[`if`].`view` = n
  bump(edit cells[`if`].`view` other)
  return cells[`if`].`view`, other, digits(cells[`if`].`view` other)
""", [WORD])
        assert observe(fn, 17) == (19, 20, 210)
        self.check_framed("sourceEvaluation")

    def test_indexed_edit(self):
        fn = self.export("""places: word
arithmetic wrapping
record Pair repr C points derive copy forget
mobile record Cache rows:slots<Pair> edits:word
fragment Bonus place rows bonus local row
  edit rows[0] as {row}_0?
    {row}_0.points += bonus

pub fn caller mode -> total edits_seen last
  using cache:Cache := ..0
  place cache(..)
  slots.reserve rows 2 ?
  item := Pair(4)
  slots.put rows 0 item ?
  index := if mode != 0 then 0 else 1
  edit cache.rows[index] as row(points) -> score else refused
    index += 1
    charge := fn()
      cache.edits = edits + 1
    charge()
    points += mode
    guard mode == 2
    yield points + index
  row_0 := 2
  expand Bonus cache.rows row_0
  return rows[0].points, edits, score
  refused:
  return rows[0].points, edits, index
""", [WORD])
        assert observe(fn, 0) == (4, 0, 1)
        assert observe(fn, 1) == (5, 1, 1)
        assert observe(fn, 2) == (8, 1, 7)
        self.check_framed()

    def test_match_consumes_captured_variant(self):
        fn = self.export("""resource Job id:word
variant Parcel = Empty | Full item:Job
pub fn caller(k:word):word
  parcel := Parcel.Full(Job(k))
  receive := fn():word
    match parcel
      Empty => return 0
      Full(item) =>
        unpack item id
        return id
  return receive()
""", [WORD])
        assert observe(fn, 17)[0] == 17
        self.check_framed()

    def test_editor_transfers(self):
        fn = self.export("""record Pair points:word derive copy forget
pub fn caller(mode:word):word
  using rows:slots<Pair> := ..0
  slots.reserve rows 2 ?
  item := Pair(4)
  slots.put rows 0 item ?
  index := if mode == 0 then 1 else 0
  edit rows[index] as row(points) -> active:bool else refused
    step := fn():word
      return 1
    points += step()
    if mode == 1 yield fail
    if mode == 2 fail
    if mode == 3 return points + 100
    yield points == 5
  if active return rows[0].points
  return 0
  refused:
  return rows[0].points + 10
""", [WORD])
        assert [observe(fn, mode)[0] for mode in (0, 1, 3, 4)] == [14, 15, 105, 5]
        out = WORD(99)
        assert not fn(2, c.byref(out), None, None)
        assert out.value == 99
        self.check_framed()

    def test_editor_returns_to_lexical_function(self):
        fn = self.export("""resource Job id:word
pub fn caller(mode:word):word
  create := fn(k:word):Job
    first:array<word,2> := [3, 4]
    edit first[0] as n -> score:word?
      next:array<word,2> := [7, 8]
      edit next[1] as value -> delta:word?
        if k == 0 return Job(value)
        yield 1
      yield n + delta
    return Job(score)
  job := create(mode)
  unpack job id
  return id + 10
""", [WORD])
        assert [observe(fn, mode)[0] for mode in (0, 1)] == [18, 14]
        self.check_framed()

    def test_editor_routes_captured_owner(self):
        private = """resource Job id:word
fn relay(take job:Job, key:word) -> result:Job, score:word ! job
  markers:word[5] := [2,3,4,5,6]
  edit markers[key] as n -> held:Job, bonus:word?
    other:word[1] := [9]
    edit other[0] as v?
      with edit job as id
        id = id +% 1
      if key == 0 return move job, v
      if key == 1
        unpack job old
        return Job(old +% 1), v
      if key == 2 fail
      if key == 3 yield fail
    yield move job, n
  return move held, bonus
"""
        caller = """pub fn caller(k:word):word
  current := Job(7)
  match try relay(move current,k)
    ok(result score) =>
      unpack result id
      return id *% 10 +% score
    err(job) =>
      unpack job id
      return id +% 80
"""
        self.source.write_text(private + caller.replace("caller", "original"))
        saved = self.work / "saved.vive"
        subprocess.run([SURFACE, "emit-core-export", self.source, "--entry", "original", "-o", saved], check=True)
        # A new same-file caller needs both logical exits of the private relay.
        for provider in (private, saved.read_text()):
            fn = self.export(provider + caller, [WORD])
            assert [observe(fn, key)[0] for key in range(6)] == [89, 99, 88, 88, 86, 87]
            self.check_framed("sourceProgram")

    def test_editor_returns_loan(self):
        fn = self.export("""fn suffix<T>(edit rows:array<T,2>, text:bytes, cut:word) -> value:bytes@text
  edit rows[0] as row?
    if cut != 0 return text[cut..]
  return text
pub fn caller(text:bytes, cut:word):word
  marker:word[2] := [0, 1]
  value := suffix(edit marker, text, cut)
  return value.len
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 3)(1, 2, 3)
        assert [observe(fn, data, 3, i)[0] for i in (0, 2)] == [3, 1]
        out = WORD(99)
        assert not fn(data, 3, 4, c.byref(out), None, None)
        assert out.value == 99
        self.check_framed()

    def test_indexed_physical_input_and_local_snapshot(self):
        fn = self.export("""proc bump(cell:word,out?:word) ok(=,out) err(=)
  cell = cell +% 1
  out = cell
pub fn caller(n:word) -> saved first second stored:word
  rows:word[1] := ..0
  rows[0] = n
  prior := rows[0]
  let a b:word
  invoke bump(prior,a)?
  invoke bump(rows[0],b)?
  c := bump(edit rows[0])
  return a,b,c,rows[0]
""", [WORD], outputs=4)
        assert observe(fn, 2) == (3, 3, 4, 4)
        self.check_framed("sourceProgram", "sourceResidentEdit")

    def test_partial_group_edits_two_fields_of_one_captured_row(self):
        fn = self.export("""record Price base fee:word derive copy forget
frame Invoice base:word fee:word
fn bump(edit n:word):word
  n +%= 1
  return 1
proc collect(val prior:word, %Invoice, view tick:word)
  base +%= tick
  fee +%= 3 +% prior
  if base == 2 fail
pub fn caller(seed:word) -> accepted amount paid:word
  rows:Price[2] := ..0
  rows[0].base = seed
  index := 0
  place item = rows[index]
  place base = item.base
  place prior = item.base
  index = 1
  if !try invoke collect(.., item.fee, bump(edit base))
    return 0,rows[0].base,rows[0].fee
  return 1,rows[0].base,rows[0].fee
""", [WORD])
        assert observe(fn, 0) == (0, 2, 3)
        assert observe(fn, 3) == (1, 5, 6)
        self.check_framed("sourceProgram")

    def test_imported_layout_does_not_bind_local_editor_inputs(self):
        (self.work / "lib.vive").write_text("""pub frame Pair left:word right:word
pub proc mark<T:integer>(edit cell:T, edit lo:word, view hi:word) ok(=) err(=)
  cell = T(lo)
  lo = lo +% hi
""")
        source = """import "lib.vive" (Pair as G, mark)
pub fn caller(seed:word):word
  left := seed
  right := 1
  rows:word[2] := ..0
  twice := fn()
    invoke mark(edit rows[0], left, right)?
    next := fn(edit cell:word, edit lo:word, hi:word)
      invoke mark(..)?
    invoke next(edit rows[1], left, right)?
  twice()
  return rows[0] *% 100 +% rows[1] *% 10 +% left
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 4)[0] == 456
        self.check_framed("sourceProgram")
        other = """import "lib.vive" (Pair as G, mark)
frame Site counter:word
pub proc caller(%Site) ok(=) err(=)
  left := counter
  right := 1
  rows:word[1] := ..0
  invoke mark(edit rows[0], left, right)?
"""
        self.source.write_text(other)
        self.check_framed("sourceProgram", "sourceResidentEdit")
        for body in (source, other):
            self.source.write_text(body.replace("rows[0], left, right", "rows[0], %G"))
            self.assert_rejected([VIVE, "check", self.source], "unbound frame '%G'")
        self.source.write_text("""import "lib.vive" (Pair as G, mark)
pub proc caller(%G) ok(=) err(=)
  rows:word[1] := ..0
  invoke mark(edit rows[0], %G)?
""")
        self.assert_rejected([VIVE, "check", self.source], "frame mismatch")

    def test_borrowing_an_imported_frame_in_a_local_editor(self):
        lib = """pub frame Pair true:word right:word
  state Input true
pub proc mark(edit item:word,%Pair.Input) ok(=) err(=)
  item = `true`
"""
        source = """import "lib.vive" (Pair as G,mark)
pub proc caller(%G.Input,answer?:word) ok(=,answer) err(=)
  rows:word[1] := ..0
  scope
    right := 1
    visit := fn()
      invoke mark(edit rows[0],%G)?
      guard right == 1
    visit()
  answer = rows[0]
"""
        module = self.work / "lib.vive"
        module.write_text(lib)
        self.source.write_text(source)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("guard right", "guard `true`"))
        self.assert_rejected([VIVE, "check", self.source], "unknown place 'true'")

        # Both names are public, but right is still a vacant position.
        module.write_text(lib.replace("state Input true", "state Input true\n  expose true right"))
        self.source.write_text(source)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("    right := 1\n", "")
                               .replace("      guard right == 1\n", "")
                               .replace("rows[0],%G", "rows[0],`true`,right"))
        self.check_framed("sourceProgram")

    def test_primitive_word_reads_of_an_imported_frame_member(self):
        (self.work / "fees.vive").write_text("""pub frame Fee n:word
  expose n
""")
        source = """import "fees.vive" (Fee)
fn add(val x y:word):word => x +% y
fn bump(edit amount:word):word
  amount +%= 1
  return amount
fn inspect(src:&word):word => word(src)
pub proc caller(%Fee, out?:word) ok(=,out) err(=)
"""
        for rhs in ("3", "1 +% 2"):
            self.source.write_text(source + f"  add(out, n, {rhs})\n")
            self.check_framed("sourceProgram")

        # The procedure of the same name and calls nested in the primitive
        # must still check the actual member against their own parameters.
        for statement, formal in (
            ("out = add(n, 1 +% 2)", "x"),
            ("invoke add(n, 1 +% 2, out)?", "x"),
            ("add(out, n, bump(edit n))", "amount"),
            ("add(out, n, inspect(&n))", "src"),
        ):
            self.source.write_text(source + f"  {statement}\n")
            self.assert_rejected([VIVE, "check", self.source], "S_FRAME_ORIGIN", "Fee.n", f"parameter '{formal}'")

    def test_stored_function_passes_copied_members_by_group(self):
        (self.work / "lib.vive").write_text("""pub frame Pair left:word right:word
  expose left right
pub proc add(view left:word, view right:word, sum?:word) ok(=,sum) err(=)
  sum = left +% right
""")
        self.source.write_text("""import "lib.vive" (Pair as G, add)
interface Read
  fn get(self:&Self) -> n:word
pub proc caller(%G,out?:word) ok(=,out) err(=)
  task:Read := fn
    let sum:word
    invoke add(%G,sum)?
    return sum +% left
  left = 17
  if try invoke Read.get(task,out)
    drop(task)
    return
  drop(task)
  fail
""")
        self.check_framed("sourceProgram")

        # A lexical function still borrows the original imported places.
        self.source.write_text("""import "lib.vive" (Pair as G, add)
pub proc caller(%G,out?:word) ok(=,out) err(=)
  read := fn():word
    let sum:word
    invoke add(left,right,sum)?
    return sum
  out = read()
""")
        self.assert_rejected([VIVE, "check", self.source], "S_FRAME_ORIGIN", "G.left")

    def test_physical_input_reborrows_a_stored_reference(self):
        source = """type Loan<V> = &V
record Row<T> n:T derive copy forget
proc relay<T>(v:Loan<T>, out?:&T@v) ok(=,out:&T@v) err(=)
  out = &v
pub fn caller(n:u8):word
  row := Row(n)
  loan := &row
  other := Row(u8(5))
  second := &other
  item := if n == 17 then relay(loan) else second
  prior := item.n.bits
  row.n = 19
  return prior +% row.n.bits
"""
        fn = self.export(source, [c.c_uint8], outputs=1)
        assert observe(fn, 17) == (36,)
        assert observe(fn, 1) == (24,)
        self.check_framed("sourceProgram")
        early = source.replace("  prior := item.n.bits\n  row.n = 19", "  row.n = 19\n  prior := item.n.bits")
        self.source.write_text(early)
        self.assert_rejected([VIVE, "check", self.source], "live loan")

    def test_shared_method_lends_the_original_frame_member(self):
        fn = self.export("""frame G else:word right:word
  expose else right
proc first(view x y:&word, out?:&word@x) ok(=,out:&word@x) err(=)
  out = &x
interface Peek
  fn get(self:&Self) -> item:&word@self
proc peek(%G, answer?:word) ok(=,answer) err(=)
  using reader:Peek := fn
    if right == 0
      if try invoke first(`else`, right, out)
        return &out
    if true
      `else` := 99
      if try invoke first(%G, out)
        return &out
    fail
  `else` = 10
  using item := reader.get()
  answer = item
pub fn caller(val `else` right:word) -> answer:word
  invoke peek(`else`, right, answer)?
""", [WORD, WORD])
        assert [observe(fn, 42, k)[0] for k in (0, 1)] == [42, 42]
        self.check_framed("sourceProgram")

    def test_resident_handler_reads_and_borrows_the_same_frame_member(self):
        fn = self.export("""record Index row:word derive copy forget
frame Price price:word
fn charge(edit total:word, first local:word, last:&word)
  total = first *% 10000 +% local *% 100 +% word(last)
interface Receipt
  fn read(self:&Self):word
proc collect(edit bill:word, %Price)
  index := Index(0)
  using slip:Receipt := fn
    due:word[1] := ..0
    price := 11
    edit.call(charge,due,index.row,%Price,price,%Price)?
    return due[0]
  bill = Receipt.read(&slip)
pub fn caller(amount:word):word
  bill := 0
  invoke collect(bill,amount)?
  return bill
""", [WORD], outputs=1)
        assert observe(fn, 2) == (21102,)
        self.check_framed("sourceResidentEdit")

    def test_parallel_targets_keep_their_imported_name(self):
        (self.work / "wire.vive").write_text("pub fn extent(n:word):word => n +% 1\n")
        text = """import "wire.vive"
bytefields wire 7 tag:u8@0
pub fn caller(n:word):word !{spawn}
  let a b:word
  invoke parallel wire.extent(wire.extent,a) | wire.extent(n,b)?
  return a +% b
"""
        fn = self.export(text, [WORD], outputs=1)
        assert observe(fn, 3) == (12,)
        self.check_framed("sourceProgram")
    def test_handler_and_group_input_with_the_same_name(self):
        (self.work / "wire.vive").write_text("""pub record Slot width:word derive copy forget
pub fn extent(edit self:Slot, stamp:word)
  self.width = stamp
""")
        text = """import "wire.vive"
bytefields wire 8 tag:u8@0
signature Input extent:word
fn serve(edit box:wire.Slot[1], ..wire:Input)
  edit.call wire.extent box 0 wire.extent ?
pub fn caller(n:word):word
  box:wire.Slot[1] := ..0
  serve(edit box,n)
  return box[0].width
"""
        for source in (text, self.saved(text)):
            fn = self.export(source, [WORD], outputs=1)
            assert observe(fn, 37) == (37,)
            self.check_framed("sourceProgram")
    def test_frame_positions_include_storage_and_signature_groups(self):
        source = """frame G left:word right:word
signature Cost(x y:word)
fn total(a b:word, ..cost:Cost, k:word=6) -> out:word
  return a +% b +% cost.x +% cost.y +% k
fn shift(k a b:word) -> out:word
  return a +% b +% k
proc compute(%G, ..Cost, result?:word) ok(=,result) err(=) !{spawn}
  run := fn(..cost:Cost):word !{spawn}
    k := 11
    invoke total(%G, ..cost, out:z)?
    invoke parallel total(%G, ..cost, .., k:4, out:a) | shift(.., %G, b)?
    return z +% a +% b
  result = run(x, y)
pub fn caller(left right:word, ..cost:Cost) -> result:word !{spawn}
  invoke compute(left, right, cost.x, cost.y, result)?
"""
        fn = self.export(source, [WORD] * 4)
        assert observe(fn, 1, 2, 3, 4)[0] == 44
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("k:4", "b:4"))
        self.assert_rejected([VIVE, "check", self.source], "outside the forwarded range")

    def test_frame_positions_include_vacant_members_of_a_declared_group(self):
        fn = self.export("""frame Pair cost:word receipt:word
  state Pending cost
proc bill(%Pair.Pending, view fee:word, out?:word) ok(%Pair,fee,out) err(=)
  cost += 1
  guard fee > 0
  out = cost + fee
  receipt = fee
pub fn caller(fee:word):word
  price := 4
  if try invoke bill(price, issued, .., out:total)
    return total + issued
  return price
""", [WORD])
        assert [observe(fn, n)[0] for n in (7, 0)] == [19, 5]
        self.check_framed("sourceProgram")

    def test_frame_positions_select_the_types_in_the_stored_receiver(self):
        fn = self.export("""frame Pair left:u8 right:u8
fn sum<T:integer>(a b:T, k:word=6) -> out:T
  return a +% b +% T(k)
fn shift<T:integer>(k:word, a b:T) -> out:T
  return a +% b +% T(k)
interface Get
  fn run(self:&Self):word !{spawn}
record Box n:word derive copy forget
proc compute(%Pair, answer?:word) ok(=,answer) err(=) !{spawn}
  box := Box(5)
  k := 2
  using task:Get := fn
    scope
      left := 19
      invoke sum(%Pair, out:z)?
      invoke parallel sum(%Pair, .., k:1, out:x) | shift(.., %Pair, y)?
      return box.n +% word(z) +% word(x) +% word(y) +% left
  answer = task.run()
pub fn caller(left right:u8) -> answer:word !{spawn}
  invoke compute(left, right, answer)?
""", [c.c_uint8] * 2)
        assert observe(fn, 253, 2)[0] == 30
        self.check_framed("sourceProgram")

    def test_frame_members_snapshot_ordinary_values_in_argument_order(self):
        for statement, expected in (
            ("invoke total(%G, change(edit left), out)?", 4),
            ("invoke total(left, right, change(edit left), out)?", 4),
            ("k := change(edit left)\n  invoke total(%G, k, out)?", 103),
            ("invoke grouped(%G, change(edit left), out)?", 103),
        ):
            fn = self.export(f"""frame G left:word right:word
fn total<T:integer>(a b:T, k:word) -> out:T
  return a +% b +% T(k)
proc grouped(%G, view k:word, out?:word) ok(=,out) err(=)
  out = left +% right +% k
fn change(edit left:word):word
  left = 100
  return 1
proc compute(%G, out?:word) ok(=,out) err(=)
  {statement}
pub fn caller(val left right:word) -> out:word
  invoke compute(left, right, out)?
""", [WORD, WORD])
            assert observe(fn, 1, 2)[0] == expected
            self.check_framed("sourceProgram")

    def test_marker_spans_a_value_and_an_editable_group(self):
        fn = self.export("""frame Rate count:word cost:word
frame Ledger paid:word
fn bump(edit n m:word):word
  n +%= 8
  m +%= 9
  return 1
proc charge(val n:word, %Ledger, view fee:word)
  paid +%= n +% fee
  if n == 0 fail
proc settle(%Rate)
  place saved = count
  place balance = cost
  scope
    count := 7
    cost := 11
    if !try invoke charge(%Rate, bump(edit saved, edit balance))
      balance +%= 100
pub fn caller(seed:word):word
  count := seed
  cost := 0
  invoke settle(count, cost)?
  return cost
""", [WORD], outputs=1)
        assert [observe(fn, n)[0] for n in (0, 2)] == [110, 12]
        self.check_framed("sourceProgram")

    def test_joined_workers_reject_a_state_on_a_frame_operand(self):
        self.source.write_text("""frame Pair left:word right:word
  state live left right
fn first(a b:word):word => a
pub proc caller(%Pair.live) !{spawn}
  invoke parallel first(%Pair.live, x) | first(3, 2, y)?
""")
        self.assert_rejected([VIVE, "check", self.source], "Omit the state suffix")

    def test_joined_workers_read_captured_members_and_edit_local_places(self):
        (self.work / "lib.vive").write_text("""pub frame Pair left:word else:word
  expose left
pub fn step<T:integer>(a b:T, edit count:u8, edit items:mutview<word>):word
  count +%= 1
  items[0] +%= 1
  return word(a) +% word(b) +% items[0]
""")
        fn = self.export("""import "lib.vive" (step)
frame G left:word else:word
interface Apply
  fn run(self:&Self, edit items:mutview<word>):word !{spawn}
proc apply(edit cells:mutview<word>, %G, answer?:word) ok(=,answer) err(=) !{spawn}
  using task:Apply := fn
    scope
      left:u8 := 19
      other:u8 := 0
      invoke parallel step(%G, edit left, edit items[..1], x) | step(%G, edit other, edit items[1..2], y)?
      return x +% y +% word(left) +% word(other)
  left = 90
  answer = task.run(edit cells)
pub fn caller(edit cells:mutview<word>, val left `else`:word) -> answer:word !{spawn}
  invoke apply(cells, left, `else`, answer)?
""", [c.POINTER(WORD), c.c_size_t, WORD, WORD])
        cells = (WORD * 2)(4, 5)
        out = WORD(17)
        assert not fn(cells, 1, 8, 3, c.byref(out), None, None)
        assert (out.value, cells[:]) == (17, [4, 5])
        assert observe(fn, cells, 2, 8, 3)[0] == 2 * (8 + 3) + 5 + 6 + 20 + 1
        assert cells[:] == [5, 6]
        self.check_framed("sourceProgram")

        grouped = """fn sum(a b:word):word => a +% b
pub proc caller(%G, out?:word) ok(=, out) err(=) !{spawn}
  invoke parallel sum(%G, x) | sum(1, 2, y)?
  out = x +% y
"""
        self.source.write_text('import "lib.vive" (Pair as G)\n' + grouped)
        self.assert_rejected([VIVE, "check", self.source], "frame mismatch")
        self.source.write_text("frame G left:word else:word\n" + grouped)
        self.check_framed("sourceProgram")

    def test_imported_editor_types(self):
        for directory, value in (("left", 5), ("right", 9)):
            folder = self.work / directory
            folder.mkdir()
            (folder / "ops.vive").write_text(f"""pub fn pick(key:word):word
  marker:word[1] := [{value}]
  edit marker[0] as n?
    if key == n return n
  return 1
""")
        fn = self.export("""import "left/ops.vive" as a, "right/ops.vive" as b
pub fn caller(key:word):word
  return a.pick(key) + b.pick(key)
""", [WORD])
        assert [observe(fn, key)[0] for key in (0, 5, 9)] == [2, 6, 10]
        self.check_framed()

    def test_projected_capture(self):
        fn = self.export("""mobile record Holder values:word[2]
pub fn caller(start:word) -> result:word
  using box := Holder(..0)
  place box(values), selected = values[start]
  out := 0
  with edit box as ..
    read := fn(i:word) -> n:word
      return selected + i
    change := fn()
      selected += 1
    values[start] = 9
    change()
    out = read(1)
  return out
""", [WORD])
        assert observe(fn, 1)[0] == 11
        self.check_framed()


if __name__ == "__main__":
    unittest.main()
