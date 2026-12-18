"""Logical input order, default arguments, forwarding and loan roles."""
import ctypes as c
import unittest

from caller import BYTE, Caller, NATIVE, VIVE, WORD, observe


class Arguments(Caller):
    def test_physical_equality_reads_both_boolean_value_inputs(self):
        same = self.export("""pub proc caller in val a:bool val b:bool ok = err =
  bool-eq a b ?
  return ok
end
""", [c.c_bool, c.c_bool], outputs=0)
        for value in (False, True):
            self.assertTrue(same(value, value))
            self.assertFalse(same(value, not value))

    def test_earlier_input_survives_recursive_reads(self):
        fn = self.export("""fn peek(n depth:word):word
  if depth == 0
    guard n != 0
    return n +% 1
  return peek(n,depth - 1)
fn combine(x y:word):word => 10 *% x +% y
pub fn caller(n:word):word => combine(n,peek(n,2))
""", [WORD], outputs=1)
        assert observe(fn, 3) == (34,)
        assert not fn(0, c.byref(WORD()))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_earlier_input_survives_a_forwarded_c_value(self):
        self.source.write_text("""extern c fn peek(n:word) -> value:word = sample
fn via(n:word):word => peek(n)
fn combine(x y:word):word => 10 *% x +% y
pub fn caller(n:word):word => combine(n,via(n))
""")
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_scalar_reads_around_explicit_and_captured_edits(self):
        source = """fn step<T:integer>(edit n:T, first:T, middle:word, val last:T):word
  n +%= 1
  guard n != 0
  return word(first) +% middle +% word(last)
fn pair<T:integer>(val n:T):word
  next := fn(old:T):word
    n +%= 1
    return word(old) +% word(n)
  match try step(edit n, n, next(n), n)
    ok(value) => return value +% word(n)
    err => return 1000 +% word(n)
pub fn caller(x:u8):word => pair(x)
"""
        fn = self.export(source, [c.c_uint8])
        assert observe(fn, 5)[0] == 29
        assert observe(fn, 254)[0] == 1000
        assert observe(fn, 255)[0] == 511
        self.check_framed("sourceOwnership", "sourceEvaluation", "selectedExecution")
        loan = source.replace("old:T", "old:&T")
        fn = self.export(loan, [c.c_uint8])
        assert observe(fn, 5)[0] == 29
        self.check_framed()
        self.source.write_text(loan.replace("next(n)", "next(&n)"))
        self.assert_rejected([VIVE, "check", self.source], "'n' has a live read")

    def test_lent_scalar_inputs_keep_the_referent_on_both_exits(self):
        source = """fn stage<T:integer>(p:&T, val k:T, n:T):word
  k +%= 1
  guard n != 0
  return word(p) +% word(n) +% word(k)
fn relay<T:integer>(val m:T):word
  p := &m
  match try stage(&m,m,m)
    ok(value) => return value +% word(p)
    err => return word(p) +% 100
pub fn caller(x:word):word => relay(x)
"""
        for ty, abi, x, expected in (("word", WORD, 5, 21), ("u16", c.c_uint16, 65535, 3 * 65535)):
            fn = self.export(source.replace("x:word", f"x:{ty}"), [abi])
            assert observe(fn, 0)[0] == 100
            assert observe(fn, x)[0] == expected
            self.check_framed("sourceOwnership", "selectedExecution", "renderedWorker", "renderedExport")
        for formal, actual in (("edit", "edit"), ("take", "move")):
            changed = source.replace("val k:T", f"{formal} k:T")
            self.source.write_text(changed.replace("stage(&m,m,m)", f"stage(&m,{actual} m,1)"))
            self.assert_rejected([VIVE, "check", self.source], "'m' has a live read")

    def test_projected_copies_preserve_the_shared_record(self):
        source = """record Item value:word derive copy forget
record Row item:Item derive copy forget
interface Read
  fn get(self:&Self):word
proc revise(val item:Item, result?:word) ok(=,result) err(=)
  item.value +%= 1
  result = item.value
pub fn caller(n:word) -> saved updated current:word
  row := Row(Item(n))
  value := fn => row.item.value
  using reader:Read := fn => value()
  row.item.value = 10
  using shared := &row
  if try invoke revise(shared.item, next)
    return reader.get(), next, shared.item.value
  fail
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 41) == (41, 11, 10)
        self.check_framed()
        self.source.write_text(source.replace("val item:Item", "edit item:Item"))
        self.assert_rejected([VIVE, "check", self.source], "requires a read-only or value parameter")

    def test_captured_record_can_supply_a_child_and_its_array(self):
        fn = self.export("""record Item key:word names:word[2] derive copy forget
record Row item:Item derive copy forget
fn lookup(item:Item, names:word[]):word => names[item.key]
pub fn caller(i:word):word
  row := Row(Item(i,[11,13]))
  read := fn():word => lookup(row.item,row.item.names)
  on fail return 99
  return read()
""", [WORD], outputs=1)
        assert [observe(fn, i)[0] for i in range(3)] == [11, 13, 99]
        self.check_framed("sourceProgram", "sourceOwnership")

    def test_read_only_parent_supplies_scalar_operands(self):
        source = """record Item key:word derive copy forget
record Row item:Item derive copy forget
fn value(x:word):word => x
proc twice(read row:Row, n?:word) ok = n err =
  call value row.item.key n ?
  add n n row.item.key
  return ok
end
pub fn caller(x:word):word
  row := Row(Item(x))
  return twice(row)
"""
        fn = self.export(source, [WORD], outputs=1)
        assert observe(fn, 23)[0] == 46
        self.check_framed("sourceProgram")
        for write in ("clear row.item.key", "set row.item.key 0",
                      "save row.item.key 7", "restore n row.item.key ?"):
            self.source.write_text(source.replace("call value", f"{write}\n  call value"))
            self.assert_rejected([VIVE, "check", self.source], "row.item.key", "is read-only")

    def test_read_only_parent_lends_buffer_for_queries(self):
        fn = self.export("""record Bank rows:buffer<word>
proc peek(read bank:Bank, n?:word) ok = n err =
  locals r:ref<word> size:word
  buffer.len size bank.rows
  buffer.borrow r bank.rows 0 ?
  ref.word n r
  add n n size
  return ok
end
pub fn caller(x:word):word
  using bank := Bank(..0)
  buffer.reserve bank.rows 1 ?
  first := x
  buffer.put bank.rows first ?
  return peek(bank)
""", [WORD], outputs=1)
        assert observe(fn, 23)[0] == 24
        self.check_framed("sourceProgram")

    def test_read_only_parent_lends_owner_for_queries(self):
        fn = self.export("""record Bank rows:owner
proc peek(read bank:Bank, read i:word, n?:word) ok = n err =
  locals size:word
  owner.len size bank.rows
  owner.load n bank.rows i ?
  add n n size
  return ok
end
pub fn caller(i:word):word
  let rows:owner
  owner.from rows 23 ?
  using bank := Bank(move rows)
  return peek(bank, i)
""", [WORD], outputs=1)
        assert observe(fn, 0)[0] == 24
        assert not fn(1, c.byref(WORD()))
        self.check_framed("sourceProgram")

    def test_a_mode_does_not_join_a_primitive_operand_name(self):
        source = """pub fn caller(moveq editq:word) -> a b total:word
  set(a, moveq)
  set(b, editq)
  return a, b, a +% b
"""
        fn = self.export(source, [WORD, WORD])
        assert observe(fn, 7, 2) == (7, 2, 9)
        self.check_framed()
        for mode in ("move", "edit"):
            self.source.write_text(source.replace(mode + "q)", mode + " q)"))
            self.assert_rejected([VIVE, "check", self.source], "procedure signature for 'set'")

    def test_worker_opens_named_fields_and_calls_fn(self):
        fn = self.export("""record Row width height spare:word derive copy forget
signature: row:&Row
fn pack(x y:word):word => x * 10 + y
fn fn(n:word):word => n
pub fn caller(x:word):word
  read := fn(row(width height)):word
    v := fn(pack(width height))
    return v
  input := Row(x, 2, 0)
  return read(&input)
""", [WORD])
        assert observe(fn, 9)[0] == 92

    def test_quoted_worker_and_task(self):
        fn = self.export("""fn `plus-one`(edit n:word)
  n +%= 1
fn `is-one`(n:word)
  guard n == 1
pub fn caller(n:word):word !{spawn}
  left right:word := n
  invoke parallel `plus-one`(edit left) | `plus-one`(edit right)?
  scope
    `if` := spawn `plus-one`(edit right)
    await `if`
  match try `is-one`(left)
    ok => return right
    err => return left +% right
""", [WORD])
        assert observe(fn, 0)[0] == 2
        assert observe(fn, 5)[0] == 13
        self.check_framed("sourceProgram", "sourceTaskObservations")

    def test_quoted_outcome_test(self):
        fn = self.export("""fn `guard-value`(n:word)
  guard n == 4
fn `in`(n:word)
  `guard-value`(n)
pub fn caller(n:word) -> yes no original:word
  yes = 0
  no = 0
  if try `guard-value`(n) then yes = 1
  if !try `in`(n) then no = 1
  return yes, no, n
""", [WORD])
        assert observe(fn, 4) == (1, 0, 4)
        assert observe(fn, 7) == (0, 1, 7)
        self.check_framed("sourceEvaluation")

    def test_instruction_names_survive_new_procedures_and_exports(self):
        provider = self.work / "select.vive"
        provider.write_text("pub fn marker(n:word):word => n\n")
        source = """import "select.vive"
fn set(a b:word):word => b
fn eq(a b:word)
  guard a != b
pub fn caller(n:word) -> written selected seen:word
  written = n
  selected = n
  seen = 0
  set(written, 2)
  `set`(written 3)
  select.nz(selected, n, 9, 4)
  if try eq(written, 2) then seen = 1
  if !try `eq`(written, 2) then seen +%= 2
  return written, selected, seen
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 17) == (2, 9, 3)
        provider.write_text(provider.read_text() + "pub fn nz(x v left right:word):word => x\n")
        fn = self.export(source, [WORD])
        assert observe(fn, 17) == (2, 9, 3)
        assert observe(fn, 0) == (2, 4, 3)
        self.check_framed("sourceEvaluation")
        fn = self.export(source.replace("select.nz(", "select.`nz`("), [WORD])
        assert observe(fn, 17) == (2, 17, 3)
        self.source.write_text(source.replace("fn set(a b:word):word => b", ""))
        self.assert_rejected([VIVE, "check", self.source], "No visible procedure matches 'set'")

    def test_consumed_argument(self):
        fn = self.export("""fn choose(edit key:word, take offered:word) -> id:word ! offered
  if key == 0
    key = 777
    offered = 889
    fail
  guard key != 1
  return key +% offered

fn accept(edit key:word, val initial:word) -> id:word
  return choose(edit key, move initial)

pub fn caller(val n:word) -> saved key result:word
  key = n
  saved = 17
  if !try invoke accept key saved id
    return saved, key, 0
  return saved, key, id
""", [WORD])
        assert observe(fn, 0) == (17, 777, 0)
        assert observe(fn, 1) == (17, 1, 0)
        assert observe(fn, 2) == (17, 2, 19)
        self.check_framed()

    def test_recursive_variant_result(self):
        fn = self.export("""variant Sum = Total value:word | Empty derive copy forget
fn descend(val n:word):Sum
  if n == 0
    return Sum.Empty()
  match descend(n - 1)
    Empty => return Sum.Total(n)
    Total(v) => return Sum.Total(v + n)

pub fn caller(val x:word):word
  match descend(x)
    Empty => return 0
    Total(v) => return v
""", [WORD], outputs=1)
        assert observe(fn, 5) == (15,)

    def test_return_taken_owner(self):
        fn = self.export("""resource Packet id:word
fn process(take msg:Packet) -> msg ! msg
  msg.id +%= 1
  if msg.id == 1 fail move msg
  return move msg
pub fn caller(n:word) -> sent accepted result:word
  current:Packet := Packet(n)
  if try invoke process(move current)
    accepted = 1
  else
    accepted = 0
  unpack current result
  return n, accepted, result
""", [WORD])
        assert observe(fn, 0) == (0, 0, 1)
        assert observe(fn, 17) == (17, 1, 18)
        self.check_framed()

    def test_repeated_record_reads_and_values_across_a_later_edit(self):
        fn = self.export("""record Row x:word derive copy forget
fn revise(edit r:Row):word
  r.x = 9
  return 1
fn values(val before:Row, a b:Row, tick:word) -> old left right:word
  return before.x + tick, a.x, b.x
pub fn caller(n:word) -> old left right:word
  r := Row(n)
  return values(r, r, r, revise(edit r))
""", [WORD])
        assert observe(fn, 2) == (3, 2, 2)
        self.check_framed()
        self.source.write_text("""record Row x:word derive copy forget
fn revise(edit a b:Row):word
  a.x = 1
  return b.x
pub fn caller():word
  r := Row(7)
  return revise(edit r, edit r)
""")
        self.assert_rejected([VIVE, "check", self.source], "duplicate slot")

    def test_host_accessor_and_record_field_in_the_same_call(self):
        self.source.write_text("""pub host Cell value:word
pub host Root child:Cell
type Borrowed = Root
pub record Row value:word derive copy forget
fn add(value b:word):word => value +% b
pub fn caller(h:Borrowed, r:Row) -> direct forwarded:word
  return add(h.child.value, r.value), add(..h.child, b:r.value)
""")
        self.check_framed("sourceProgram")

    def test_forwarded_record_field_is_read_before_later_argument_edits(self):
        fn = self.export("""record Row x:word derive copy forget
type Inner = Row
record Box inner:Inner derive copy forget
fn revise(edit r:Box):word
  r.inner.x = 9
  return 1
fn values(val before:Row, inner b:Row, tick:word) -> old left right:word
  return before.x + tick, inner.x, b.x
pub fn caller(n:word) -> old left right:word
  r := Box(Row(n))
  return values(r.inner, ..r, b: r.inner, tick: revise(edit r))
""", [WORD])
        assert observe(fn, 2) == (3, 2, 2)
        self.check_framed("sourceContract", "sourceProgram")

    def test_value_and_edit_of_same_field(self):
        source = """record Row x:word derive copy forget
record Box inner:Row derive copy forget
fn revise(a:Row, edit b:Row):word
  b.x +%= 1
  return a.x
pub fn caller(n:word) -> direct framed current:word
  r := Box(Row(n))
  place item = r.inner
  direct = revise(r.inner, edit r.inner)
  invoke revise(item, edit r.inner, framed)?
  current = item.x
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 2) == (2, 3, 4)
        self.check_framed()
        self.source.write_text(source.replace("copy forget", "forget"))
        self.assert_rejected([VIVE, "check", self.source], "does not permit copying")

    def test_stored_window_keeps_its_origin_and_bank(self):
        source = """record Tag value:word derive forget
opaque record Row anchored bytes at:word data:bytes tag:Tag
proc look(read v:bytes, offset:word, read tag:Tag, n?:word) ok = n err =
  bytes.read n v offset u16be ?
  add n n tag.value
  return ok
end
proc pick(read src:bytes, read row:Row@src, n?:word) ok = n err =
  locals size:word
  bytes.len size row.data
  call look row.data row.at row.tag n ?
  add n n size
  return ok
end
pub fn caller(i:word):word
  src := b"abcd"
  row:Row@src := Row(i,src[1..],Tag(9))
  using row
  on fail return 99
  return pick(src,row)
"""
        fn = self.export(source, [WORD], outputs=1)
        assert [observe(fn, i)[0] for i in range(3)] == [0x6263 + 12, 0x6364 + 12, 99]
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("bytes.read n v offset u16be ?", "save v 7\n  restore n v ?"))
        self.assert_rejected([VIVE, "check", self.source], "edit row")

    def test_a_read_only_callee_cannot_change_a_record_stack(self):
        for op in ("save item 7", "restore v item ?"):
            self.source.write_text(f"""record Item key:word derive copy forget
record Row item:Item derive copy forget
proc cache(read item:Item) ok = err =
  locals v:word
  {op}
  return ok
end
proc inspect(read row:Row) ok = err =
  call cache row.item ?
  return ok
end
""")
            self.assert_rejected([VIVE, "check", self.source], "input 'item' requires edit")

    def test_a_reference_to_a_field_value_keeps_the_earlier_snapshot(self):
        source = """record Row x:word derive copy forget
record Box inner:Row derive copy forget
type Reader = &Row
fn revise(edit r:Box):word
  r.inner.x = 9
  return 1
fn last(a b:Row):word => b.x
fn inspect(box:&Box):word => last(box.inner,box.inner)
fn compare(first:Reader, current:Row, tick:word) -> old now ran:word
  return first.x, inspect(Box(current)), tick
pub fn caller(n:word) -> old now ran:word
  r := Box(Row(n))
  return compare(r.inner,r.inner,revise(edit r))
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 2) == (2, 2, 1)
        self.check_framed("sourceContract", "sourceProgram")
        self.source.write_text(source.replace("compare(r.inner,", "compare(&r.inner,"))
        self.assert_rejected([VIVE, "check", self.source], "live read")

    def test_forwarded_reads_agree_in_generic_and_concrete_calls(self):
        fn = self.export("""record Row n:word derive copy forget
type Sample<T> = T
record Box<T> item:Sample<T> derive copy forget
fn replace<T>(edit box:Box<T>, next:T):word
  box.item = next
  return 1
fn first<T>(item:T, tick:word) => item
fn relay<T>(edit box:Box<T>, next:T) -> saved:T
  return first(..box, tick:replace(edit box,next))
pub fn caller(seed:word) -> earlier saved current:word
  box := Box(Row(seed))
  a := relay(edit box, Row(6))
  saved = box.item.n
  b := first(..box, tick:replace(edit box,Row(9)))
  return a.n, saved, b.n
""", [WORD])
        assert observe(fn, 2) == (2, 6, 6)
        self.check_framed("sourceContract", "sourceProgram")

    def test_read_and_transfer_of_the_same_slot(self):
        fn = self.export("""record Row field:word derive copy
fn first<T>(old:T, take item:T):T
  drop item
  return old
fn relay<T>(take v:T):T => first(v, move v)
pub fn caller(n:word) -> direct generic:word
  k := n
  row := Row(n)
  a := first(k, move k)
  using b := relay(move row)
  return a, b.field
""", [WORD], outputs=2)
        assert observe(fn, 3) == (3, 3)
        self.check_framed("sourceOwnership", "sourceEvaluation")

    def test_only_overlapping_edits_require_copying_a_field(self):
        source = """record Row x:word derive forget
record Box<T> row:T other:word[1] derive forget
proc bump(x:word, out?:word) ok = out err =
  add x x 1
  set out x
  return ok
end
fn query<T>(row:T, count:word):word => count
fn step<T>(edit box:Box<T>):word => query(box.row, bump(edit box.other[0]))
pub fn caller(n:word) -> detached updated kept:word
  box := Box(Row(n),[n])
  first := query(box.row, bump(box.row.x))
  second := step(edit box)
  guard box.other[0] == second
  return first, second, box.row.x
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (4, 4, 3)
        self.check_framed()
        self.source.write_text(source.replace("bump(box.row.x)", "bump(edit box.row.x)"))
        self.assert_rejected([VIVE, "check", self.source], "does not permit copying")

    def test_copy_only_snapshot_lends_through_success_and_unwinds_on_refusal(self):
        fn = self.export("""record Row number:word derive copy
fn advance(edit r:Row):word
  r.number +%= 1
  guard r.number != 0
  return r.number
fn keep(r:&Row, t:word):&word@r
  guard t < 5
  return &r.number
pub fn caller(n:word) -> previous current:word
  using r := Row(n)
  on fail return 90, r.number
  saved := keep(r, advance(edit r))
  dup previous saved
  current = r.number
""", [WORD], outputs=2)
        assert observe(fn, 3) == (3, 4)
        assert observe(fn, 4) == (90, 5)
        assert observe(fn, 2**64 - 1) == (90, 0)
        self.check_framed()

    def test_repeated_generic_inputs_require_copy_and_forget(self):
        fn = self.export("""record Box<T> value:T derive copy forget
fn second<T>(a b:T) => b
fn relay<T>(x:T) => second(x,x)
fn boxed<T>(x:Box<T>) => second(x,x)
pub fn caller(n:word) -> a b c:word
  row := Box(n)
  left := relay(row)
  right := boxed(row)
  array:word[2] := [n,3]
  copied := second(array,array)
  return left.value, right.value, copied[1]
""", [WORD])
        assert observe(fn, 91) == (91, 91, 3)
        self.check_framed("sourceContract", "sourceProgram")
        self.source.write_text("""import std.vector as v
fn count<T>(a b:T):word => 1
fn relay<T>(a:T):word => count(a,a)
pub fn caller():word
  using items := v.init<word>(2)
  return relay(items)
""")
        self.assert_rejected([VIVE, "check", self.source], "requires explicit transfer or disposal")

    def test_scalar_value_and_edit_in_a_physical_result_call(self):
        fn = self.export("""proc swap<T>(a b:T, tag?:word) ok = tag err =
  locals tmp:T
  move a tmp
  move b a
  move tmp b
  set tag 17
  return ok
end
fn relay<T>(edit a b:T):word => swap(a, edit b)
fn first<T:integer>(a b:T) -> r:T
  r = a
fn zero(edit x:u32):u32
  x = 0
  return x
pub fn caller(n:word) -> saved original edited:word
  x := u32(n)
  before := first(u32(x), zero(edit x))
  y:u32 := 7
  tag := swap(x, edit y)
  y = 5
  invoke swap(u32(x), y, seen)?
  y = 9
  tag = relay(edit x, edit y)
  middle := word(x)
  y = 11
  tag = swap(edit x, edit y)
  return word(before), middle, word(x)
""", [WORD])
        assert observe(fn, 3) == (3, 0, 11)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_physical_call_returns_its_private_copy_only_on_success(self):
        fn = self.export("""record Row n:word derive copy
proc finish<T>(item:T) ok - err -
  drop item
  return ok
end
proc probe<T>(item:T, stage:word, tag?:word) ok = tag err stage
  eq stage 0 else refused
  set tag 17
  return ok
refused:
  drop item
  return err
end
pub fn caller(n:word) -> tag original:word
  invoke finish(Row(n))?
  using row := Row(n)
  if try probe(row, n) then return 17, row.n
  return 31, row.n
""", [WORD], outputs=2)
        assert observe(fn, 0) == (17, 0)
        assert observe(fn, 5) == (31, 5)
        self.check_framed()

    def test_copy_only_value_across_disjoint_edit(self):
        fn = self.export("""record Row value:word derive copy
fn step(edit n:word):word
  n +%= 1
  return n
fn first(val row:Row, x:word):word
  unpack row saved
  return saved
pub fn caller(val n:word) -> saved original edited:word
  r := Row(n)
  result := first(r, step(edit n))
  unpack r cost
  return result, cost, n
""", [WORD])
        assert observe(fn, 5) == (5, 5, 6)
        self.check_framed()

    def test_private_copy_and_computed_transfer(self):
        fn = self.export("""record Row value:word derive copy
fn advance(edit row:Row):word
  row.value +%= 1
  guard row.value != 0
  return row.value
fn consume(val first:Row, take second:Row, width:word):word
  unpack first saved
  unpack second offset
  guard width < 4
  return saved +% offset
pub fn caller(n:word) -> accepted sum current:word
  using p := Row(n)
  on fail return 0, 0, p.value
  if try invoke consume(p, Row(10), advance(edit p), v)
    w := consume(p, Row(20), advance(edit p))
    return 2, v +% w, p.value
  return 1, 0, p.value
""", [WORD])
        assert observe(fn, 1) == (2, 33, 3)
        assert observe(fn, 2) == (0, 0, 4)
        assert observe(fn, 3) == (1, 0, 4)
        assert observe(fn, 2**64 - 1) == (0, 0, 0)
        self.check_framed()

    def test_edit_width_constrains_a_read_only_frame_input(self):
        source = """fn add<T:integer>(edit total:T, amount:T):T
  total = total +% amount
  return total
pub fn caller(n:u8) -> updated copied:word
  total:u16 := 250
  let result:u16
  invoke add(edit total, n, result)?
  return total, result
"""
        fn = self.export(source, [c.c_uint8], outputs=2)
        assert observe(fn, 255) == (505, 505)
        self.check_framed("sourceProgram")

        self.source.write_text(source.replace("total:u16", "total:u8").replace("n:u8", "n:u16"))
        self.assert_rejected([VIVE, "check", self.source], "u8", "u16")

    def test_widened_frame(self):
        fn = self.export("""places: word
record Row repr C tag:u8 derive copy forget
fn advance(edit n:u8) -> previous
  previous = n
  n +%= 1
fn price(current previous) -> value ! expired
  if current == 0 fail previous
  return previous *% 256 +% current
pub fn caller(seed:u8) -> accepted value last
  row := Row(seed)
  if try invoke price(row.tag,
    advance(edit row.tag), total, reason)
    return 1 total row.tag
  return 0 reason row.tag
""", [c.c_uint8])
        assert observe(fn, 7) == (1, 1799, 8)
        assert observe(fn, 0) == (0, 0, 1)
        assert observe(fn, 255) == (1, 65535, 0)
        self.check_framed()

    def test_computed_frame(self):
        fn = self.export("""places: word
fn next(edit n) -> old
  old = n
  n +%= 1
fn collect(edit hits, before, live, after, item:u8, flag:bool) -> value ! bad
  hits +%= 1
  if !flag fail 7
  return before +% live +% after +% word(item)
pub fn caller seed delta -> hits count result
  hits = 0
  count = seed
  on fail return hits count 99
  if try invoke collect(edit hits, count +% 0, count, next(edit count) + delta, u8(3), seed != 0, value, bad)
    return hits count value
  return hits count bad
""", [WORD, WORD])
        # Both operands capture count. Overflow happens after next edits
        # count and before collect can increment hits.
        assert observe(fn, 3, 2) == (1, 4, 14)
        assert observe(fn, 0, 2) == (1, 1, 7)
        assert observe(fn, 2**64 - 1, 1) == (0, 0, 99)
        self.check_framed()
        fn = self.export("""places: word
record Row repr C code amount:word derive copy forget

fn quote(row:&Row, edit i) -> price
  i +%= 1
  guard row.code != 0
  return row.amount

pub fn caller n -> price i branch
  prices:Row[2] := .(Row(1 41), Row(0 17))
  i = n
  on fail return 0 i 2
  if try invoke quote &prices[i] ..
    return price i 1
  return 0 i 0
""", [WORD])
        assert observe(fn, 0) == (41, 1, 1)
        assert observe(fn, 1) == (0, 2, 0)
        assert observe(fn, 2) == (0, 2, 2)
        self.check_framed()

    def test_default_inputs(self):
        fn = self.export("""places: word
type Scalar<T> = T
type Byte = Scalar<u8>
record Values repr C detail:word derive copy forget

fn sample(flag:Scalar<bool>, x:Scalar<f32>):word
  guard flag
  return x.bits

fn record_value(input, detail=0):word
  return input +% detail

methods offset
fn offset(x, delta:i16=-1, high:Byte=0xff, low:Byte=0xff):word
  return x +% (delta.bits & 255) +% word(high) +% word(low)

pub fn caller(input) -> a b c
  guard sample(input == 2, -0.5) == 0xbf000000
  detail := 9
  values := Values(7)
  first := record_value(input) +% record_value(..) +% record_value(input, ..values)
  second := offset(3)
  last := input.offset(-2, 0)
  return first second last
""", [WORD])
        assert observe(fn, 2) == (13, 768, 511)
        self.check_framed()

    def test_default_cannot_make_an_earlier_input_optional(self):
        for inputs in ("object mode=1", "object mode:word=1"):
            self.source.write_text(f"places: word\nfn choose({inputs}):word => object +% mode\n")
            self.assert_rejected([VIVE, "check", self.source], "an input default needs one name")

    def test_named_call_inputs(self):
        source = """places: word
arithmetic wrapping
fn next(edit n):word
  n += 1
  return n
fn price(seed, fee=7, scale=2):word
  return seed * 100 + fee * 10 + scale
pub fn caller(val seed) -> plain forwarded visits
  fee := seed
  plain = price(seed, scale: next(n: edit seed))
  forwarded = price(.., scale: seed)
  visits = seed
"""
        fn = self.export(source, [WORD])
        self.check_framed()
        assert observe(fn, 3) == (374, 474, 4)
        rejected = self.work / "missing.vive"
        rejected.write_text(source.replace("price(seed, scale:", "price(scale:"))
        self.assert_rejected([VIVE, "check", rejected], "missing required input 'seed'")

    def test_forwarded_defaults(self):
        (self.work / "rates.vive").write_text("""places: word
arithmetic wrapping
pub fn price(x, delta:i16=-1, fee=7):word
  return 100 * x + (delta.bits & 255) + fee
pub fn bound(x, size=7) -> left right
  return x size
""")
        fn = self.export("""import "rates.vive" (price, bound)
places: word
arithmetic wrapping
methods price
record Adjustment repr C delta:i16 derive copy forget
fn next edit x -> current
  x += 1
  current = x

pub fn caller seed -> a b c
  x := seed
  first := price(.., next(edit x))
  adjustment := Adjustment(2)
  second := x.price(..adjustment, fee: 5)
  invoke bound(..)?
  return first second, left + right
""", [WORD])
        assert observe(fn, 3) == (559, 407, 11)
        self.check_framed()

        fn = self.export("""import "rates.vive" (price)
places: word
signature Input x
pub fn caller ..p:Input -> positional scoped custom
  a := price(p.x)
  b := price(..p)
  c := price(..p fee: 5)
  return a b c
""", [WORD])
        assert observe(fn, 3) == (562, 562, 560)
        self.check_framed()

        fn = self.export("""record Input x:word derive copy forget
record Quote x:word fee:word=7 derive copy forget
fn charge(x:word, fee:word=7):word => x +% fee
pub fn caller(x:word) -> local projected override:word
  let fee:word
  row := Input(x)
  quote := Quote(..row)
  local = charge(..)
  projected = charge(..row)
  fee = 4
  override = charge(..quote, fee: fee)
""", [WORD])
        assert observe(fn, 10) == (17, 17, 14)
        self.check_framed()

        bad = self.work / "bad.vive"
        for body, reason in [
            ("(x):word\n  row := Bad(x, Box(x))\n  return cost(..row)", "expected word, found Box"),
            ("..p:Fee => cost(..p)", "has no member 'x'"),
            ("..p:Inputs => cost(..p fees: 1)", "outside the forwarded range"),
            ("..p:Invalid => cost(..p)", "expected word, found Box"),
            ("fee => cost(..)", "no visible place 'x'"),
        ]:
            bad.write_text("""places: word
arithmetic wrapping
record Box repr C x derive copy forget
record Bad repr C x:word fee:Box derive copy forget
signature Inputs x
signature Fee fee
signature Invalid x, fee:Box
fn cost(x, fee=7) => x + fee
pub fn caller """ + body + "\n")
            self.assert_rejected([VIVE, "check", bad], reason)

    def test_alias_order(self):
        fn = self.export("""type Count = word
type Ready = bool

fn enabled(flag:word):Ready => flag != 0

fn bump(edit n:Count, edit ready:Ready):word
  n = 8
  ready = !ready
  return n

fn combine(n:Count, ok:Ready, delta:word):word
  guard ok
  return n + delta

pub fn caller(flag:word) -> result current changed:word
  n:Count := enabled(flag)
  ready:Ready := flag != 0
  on fail return 0 n ready
  part := combine(n, ready, bump(edit n ready))
  return part n ready
""", [WORD])
        assert observe(fn, 1) == (9, 8, 0)
        assert observe(fn, 0) == (0, 8, 1)
        self.check_framed()

    def test_computed_literal_context(self):
        source = """type Id<T> = T
fn first<T>(a b:Id<T>) -> value:T => a
fn last<T>(a b:Id<T>) -> value:T => b
fn next(edit seen:word, n:word) -> item:u16
  seen++
  return u16(n)
pub fn caller(n:word) -> seen total fraction:word
  seen = 0
  on fail return seen 11 12
  item := last(a: 9, b: next(edit seen, n))
  row := [first(1.5, f32(2)), 2.5]
  return seen, word(item +% 1), row[0].bits
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 65535) == (1, 0, 0x3fc00000)
        assert observe(fn, 65536) == (1, 11, 12)
        self.check_framed()

        bad = self.work / "bad.vive"
        bad.write_text(source.replace("a: 9,", "a: 65536,"))
        self.assert_rejected([VIVE, "check", bad], "outside u16")

    def test_a_float_bound_leaves_the_precision_open(self):
        source = """type Echo<T> = T
fn same<F:float>(v:F):Echo<F> => v
pub fn caller() -> wide narrow:word
  a := [same(16777217.0), same(1)]
  b := [same(16777217), f32(1)]
  return a[0].bits, b[0].bits
"""
        fn = self.export(source, [], outputs=2)
        assert observe(fn) == (0x4170000010000000, 0x4b800000)
        self.check_framed("sourceProgram")
        for ty in ("F", "Echo<F>"):
            self.source.write_text(source.replace("16777217.0", "16777217").replace(":Echo<F>", ":" + ty))
            self.assert_rejected([VIVE, "check", self.source])

    def test_unrelated_fields_leave_the_result_precision_open(self):
        fn = self.export("""record Tag<A,B> amount:A side:B derive copy forget
type Amount<T> = T
fn sample<F:float,B>(row:Tag<F,B>):Amount<F> => row.amount
fn pack<F:float>(n:word):Tag<F,bool> => Tag(F(n),true)
fn raw<A,B>(row:Tag<A,B>):A => row.amount
fn integral(row:Tag<word,f64>):word => 7
bind raw<word,f64> integral
fn echo<T>(x:T):T => x
pub fn caller() -> whole sum held field item bill packed:word
  wide:Tag<f64,bool> := Tag(18014399583223809.0,true)
  a := f32(echo(sample(Tag(18014399583223809,true))))
  b := f32(raw(.(18014399583223809.0,true)) + 0.0)
  c := f32(sample(wide))
  d := f32(echo(Tag(18014399583223809.0,true)).amount)
  e := f32(echo([18014399583223809.0])[0])
  f := f32(raw(Tag(9,37.5)))
  g := f32(raw(pack(18014399583223809)))
  return a.bits, b.bits, c.bits, d.bits, e.bits, f.bits, g.bits
""", [], outputs=7)
        direct, stored = 0x5a800001, 0x5a800000
        assert observe(fn) == (direct, direct, stored, stored, stored, 0x40e00000, direct)
        self.check_framed("sourceProgram")

    def test_nested_call_uses_the_callers_float_precision(self):
        fn = self.export("""type Sample<T> = T
fn second<A:float>(x y:A):A => y
fn sample<F:float>(x:Sample<F>):F
  y := second(x, 1.000000059604644775390626)
  return y
fn signed_zero<F:float>():F => second(1, -0)
pub fn caller() -> narrow wide sign:word
  return sample<f32>(0).bits, sample<f64>(0).bits, signed_zero<f32>().bits
""", [])
        assert observe(fn) == (0x3f800001, 0x3ff0000010000000, 0x80000000)
        self.check_framed()

    def test_computed_peers_set_decimal_precision(self):
        fn = self.export("""record Pair<T> a b:T derive copy forget
fn same<T>(x:T):T => x
fn first<T:float>(a b:T):T => a
fn sample<F:float>(x:F) -> cell field rounded:word
  grid := [[static(16777216 + 1 - 16777216), 2.5], [x + x, sqrt(x)]]
  pair := Pair(sqrt(x), if x == 1 then 1.000000059604644775390626 else -0.0)
  value := first(first(16777216.0 + 1.0 - 16777216.0, sqrt(x)), same(x: 1))
  return grid[0][0].bits, pair.b.bits, value.bits
pub fn caller(n:word) -> cell field rounded:word
  if n == 0
    defaults := [0, 2.5]
    return sample(defaults[0])
  return sample(f32(n))
""", [WORD])
        assert observe(fn, 1) == (0, 0x3f800001, 0)
        assert observe(fn, 0) == (0x3ff0000000000000, 0x8000000000000000, 0x3ff0000000000000)
        self.check_framed()

    def test_nested_inputs_constrain_only_shared_parameters(self):
        fn = self.export("""fn mark<U,T>(n:U tick:word=3 x:T):T => x
fn first<T>(a b:T):T => a
fn next(edit n:word):word
  n++
  return n
pub fn caller() -> item cell fill:word
  count := 0
  x := first(mark<word>(next(edit count), x: 1.000000059604644775390626), sqrt(f32(1)))
  row := [mark(.., n: count, x: -32768), i16(3)]
  z := first(mark(..1), f32(2))
  guard count == 1
  return x.bits, word(row[0] -% 1), z.bits
""", [])
        assert observe(fn) == (0x3f800001, 32767, 0x3f800000)
        self.check_framed()

    def test_physical_and_taken_inputs_fix_the_call_width(self):
        fn = self.export("""method fee<T>(x:T y:T out?:T) ok = out err =
fn flag(x y:bool):bool => x
fn small(x y:u16):u16 => 7
fn large(x y:word):word => 37
bind fee<bool> flag
bind fee<u16> small
bind fee<word> large
fn next<T:integer>(take x:T):T => x +% 1
fn same(x:u8):u8 => x
fn flip(edit x:bool):bool
  x = !x
  return x
pub fn caller(on:bool p:u8) -> enabled price result:word
  held := on
  saved := fee(&held, flip(edit held))
  bit := &saved
  return fee(bit,bit), fee(same(p), u16(p)), next(same(p))
""", [c.c_bool, c.c_uint8])
        assert observe(fn, False, 255) == (0, 7, 0)
        assert observe(fn, True, 1) == (1, 7, 2)
        self.check_framed("sourceProgram")

        self.source.write_text(self.source.read_text().replace(
            "saved := fee(&held, flip(edit held))", "invoke fee(&held, flip(edit held), saved)?"))
        self.assert_rejected([VIVE, "check", self.source], "ref<bool>")

    def test_forwarded_type_arguments_follow_the_selected_fields(self):
        fn = self.export("""type Mark<T> = T
type Other<T> = Mark<T>
signature Input(key:Other<u8>)
record Keys<A,B> key:A spare:B derive copy forget
fn pick<T>(key:Mark<T>, x:T):T => x
fn both<T>(flag:bool, key spare:Mark<T>, x:T):T => x
methods both
pub fn caller(..raw:Input) -> wide projected narrow:word
  n:u8 := raw.key
  key:Mark<word> := n
  tags := Keys(key,raw.key)
  flag := n != 0
  a := pick(.., 255) +% n
  b := flag.both(..tags, x:255) +% n
  c := pick(..raw, x:255) +% n
  guard c == pick(..tags, key:raw.key, x:255) +% n
  return a,b,c
""", [c.c_uint8])
        assert observe(fn, 7) == (262, 262, 6)
        assert observe(fn, 255) == (510, 510, 254)
        self.check_framed("sourceProgram")

    def test_nested_group_overrides_set_context(self):
        fn = self.export("""signature Clock(tick:word)
signature Byte(value:u8)
fn pick<T>(..clock:Clock, value:T):T => value
fn keep<T>(value:T):T => value
pub fn caller(..clock:Clock, ..cell:Byte) -> read wrapped fraction:word
  row := [pick(..clock, ..cell), 1]
  filled := [keep(.., value: 65535), u16(3)]
  samples := [pick(..clock, ..cell, value: 1.000000059604644775390626), sqrt(f32(1))]
  return word(row[0] +% 1), word(filled[0] +% 1), samples[0].bits
""", [WORD, c.c_uint8])
        assert observe(fn, 10, 255) == (0, 0, 0x3f800001)
        self.check_framed()

    def test_nested_input_width_is_independent_of_order(self):
        source = """type Choice<V> = V
fn pick<K,V>(tag:K value:V):Choice<V> => value
fn first<T>(a b:T):T => a
pub fn caller(high:u16) -> inferred explicit fraction:word
  row := [first(u8(255), high), 0]
  value := first(first<u16>(u16(255), u8(7)), 0)
  lo := first(first(u8(255), u16(7)), 0)
  hi := first(first(u16(65535), u8(7)), 0)
  sample := first(pick(high, 1), f32(2))
  guard lo +% 1 == 256 && hi +% 1 == 0
  return word(row[0] +% 1), word(value +% 1), sample.bits
"""
        fn = self.export(source, [c.c_uint16])
        assert observe(fn, 7) == (256, 256, 0x3f800000)
        self.check_framed()

    def test_arithmetic_keeps_independent_worker_inputs_separate(self):
        header = """type Pick<T> = T
record Item<A,B> cost:A tag:B derive copy forget
fn price<A,B>(p:Item<A,B>):Pick<A> => p.cost
fn spend<T:integer>(xs:T[], fee:T):word => (xs[0] +% fee).bits
pub fn caller(tag:u16):word
"""
        fn = self.export(header + """  row := [price(Item(255,tag)) +% 2,u8(255)]
  guard row[0] +% row[1] == 0
  return spend(if tag == 0 then [.(1)] else [2,3],u8(255))
""", [c.c_uint16], outputs=1)
        assert observe(fn, 0) == (0,)
        assert observe(fn, 1) == (1,)
        self.check_framed("sourceProgram")
        for value in ("[price(Item(255,tag)) +% 2,.(255)][0].bits",
                      "[-price(Item(0,tag)),.(255)][0].bits",
                      "spend(if tag == 0 then [.(1)] else [2,3],255)"):
            self.source.write_text(header + f"  return {value}\n")
            self.assert_rejected([VIVE, "check", self.source], ".(...) needs")

    def test_negative_literal_sets_the_default_integer_type(self):
        fn = self.export("""record Pair<T> a b:T derive copy forget
fn same<T>(x:T):T => x
fn last<T>(a b:T):T => b
pub fn caller(n:word) -> picked cell fraction:word
  value := last(same(2), same(-1))
  rows := [[1, 2], [if n == 0 then -2 else 3, 4]]
  pair := Pair(same(-3), 0.5)
  return value.bits, rows[1][0].bits, pair.a.bits
""", [WORD])
        assert observe(fn, 0) == (2**64 - 1, 2**64 - 2, 0xc008000000000000)
        assert observe(fn, 1) == (2**64 - 1, 3, 0xc008000000000000)
        self.check_framed()

    def test_formal_supplies_the_family_of_a_single_constructor(self):
        fn = self.export("""record Pair<A,B> left:A right:B derive copy forget
method fee<A,B>(row:Pair<A,B> out?:word) ok = out err =
fn amount(p:Pair<u8,u16>):word => word(p.left +% 1) +% word(p.right +% 1)
bind fee<u8,u16> amount
fn first<T>(row:T[1]):T => row[0]
fn pass<T>(v:T):T => v
variant Payment<T> = Cash | Card key:T derive copy forget
fn kind<T>(p:Payment<T>):word => p.tag
fn cents<T>(p:Pair<u8,T>):word => p.left
pub fn caller(x:u8 y:u16):word
  n := first(.(x))
  price := fee(pass(.(n,y)))
  tag := kind(Card(y))
  extra := cents(Pair(255 +% 1,y))
  return price +% tag +% extra
""", [c.c_uint8, c.c_uint16], outputs=1)
        assert observe(fn, 255, 255) == (257,)
        self.check_framed("sourceProgram")

        self.source.write_text(self.source.read_text() + "fn Card<T>(id:T):Payment<T> => .Cash()\n")
        self.assert_rejected([VIVE, "check", self.source], "ambiguous 'Card'")

    def test_computed_constructor_context(self):
        fn = self.export("""record Cell repr C value:u16 derive copy forget
record Pair<T> repr C a b:T derive copy forget
fn first<T>(a b:T) -> v:T => a
fn next(edit seen:word, n:word) -> c:Cell
  seen++
  return Cell(u16(n))
pub fn caller(n:word) -> seen total last:word
  seen = 0
  on fail return seen 11 12
  cells := [.(u16(n)), next(edit seen, n)]
  pair := Pair(next(edit seen, n), .(4))
  top := first(a: .(9), b: next(edit seen, n))
  grid := [[1 2], [cells[0].value pair.b.value]]
  return seen, word(grid[1][0] +% grid[0][1]), word(top.value +% grid[1][1])
""", [WORD])
        assert observe(fn, 65535) == (3, 1, 13)
        assert observe(fn, 65536) == (0, 11, 12)
        self.check_framed()

    def test_generic_result_width(self):
        fn = self.export("""fn second<T>(a b:T) -> value:T => b
pub fn caller(n:word) -> narrow wide original:word
  item := u16(n)
  u := second(9, item) +% 1
  w:word := second(9, item) +% 1
  return word(u +% 1), w +% 1, word(item)
""", [WORD])
        assert observe(fn, 65534) == (0, 65536, 65534)
        assert observe(fn, 65535) == (1, 1, 65535)

    def test_indexed_receiver_arguments(self):
        fn = self.export("""record Pair<A,B> repr C left:A right:B derive copy forget
methods first
fn first<A,B>(left:A, right:B):A => left
pub fn caller(word:word):word
  row:u16[2] := .(13,u16(word))
  item:u16[2] := row.first<u16[2],word>(word)
  return sizeof<Pair<word[2],u8>>() +% word(item[1])
""", [WORD])
        assert observe(fn, 17)[0] == 41
        self.check_framed()

    def test_generic_dimensions(self):
        fn = self.export("""codes Width columns mask:u8
  First 2
  Last 7
table cutoff word
  9
record Sample repr C value:word derive copy forget
fn keep<T,Tag>(value:T, tag:Tag) -> out:T => value
fragment Check(a:bool, b:bool)
  guard a && b
fn choose(a b:bool):word
  if a && b return 42
  return 0
pub fn caller(n:word) -> size second both:word
  cells:u16[2] := .(9,2)
  u16 := n
  copy := keep<`u16`[(Width::`First`.`mask` + 2) / 2],word>(cells,u16)
  row := Sample(n)
  score := choose(n < cells[0], n > (1))
  expand Check(word.min < 2, word.max > (1))
  guard choose(Width::*.len < cutoff[0], word.max > (1)) == 42
  guard choose(word.min < 9.bits[0], Width::*.len > (1)) == 42
  return sizeof<u16[(Width::*.len+(2*2))/2][2]>(), word(copy[1]), score +% choose(row.value < cutoff[0], 4 > (1))
""", [WORD])
        assert observe(fn, 1) == (12, 2, 42)
        assert observe(fn, 2) == (12, 2, 84)
        assert observe(fn, 9) == (12, 2, 0)
        self.check_framed()

    def test_earlier_operand_survives_local_edits_and_forwarding(self):
        fn = self.export("""fn same(n:word):word => n
pub fn caller(seed:word) -> first second final:word
  n := seed
  increase := fn():word
    n += 1
    return n
  return n + increase(), seed + increase(), n.bits + same(word(n))
""", [WORD])
        assert observe(fn, 2) == (5, 6, 8)
        self.check_framed()

    def test_generic_order(self):
        fn = self.export("""fn first<A,T>(owner:A, n y:T) -> value:T => n
fn keep<A,T>(owner:A, edit n:T, next:T) -> saved:T
  change := fn() -> value:T
    n = next
    return n
  return first(.., change())
pub fn caller(seed:word) -> before after count:word
  data:buffer<word> := ..0
  using data
  n:word := seed
  before = keep(data, edit n, 8)
  return before n data.len
""", [WORD])
        assert observe(fn, 1) == (1, 8, 0)
        self.check_framed()

    def test_grouped_input(self):
        fn = self.export("""places: word
record Counter repr C count:word derive copy forget
fn step edit counter:Counter -> result
  counter.count += 1
  guard counter.count != 3
  return counter.count

fragment Twice(place dst, syntax value) local box
  box := 10
  dst = box * value + value
fragment When(place dst, syntax value)
  if dst == 0
    expand Twice ..
fragment Apply(place dst, place box, saved)
  expand When dst (step(edit box) + saved)

family Program(name, initial)
  pub fn name start skip -> state result good
    box := Counter(initial)
    score := skip
    on fail goto failed
    expand Apply(score, box, box.count)
    return box.count, score, 1
    failed:
    return box.count, score, 0
instantiate Program(caller, (start))
""", [WORD, WORD])
        assert observe(fn, 2, 1) == (2, 1, 1)
        assert observe(fn, 3, 0) == (5, 78, 1)
        assert observe(fn, 1, 0) == (3, 0, 0)
        self.check_framed()

    def test_tested_operands(self):
        fn = self.export("""places: word
fn add(edit count, x)
  count += x
fn adjust(edit count, x) -> next
  invoke add count x ?
  guard x != 0
  next = count
pub fn caller(flag) -> result used mark
  count total := ..0
  first second := 1, flag
  static for n in [first, second]
    if try invoke adjust count n value then invoke add total value ?
  if !try invoke adjust count flag final return total, count, 7
  return total, count, final
""", [WORD])
        assert observe(fn, 0) == (1, 1, 7)
        assert observe(fn, 2) == (4, 5, 5)
        self.check_framed()

    def test_positional_groups(self):
        source = """places: word
record Pair repr C left right:word derive copy forget
fn ordered x y
  guard x < y
fn reverse edit x y
  x y = y, x
fn difference x y -> d => y - x
pub fn caller a b ab -> pass delta bound
  if try ordered(a b)
    row := Pair(b a)
    reverse(edit row.left row.right)
    return 1, difference(row.left row.right), max(b -a, ab)
  return 0, 0, ab
"""
        fn = self.export(source, [WORD] * 3)
        assert observe(fn, 2, 7, 0) == (1, 5, 5)
        assert observe(fn, 7, 2, 9) == (0, 0, 9)
        self.check_framed()

        path = self.work / "one.vive"
        path.write_text(source.replace("ordered x y\n  guard x < y", "ordered x\n  guard x != 0"))
        self.assert_rejected([VIVE, "check", path], "ordered expects 1 input")

    def test_private_and_quoted_place_groups(self):
        source = """record Row x:word derive copy forget
fn bump(edit a b:word)
  a +%= 2
  b +%= 3
fn digits(a b:word):word => a *% 10 +% b
fragment Fill(place out, n)
  a := n
  b := n
  bump(edit a b)
  out = digits(a b)
pub fn caller(n:word) -> first second kept:word
  a := n
  expand Fill(first,n)
  row := Row(n)
  `if` := n
  bump(edit row.`x` `if`)
  second = digits(`a`: `if` b:row.`x`)
  return first `second` a
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 17) == (210, 219, 17)
        self.check_framed("sourceEvaluation")

        self.source.write_text(source.replace("row.`x` `if`", "row.`x``if`"))
        self.assert_rejected([VIVE, "check", self.source])

    def test_range_groups(self):
        source = """places: word
record Triple repr C a b c derive copy forget
record Pair repr C a c derive copy forget

fn digits a b c -> n => a * 100 + b * 10 + c
fn pack_digits ready -> a b c ! a b c
  if ready == 0 fail ..2 1
  return 3 ..0

pub fn caller ready -> code fallback tail
  row := Triple(1 ..0 c: 3)
  if try invoke pack_digits(ready a b c)
    set row(b: a c: 4)
  view := Pair(row.a row.c)
  first := digits(.. row)
  second := digits(.. b: row.c c: 9)
  return first second, digits(row.a ..) + digits(..view, b: b, c: c)
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 1) == (134, 349, 200)
        assert observe(fn, 0) == (103, 239, 242)
        self.check_framed()

    def test_projected_ranges(self):
        # The first range edits a member. The second lends the whole mobile pair.
        source = """mobile record Pair high low:word
mobile record Packet bounds:Pair
record Span tag low high:word scale:u8 derive copy forget

fn advance(edit low:word, high step:word) -> next:word
  low += high * step
  return low

fn price(bounds(..):&Pair, base:word) -> result:word
  return low * 10 + high + base

pub fn caller(left right:word) -> a b c:word
  using packet := Packet(Pair(right, left))
  place packet.bounds
  span := Span(1, ..bounds, 3)
  base := advance(..packet.bounds, 2)
  total := price(..packet, base)
  return span.low, span.high, total + word(span.scale)
"""
        fn = self.export(source, [WORD, WORD])
        self.check_framed()
        assert observe(fn, 3, 2) == (3, 2, 82)
        bad = self.work / "bad.vive"
        for example, why in [
            (source.replace("1, ..bounds", "1, ..packet"), "has no field 'low'"),
            (source.replace("price(..packet, base)", "price(..packet, base: advance(..bounds, 1))"),
             "overlaps a live loan"),
            (source.replace("price(..packet, base)", "price(..packet, ..bounds)"), "expected one forwarded"),
            (source.replace("price(bounds(..):&Pair", "price(take bounds(..):Pair"), "Pass 'move"),
            (source.replace("  base := advance(..packet.bounds", "  held := &packet.bounds\n  base := advance(..held"),
             "may write back"),
        ]:
            bad.write_text(example)
            self.assert_rejected([NATIVE, "export", bad, "caller", "vive_caller"], why)

    def test_projected_input_paths(self):
        fn = self.export("""signature Rate base:word fee:word=3
record Amount base:word derive copy forget
record Price item(base):Amount derive copy forget
record Order price:Price derive copy forget
fn charge(..price:Rate):word => price.base +% price.fee
pub fn caller(n:word) -> cost special flat:word
  row := Order(Price(Amount(n)))
  return charge(..row), charge(..row, price.fee: 4), charge(..row, price.base: 2)
""", [WORD])
        assert observe(fn, 10) == (13, 14, 5)
        self.check_framed()

    def test_forwarding_keeps_the_grammar_of_an_index(self):
        source = """fn fetch(slot:word):word => slot
fragment Read(place dst, syntax slot)
  dst = fetch(..)
family Pick entry marker
  pub fn entry(n:word):word
    values := [7,9]
    result := 0
    expand Read(result,
      values[if n == 0 then 0 else 1])
    return result
instantiate Pick(caller,then)
"""
        for call in ("fetch(..)", "fetch(slot)"):
            with self.subTest(call=call):
                program = source.replace("fetch(..)", call)
                fn = self.export(program, [WORD], outputs=1)
                assert observe(fn, 0) == (7,)
                assert observe(fn, 1) == (9,)
                self.source.write_text(program.replace("then 0", "marker 0"))
                self.assert_rejected([VIVE, "check", self.source], "S_SYNTAX")

    def test_forwarded_role_paths(self):
        charge = """signature Rate(edit base:word, fee:word=3)
record Price base fee:word derive copy forget
fn charge(..price:Rate) -> total:word
  price.base +%= price.fee
  return price.base
"""
        fn = self.export(charge + """fn send(vvarg_5_price_4_base:word):word => vvarg_5_price_4_base
fn relay(..price:Rate, vvarg_5_price_4_base:word=7):word
  return send(vvarg_5_price_4_base: charge(..)) +% vvarg_5_price_4_base
pub fn caller(seed:word) -> a b c:word
  price := Price(seed, 77)
  a = charge(..)
  invoke charge(.., b)?
  c = relay(edit price.base, price.fee)
""", [WORD])
        assert observe(fn, 10) == (13, 16, 26)
        self.check_framed()
        self.source.write_text(charge + "pub fn caller(val vvarg_5_price_4_base:word):word => charge(..)\n")
        self.assert_rejected([VIVE, "check", self.source], "no visible place 'price.base'")

    def test_named_range_inputs(self):
        source = """record Pair before after:word derive copy forget
record Row tag before middle after tail:word derive copy forget

fn Pair_advance(edit pair:Pair) -> value:word
  pair.before += 20
  pair.after += 1
  return 6

fn encode(before middle after:word) -> value:word
  return before * 100 + middle * 10 + after

fn Pair_score(pair:Pair, first:word, scale:u8, step:f32, last:word) -> value:word
  guard step.bits == 0x40400000
  return pair.after + first + word(scale) + last

fn tick(edit log:mutbytes) -> value:word
  next := log[0] + 1
  log[0] = next
  guard next != log[1]
  return next

pub fn caller(before after:word, edit log:mutbytes) -> a b c:word
  pair := Pair(..)
  row := Row(1, ..pair, middle: pair.advance(), 2)
  filled := Row(..7, before: row.before, after: pair.after)
  x := encode(..row)
  y := encode(.., before: tick(edit log), middle: tick(edit log))
  z := encode(..0, middle: pair.score(..3, 5))
  tick(.., log: edit log)
  return x, y, z + filled.tag + filled.before + filled.middle + filled.after + filled.tail
"""
        fn = self.export(source, [WORD, WORD, BYTE, c.c_size_t])
        self.check_framed()
        log = (c.c_uint8 * 2)()
        # The left input is read before advance. The right input sees its edit.
        assert observe(fn, 3, 4, log, 2) == (365, 124, 189)
        assert log[0] == 3
        for stop in (1, 2, 3):
            log[0], log[1] = 0, stop
            values = [WORD(9) for _ in range(3)]
            assert not fn(3, 4, log, 2, *(c.byref(v) for v in values))
            assert log[0] == stop and all(v.value == 9 for v in values)
        bad = self.work / "bad.vive"
        for operand, diagnostic in [
            ("tag: 1", "outside the forwarded range"),
            ("tail: 1", "outside the forwarded range"),
            ("middle: 1, middle: 2", "unique names"),
            ("after: 1, middle: 2", "declaration order"),
            ("0, middle: 1", "immediately follow"),
            ("middle: Pair_advance(pair)", "edit"),
            ("middle: tick(..0)", "edit"),
            ("middle: pair.score(..256, 5)", "outside u8"),
        ]:
            bad.write_text(source.replace("middle: pair.advance()", operand))
            self.assert_rejected([VIVE, "check", bad], diagnostic)

    def test_fresh_range_inputs(self):
        fn = self.export("""record Pair left:word right:word derive copy forget
fn second<T>(val a:T, val b:T) -> row:T => b
fn count<T>(edit rows:slots<T>, take item:T, extra:u32, take spare:slots<T>, value:word) -> n:word
  using on fail item
  drop spare
  slots.reserve rows 1 ?
  slots.put rows 0 item ?
  return value +% extra.bits
pub fn caller(divisor:word) -> a:word b:word c:word
  seed := Pair(4, 9)
  row := second(seed, ..0)
  using rows:slots<buffer<Pair>> := ..0
  n := count(edit rows, ..0, 7 / divisor)
  return row.left, rows[0].len, n
""", [WORD])
        self.check_framed()
        assert observe(fn, 1) == (0, 0, 7)
        values = [WORD(9) for _ in range(3)]
        assert not fn(0, *(c.byref(v) for v in values))
        assert all(v.value == 9 for v in values)

    def test_input_groups(self):
        source = """places: word
static for rank in [0, 1]
  signature Bank{rank}(edit lane{rank}:mutbytes, val index{rank},)
signature Banks ..Bank0 ..Bank1
signature Transfer ..Banks -> first last ! first
fn exchange: Transfer
  first = 7
  index0 += 1
  lane0[index0] = 42
  last = lane1[index1]
pub fn caller ..Banks -> a b c
  if try invoke exchange(lane0,index0,lane1,index1,a,b)
    return a, b, index0
  return a, 99, index0
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD] * 2)
        left, right = (c.c_uint8 * 2)(), (c.c_uint8 * 1)(9)
        assert observe(fn, left, 2, 0, right, 1, 0) == (7, 9, 0)
        left[1] = 0
        assert observe(fn, left, 2, 0, right, 1, 1) == (7, 99, 0)
        assert left[1] == 42
        for signature in ("signature Frame(x, hidden?)", "signature Frame(x) -> y"):
            path = self.work / "bad.vive"
            path.write_text(f"places: word\n{signature}\nfn f(..Frame) -> y => x\n")
            self.assert_rejected([VIVE, "check", path], "inputs only")

    def test_read_integer_reference(self):
        fn = self.export("""type Delta = i16
fn read(src:&Delta): Delta => src
pub fn caller(src:&Delta, low:&u8) -> signed byte less:word
  x := read(src)
  y:u8 := low
  return x.bits, word(y), x < 0
""", [c.POINTER(c.c_int16), BYTE])
        assert observe(fn, c.byref(c.c_int16(-300)), c.byref(c.c_uint8(255))) == (WORD(-300).value, 255, 1)
        self.check_framed()

    def test_convert_integer_reference(self):
        source = """type Delta = i16
fn read(src:&Delta): i32 => src
fn add(x y:i32): i32 => x + y
pub fn caller(low:&Delta, high:&u16) -> a b c:word
  x := read(low)
  y := add(low, i32(high))
  z := u8(high)
  return x.bits y.bits z
"""
        fn = self.export(source, [c.POINTER(c.c_int16), c.POINTER(c.c_uint16)])
        low = c.byref(c.c_int16(-300))
        assert observe(fn, low, c.byref(c.c_uint16(255))) == (WORD(-300).value, WORD(-45).value, 255)
        assert not fn(low, c.byref(c.c_uint16(256)), *(c.byref(WORD()) for _ in range(3)))
        self.check_framed()
        self.source.write_text(source.replace("z := u8(high)", "z:u8 := high"))
        self.assert_rejected([VIVE, "check", self.source], "'z' expects u8", "u16", "u8(high)")

    def test_lend_read_only_scalar(self):
        fn = self.export("""fn read(src:&word): word => src
fn add(x y:word): word
  first := read(&x)
  guard first != 0
  return first +% y
pub fn caller(n:word) -> a b c:word
  on fail return 0 0 n
  twice := add(n n)
  fixed := add(4 4)
  return twice fixed n
""", [WORD])
        assert observe(fn, 0) == (0, 0, 0)
        assert observe(fn, 7) == (14, 8, 7)
        self.check_framed()

    def test_read_returned_integer_reference(self):
        fn = self.export("""record Box<T> value:T
fn get<T>(box:&Box<T>) -> out:&T@box => &box.value
fn wide(n:i16): i32
  using box := Box<i16>(n)
  return get(&box)
pub fn caller(n:i16) -> a b c:word
  widened := wide(n)
  using box := Box<i16>(n)
  using saved := Box<i32>(0)
  saved.value = get(&box)
  x:i32 := get(&saved)
  box.value += 1
  on fail return widened.bits x.bits 0
  y := word(get(&box))
  return widened.bits x.bits y
""", [c.c_int16])
        assert observe(fn, 17) == (17, 17, 18)
        assert observe(fn, -300) == (WORD(-300).value, WORD(-300).value, 0)
        self.check_framed()

    def test_borrowed_role(self):
        fn = self.export("""places: word
record Meter repr C value:word derive copy forget
signature edit: meter(value):Meter other:Meter

fn increment meter amount
  value += amount

fn sample threshold &meter other -> result
  other.value += value
  guard value >= threshold
  return value

fn inspect(&meter, offset:word) => value + offset

pub fn caller amount threshold -> observed side current
  meter := Meter(1)
  other := Meter(0)
  increment(..)
  view := &meter
  if try invoke sample threshold view other result
    return result, other.value, meter.value
  after := inspect(&meter, 100)
  return after, other.value, meter.value

""", [WORD, WORD])
        assert observe(fn, 2, 3) == (3, 3, 3)
        assert observe(fn, 2, 4) == (103, 3, 3)
        self.check_framed()
        bad = self.work / "bad.vive"
        for declaration, body, diagnostic in [
            ("signature edit: meter(value):Meter", "value = 0", "is read-only"),
            ("places: word", "return", "missing named type for borrowed input 'meter'"),
        ]:
            bad.write_text(f"record Meter repr C value:word derive copy forget\n{declaration}\nfn wrong &meter\n  {body}\n")
            self.assert_rejected([VIVE, "check", bad], diagnostic)


if __name__ == "__main__":
    unittest.main()
