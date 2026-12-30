"""Result placement, tuple publication and both call exits."""
import ctypes as c
import unittest

from caller import BYTE, Caller, HERE, NATIVE, VIVE, WORD, observe


class Results(Caller):
    def test_return_inside_unconditional_loop(self):
        source = """pub fn caller(val a b:word):word
  while true
    if b == 0 return a
    a b = b, a % b
"""
        fn = self.export(source, [WORD, WORD])
        assert observe(fn, 70, 14)[0] == 14
        assert observe(fn, 21, 13)[0] == 1
        self.check_framed()
        self.source.write_text(source.replace("return a", "break"))
        self.assert_rejected([VIVE, "check", self.source], "not definitely live")

    def test_tuple_copies_record_before_later_edit(self):
        fn = self.export("""record Value n:word derive copy forget
fn bump(edit x:Value):word
  x.n = x.n +% 1
  return x.n
pub fn caller(n:word):word
  a := Value(n)
  b := 0
  a b = a, bump(edit a)
  return a.n *% 10 +% b
""", [WORD])
        assert observe(fn, 2)[0] == 23
        self.check_framed()

    def test_tuple_assignment_distinguishes_sibling_and_overlapping_places(self):
        source = """record Bill price due:word derive copy forget
fn sell(k:word,edit fees:word) -> first:u8 last:word ! last
  fees +%= 8
  if k == 2 fail 71
  return 17,31
pub fn caller(k:word) -> first last paid:word
  fees := 0
  bill := Bill(k,4)
  place owed = bill.due
  on fail return bill.price,owed,fees
  bill.price,owed = match k
    0 => 5,7
    _ => sell(k,edit fees)
  return bill.price,owed,fees
"""
        fn = self.export(source, [WORD])
        assert [observe(fn, k) for k in range(3)] == [(5, 7, 0), (17, 31, 8), (2, 71, 8)]
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("bill.price,owed =", "bill.due,owed ="))
        self.assert_rejected([VIVE, "check", self.source], "1 ('bill.due')", "2 ('owed')", "overlap")
        row = "bill.price,owed = match k\n    0 => 5,7\n    _ => sell(k,edit fees)"
        self.source.write_text(source.replace(row, "bill,owed = Bill(11,12),9"))
        self.assert_rejected([VIVE, "check", self.source], "1 ('bill')", "2 ('owed')", "overlap")
        fn = self.export(source.replace(row, "_,_ = sell(k,edit fees)"), [WORD])
        assert observe(fn, 2) == (2, 4, 8)

    def test_tuple_keeps_a_named_loan_until_its_last_use(self):
        source = """fn bump(edit x:word):word
  x +%= 1
  return x
pub fn caller(n:word) -> before after current:word
  x := n
  loan := &x
  a b := word(loan), bump(edit x)
  return word(a), b, x
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (3, 4, 4)
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("word(loan)", "loan"))
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_converting_a_shared_result_preserves_the_destination_on_refusal(self):
        source = """fn read_flag(on:bool) -> flag:bool ! flag
  if on return true
  fail false
pub fn caller(on:bool edit current:word)
  current = word(read_flag(on))
"""
        fn = self.export(source, [c.c_bool, c.POINTER(WORD)], outputs=0)
        current = WORD(19)
        assert not fn(False, c.byref(current)) and current.value == 19
        assert fn(True, c.byref(current)) and current.value == 1
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("word(read_flag(on))", "read_flag(on)"))
        self.assert_rejected([VIVE, "check", self.source], "expected bool, found word")

    def test_grouped_refusal_keeps_the_success_place_and_fresh_types(self):
        fn = self.export("""signature Read() -> stamp:u16 ! stamp code bit:u8
places code:word
fn attempt:Read
  fail 300, 255 +% 1, 7
pub fn caller():word
  if try invoke attempt(x,y,z)
    return 0
  return word(x) +% word(y) +% word(z)
""", [])
        assert observe(fn)[0] == 307
        self.check_framed()

    def test_borrowed_selector(self):
        fn = self.export("""fn suffix(text:bytes) -> view:bytes@text
  return text[1..]
pub fn caller(text:bytes):word
  match suffix(text)
    "ok" => return 1
    _ => return 2
""", [BYTE, c.c_size_t])
        data = (c.c_uint8 * 3)(0, 111, 107)
        assert observe(fn, data, 3)[0] == 1
        assert observe(fn, data, 2)[0] == 2
        self.check_framed()

    def test_leading_type_arguments(self):
        source = """fn next<A:integer,B:integer>(x:A,y:B):B => y +% 1
fn bump<B:integer>(x:B,y:u8):u8 => next<B>(x,y)

interface View<Item,Tag>
  fn read(self:&Self):Item
record Drawing pixel:u8 derive copy forget
fn paint(d:&Drawing):u8 => d.pixel
impl View<u8,word> for Drawing
  read = paint

pub fn caller(n:i8,x:u8) -> before after wrapped:word
  d := Drawing(x)
  pixel := View.read<Drawing>(&d)
  before = pixel
  after = bump(n,x)
  wrapped = next<word>(0,n).bits
"""
        fn = self.export(source, [c.c_int8, c.c_uint8])
        assert observe(fn, 127, 255) == (255, 0, WORD(-128).value)
        assert observe(fn, -1, 2) == (2, 3, 0)
        self.check_framed()
        for call in ("read<Drawing>", "read"):
            saved = self.saved(source.replace("read<Drawing>", call))
            reopened = self.export(saved, [c.c_int8, c.c_uint8])
            assert observe(reopened, -1, 2) == (2, 3, 0)
        self.source.write_text(source.replace("read<Drawing>", "read<Drawing,u16>"))
        self.assert_rejected([VIVE, "check", self.source], "no implementation")

    def test_receiver_sets_scalar_width_beside_a_fresh_item(self):
        source = """record Bill base:word derive copy forget
record Item<T> price:T derive copy forget
interface Seller<Price>
  fn charge(self:&Self,extra:Price,item:Item<Price>):word
fn subtotal(self:&Bill,extra:u16,item:Item<u16>):word => self.base +% word(extra) +% word(item.price)
impl Seller<u16> for Bill
  charge = subtotal
methods Seller.charge
fn hold<T>(x:&T):&T@x => &x
pub fn caller(on:bool,x y:u8,n:i16):word
  on fail return 900
  bill := Bill(31)
  amount := bill.charge(if on then &x else &y, Item(.(n)))
  return amount +% bill.charge(hold(on ^ false), Item(1))
"""
        fn = self.export(source, [c.c_bool, c.c_uint8, c.c_uint8, c.c_int16], outputs=1)
        assert observe(fn, True, 13, 42, 258) == (335,)
        assert observe(fn, False, 13, 42, 258) == (363,)
        assert observe(fn, False, 13, 42, -1) == (900,)
        self.check_framed("sourceProgram")
        stored = source.replace("  amount := bill.charge", "  item := Item(x)\n  amount := bill.charge")
        self.source.write_text(stored.replace("Item(.(n)))", "item)"))
        self.assert_rejected([VIVE, "check", self.source], "u16", "u8")

    def test_variant_selector(self):
        fn = self.export("""variant Choice<T> = Left value:T | Right value:T derive copy forget

fn choose(edit seen:word, key:word):Choice<word>
  seen++
  guard key < 9
  if key == 0 return Choice.Left<word>(10)
  return Choice.Right<word>(key)

pub fn caller(key:word):word
  seen := 0
  on fail return seen
  match choose(edit seen, key)
    Left(x) => return seen +% x
    Right(x) => return seen +% 2 *% x
""", [WORD])
        assert [observe(fn, k)[0] for k in (0, 2, 9)] == [11, 5, 1]
        self.check_framed()

    def test_scoped_choice_uses_the_local_lender(self):
        fn = self.export("""opaque record Pos<I> anchored bytes index:I
fn start(data:bytes) -> pos:Pos<word>@data
  return Pos(0)
fn back<T:integer>(items:bytes, offset:T) -> pos:Pos<word>@items
  return Pos(items.len - word(offset))
fn read_at(src:bytes, take pos:Pos<word>@src) -> value:word
  unpack pos index
  return src[index]
pub fn caller(row:bytes, end:word) -> value:word
  if row.len > 1
    src := row[1..]
    pos := if end == 0 then start(src) else back(src, u8(1))
    return read_at(src, move pos)
  return 0
""", [BYTE, WORD, WORD])
        row = (c.c_uint8 * 3)(71, 23, 5)
        assert [observe(fn, row, len(row), end)[0] for end in (0, 1)] == [23, 5]
        self.check_framed()

    def test_conditional_inputs_use_the_variant_and_the_callers_view(self):
        source = """opaque record Pos anchored bytes index:word
record Byte n:u8 derive copy forget
variant Maybe<T> = Empty | Some item:T derive copy forget
fn at(row:bytes, i:word) -> p:Pos@row
  return Pos(i)
fn use_at(take p:Pos@src, src:bytes, extra:Maybe<u8>):word
  unpack p i
  local := extra
  match local
    Empty => return src[i]
    Some(n) => return src[i] +% word(n)
pub fn caller(row:bytes, which:word):word
  first := which == 0
  extra := if first then .(7) else Byte(0)
  return use_at(if first then at(row,0) else at(row,1), row, if first then .Some(extra.n) else .Empty())
"""
        fn = self.export(source, [BYTE, WORD, WORD])
        row = (c.c_uint8 * 2)(23, 5)
        assert [observe(fn, row, len(row), k)[0] for k in (0, 1)] == [30, 5]
        self.check_framed("sourceOwnership", "selectedExecution")
        self.source.write_text(source.replace("caller(row:bytes", "caller(row other:bytes")
                                     .replace("at(row,1)", "at(other,1)"))
        self.assert_rejected([VIVE, "check", self.source], "different view")

    def test_constructor_and_edits_preserve_the_field_position(self):
        source = """opaque record Data n:word
opaque record Root data other:Data
opaque record Inner anchored Data index:word
opaque record Outer anchored Root via data inner:Inner
fn at_data(part:&Data) -> p:Inner@part
  if part.n == 0 fail
  return Inner(part.n)
fn nested(root:&Root) -> out:Outer@root
  return Outer(at_data(&root.data))
fn advance(part:&Data, edit p:Inner@part) ! code:word
  p.index = p.index +% 1
  if part.n == 1 || p.index == 4 fail 10
pub fn caller(n:word) -> value:word
  r := Root(Data(n), Data(99))
  using r
  root := &r
  p := nested(root)
  using p
  match try advance(&root.data, edit p.inner)
    ok =>
      part := &root.data
      advance(part, edit p.inner)
      value = p.inner.index
    err(code) => value = p.inner.index +% code
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 31)[0] == 33
        assert observe(fn, 1)[0] == 12
        for n in (0, 2):
            assert not fn(n, c.byref(WORD(0)), None, None)
        self.check_framed()
        for operation in ("at_data", "advance"):
            self.source.write_text(source.replace(operation + "(&root.data", operation + "(&root.other"))
            self.assert_rejected([VIVE, "check", self.source], "different projection")

    def test_position_from_shadowed_worker_capture(self):
        source = """opaque record Pos anchored bytes index:word
fn point(src:bytes, offset:word) -> p:Pos@src
  return Pos(offset)
fn fetch(src:bytes, take p:Pos@src):word
  unpack p i
  return src[i]
pub fn caller(which:word):word
  `true` := "X"
  if which < 4
    `true` := "ABCD"
    mark := fn(offset:word) -> p:Pos@`true`
      return point(`true`, offset)
    get := fn(take p:Pos@`true`):word
      return fetch(`true`, move p)
    if which == 2
      return get(.(which))
    if which == 3
      `true` := "Z"
      invoke mark(which, p)?
      return get(move p)
    p := if which == 0 then mark(0) else mark(1)
    return get(move p)
  return `true`[0]
"""
        fn = self.export(source, [WORD], outputs=1)
        self.assertEqual([observe(fn, i) for i in range(5)], [(65,), (66,), (67,), (68,), (88,)])
        self.check_framed("sourceProgram")

    def test_inferred_position_result_keeps_both_views(self):
        fn = self.export("""opaque record Side anchored bytes index:word
opaque record Pair paired left right left right:Side
fn pair(a b:bytes, offset:word) -> p:Pair@a&b
  return Pair(Side(offset), Side(0))
fn chosen(rows other:bytes, end:word) => if end == 0 then pair(rows, other, 0) else pair(rows, other, 1)
pub fn caller(x y:bytes, which:word) -> value:word
  p := chosen(x, y, which)
  unpack p l r
  unpack l lo
  unpack r ro
  return x[lo] + y[ro]
""", [BYTE, WORD, BYTE, WORD, WORD])
        x, y = (c.c_uint8 * 2)(11, 7), (c.c_uint8 * 1)(3)
        assert [observe(fn, x, len(x), y, len(y), k)[0] for k in (0, 1)] == [14, 10]
        self.check_framed()

    def test_choice_of_imported_opaque_positions(self):
        (self.work / "positions.vive").write_text("""pub opaque record Side anchored bytes index:word
pub opaque record Pair paired left right left right:Side
pub fn pair(a b:bytes, offset:word) -> p:Pair@a&b
  return Pair(Side(offset), Side(0))
pub fn read_pair(a b:bytes, take p:Pair@a&b):word
  unpack p l r
  unpack l lo
  unpack r ro
  return a[lo] + b[ro]
""")
        source = """import positions (pair, read_pair)
pub fn caller(which:word):word
  x := "AB"
  y := "C"
  p := if which == 0 then pair(x, y, 0) else pair(x, y, 1)
  return read_pair(x, y, move p)
"""
        fn = self.export(source, [WORD], outputs=1)
        self.assertEqual([observe(fn, i) for i in (0, 1)], [(132,), (133,)])
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("pair(x, y, 1)", "pair(y, x, 0)"))
        self.assert_rejected([VIVE, "check", self.source], "different ordered pair")

    def test_inline_match_consumes_only_the_selected_payload(self):
        fn = self.export("""resource Box n:word
variant Choice = Left value:Box | Right value:Box
fn bump take item:Box -> n:word
  unpack item n
  n +%= 10
pub fn caller(key:word):word
  box := Box(key)
  value:Choice := if key == 0 then Left(move box) else Right(move box)
  let n:word
  match value
    Left(item) => unpack item n
    Right(rest) => invoke bump rest n ?
  return n +% 1
""", [WORD])
        assert [observe(fn, k)[0] for k in (0, 8)] == [1, 19]
        self.check_framed()

    def test_first_tuple_yield_releases_its_temporary_lenders(self):
        fn = self.export("""fn lend(data:&owner):&owner@data => &data
pub fn caller(which i:word):word
  on fail return 99
  left right := match which
    0 =>
      using rates := owner.from(13)
      yield lend(owner.from(17))[0], rates[i]
    _ => 19, 13
  return left +% right
""", [WORD, WORD])
        assert [observe(fn, k, i)[0] for k, i in ((0, 0), (0, 1), (1, 1))] == [30, 99, 32]
        self.check_framed("sourceProgram")

    def test_match_ordered_owners(self):
        fn = self.export("""resource Job id:word
fn issue(k:word) -> result:Job, score:word
  return Job(k), k
pub fn caller(k:word):word
  left rank := match k
    0 => issue(k)
    _ => Job(8), k
  right := Job(3)
  left right = match rank
    1 =>
      held := move right
      yield move held, move left
    _ => move left, move right
  unpack left i
  unpack right j
  return i *% 10 +% j
""", [WORD])
        assert [observe(fn, k)[0] for k in range(3)] == [3, 38, 83]
        self.check_framed()

    def test_discard_after_guard_and_on_reentry(self):
        fn = self.export("""fn bump(edit count:word):word
  count +%= 1
  return count
fn once(edit count:word):word
  guard 0 < count, count in 0..10
  invoke bump(edit count, _)?
  return count
pub fn caller(n:word):word
  count := n
  on fail return 42
  invoke once(edit count, _)?
  for i in ..3
    invoke bump(edit count, _)?
  return count
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 1, 10)] == [42, 5, 42]
        self.check_framed("sourceProgram")

    def test_discarded_match_operand_requires_an_independent_width(self):
        source = """fn debit<T:integer>(n:T,edit charge:word):T
  charge = word(n +% 1)
  return n
pub fn caller(n:word):word
  charge := 0
  x := u8(7)
  let seen:bool
  _ seen = match n
    0 => n, false
    1 => &x, true
    _ => debit(.(n),edit charge), true
  return charge + word(seen)
"""
        self.source.write_text(source)
        self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
        fn = self.export(source.replace("debit(.(n)", "debit<word>(.(n)"), [WORD], outputs=1)
        assert observe(fn, 1)[0] == 1
        assert observe(fn, 255)[0] == 257
        assert observe(fn, 300)[0] == 302
        self.check_framed("sourceProgram")

    def test_singleton_discard_cannot_select_a_worker_from_either_arm(self):
        source = """fn rate<T:integer>(edit paid:word):T
  paid = T.bit_width
  return T(5)
pub fn caller(k:word):word
  paid := 0
  _ := match k == 0
{arms}
  return paid
"""
        call = "    true => rate(edit paid)"
        for width in ("u8", "word"):
            peer = f"    false => {width}(7)"
            for arms in ((call, peer), (peer, call)):
                body = source.format(arms="\n".join(arms))
                self.source.write_text(body)
                self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                pinned = body.replace("rate(edit paid)", "rate<u8>(edit paid)")
                fn = self.export(pinned, [WORD], outputs=1)
                assert observe(fn, 0) == (8,)
                assert observe(fn, 1) == (0,)
                self.check_framed("sourceProgram")

    def test_discarded_choice_widens_after_local_worker_selection(self):
        source = """type Band = range<1,31,u8>
fn buy<T>(edit paid:word):T
  fail
fn bit(edit paid:word):bool
  paid += 7
  return true
fn digit(edit paid:word):word
  paid += 3
  return 2
bind buy<bool> bit
bind buy<word> digit
fn rate<T:integer>(edit paid:word, x:T):T
  paid += T.bit_width
  return x
pub fn caller(k:word):word
  paid := 0
  r := Band(17)
  {dest} := match k < 3
{arms}
  return paid
"""
        for expr, fee in (("if k == 0 then buy(edit paid) else true", 7),
                          ("if k == 0 then rate(edit paid,r) else (if k == 1 then 17 else false)", 8)):
            for dest, left, right in (("_", "", ""), ("_ n", "", ", 3"), ("n _", "3, ", "")):
                arms = [f"    true => {left}({expr}){right}", f"    false => {left}word(7){right}"]
                for order in (1, -1):
                    body = source.format(dest=dest, arms="\n".join(arms[::order]))
                    fn = self.export(body, [WORD], outputs=1)
                    assert [observe(fn, k) for k in range(4)] == [(fee,), (0,), (0,), (0,)]
                    self.check_framed("sourceProgram")

    def test_discarded_associated_type_is_supplied_by_self(self):
        source = """type Count = word
interface Decode<Item>
  fn get(x:Self):Item
fn narrow(x:Count):u8 => u8(x)
impl Decode<u8> for Count
  get = narrow
pub fn caller(x:Count):word
  on fail return 99
  _ := match x < 300
    true => Decode.get(x)
    false => u8(7)
  return 42
"""
        fn = self.export(source, [WORD], outputs=1)
        assert observe(fn, 255) == (42,)
        assert observe(fn, 256) == (99,)
        assert observe(fn, 300) == (42,)
        self.check_framed("sourceProgram")

    def test_discarded_predicate_keeps_comparison_width(self):
        source = """fn rate<T:integer>(edit paid:word):T
  paid = T.bit_width
  return T(5)
pub fn caller(k:word):word
  paid := 0
  _ := match k == 0
{arms}
  return paid
"""
        for predicate in ("rate(edit paid) == u16(5)", "u16(5) != rate(edit paid)",
                          "rate(edit paid) in u16(0)..=u16(7)"):
            arms = [f"    true => ({predicate}) +% 1", "    false => u8(7)"]
            for order in (1, -1):
                fn = self.export(source.format(arms="\n".join(arms[::order])), [WORD], outputs=1)
                assert [observe(fn, k) for k in (0, 1)] == [(16,), (0,)]
                self.check_framed("sourceProgram")

    def test_discarded_shift_does_not_supply_the_count_type(self):
        source = """fn pass<T:integer>(edit paid:word, v:T):T
  paid = T.bit_width
  return v
pub fn caller(k:word):word
  paid := 0
  _ := match k < 8
    true => 1 <<% pass(edit paid, {arg})
    false => u8(7)
  return paid
"""
        for arg, width in (("k", 64), ("7", 64), ("u16(k)", 16)):
            fn = self.export(source.format(arg=arg), [WORD], outputs=1)
            assert [observe(fn, k) for k in (0, 7, 8)] == [(width,), (width,), (0,)]
            self.check_framed("sourceProgram")

    def test_discarded_match_worker_uses_only_local_evidence(self):
        source = """type Band = range<1,31,u8>
fn rate<T:integer>(edit paid:word):T
  paid = T.bit_width
  return T(5)
pub fn caller(k:word):word
  paid := 0
  r := Band(17)
  {dest} := match k == 0
{arms}
  return paid
"""
        call = "rate(edit paid)"
        nested = f"if k == 1 then r else (if k == 0 then {call} else false)"
        for order in (1, -1):
            def program(dest, expr, peer="u8", extra=""):
                arms = [f"    true => ({expr}){extra}", f"    false => {peer}(7){extra}"]
                return source.format(dest=dest, arms="\n".join(arms[::order]))

            for peer in ("u8", "word"):
                for dest, extra in (("_", ""), ("_ seen", ", 3")):
                    self.source.write_text(program(dest, nested, peer, extra))
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
            for body, fee in ((program("_:word", call), 64), (program("_ _:word", call), 64),
                              (program("_:word", nested), 64),
                              (program("_:word", "rate<u8>(edit paid)"), 8),
                              (program("_ next:word", call), 8), (program("next _:word", call), 8),
                              (program("_", nested.replace(call, "rate<u8>(edit paid)"), "word"), 8),
                              (program("_", f"if k == 0 then {call} else u8(9)", "word"), 8)):
                fn = self.export(body, [WORD], outputs=1)
                assert observe(fn, 0) == (fee,)
                assert observe(fn, 1) == (0,)
                self.check_framed("sourceProgram")

    def test_discarded_scalar_cannot_select_a_checked_conversion(self):
        source = """fn check_value<T:integer>(n:word) -> amount:word spare:T
  return 1,T(n)
pub fn caller(k n:word):word
  on fail return 99
  amount _ := match k
    0 => check_value(n)
    _ => 7,u8(2)
  return amount
"""
        self.source.write_text(source)
        self.assert_rejected([VIVE, "check", self.source], "S_TYPE: Discarded result 2", "Specify type arguments")
        fn = self.export(source.replace("=> check_value(", "=> check_value<u8>("), [WORD, WORD], outputs=1)
        assert observe(fn, 0, 255) == (1,)
        assert observe(fn, 0, 256) == (99,)
        assert observe(fn, 1, 256) == (7,)
        self.check_framed("sourceProgram")

    def test_fresh_match_width_cannot_depend_on_the_first_arm(self):
        source = """type Level = range<1,31,u8>
fn quote<T:integer>(v:T,edit n:word) -> amount fee:T
  n += T.bit_width
  return v,v
pub fn caller(k:word) -> result paid:word
  level := Level(19)
  n := 0
  price _ := match k == 0
{arms}
  return word(price),n
"""
        buy = "    true => quote(11,edit n)"
        peer = "    false => 17,(if k == 1 then true else &level)"
        for arms in ((buy, peer), (peer, buy)):
            body = source.format(arms="\n".join(arms))
            self.source.write_text(body)
            self.assert_rejected([VIVE, "check", self.source], "bool", "range<1,31,u8>", "Specify a result type")
            for code, fee in ((body.replace("quote(11", "quote<word>(11"), 64),
                              (body.replace("price _ :=", "let price:u16\n  price _ ="), 16)):
                fn = self.export(code, [WORD], outputs=2)
                assert observe(fn, 0) == (11, fee)
                assert observe(fn, 2) == (17, 0)
                self.check_framed("sourceProgram")

        flat = source.format(arms="    0 => quote(11,edit n)\n    1 => level,17\n    _ => true,17")
        flat = flat.replace("price _ := match k == 0", "let price:u16\n  price _ = match k")
        fn = self.export(flat, [WORD], outputs=2)
        assert observe(fn, 0) == (11, 16)
        assert observe(fn, 2) == (1, 0)
        self.check_framed("sourceProgram")

    def test_single_yield_needs_a_width_for_an_open_result(self):
        source = """fn rate<T:integer>(edit paid:word):T
  paid = T.bit_width
  return T(5)
pub fn caller(k:word):word
  paid := 0
  a b := match k
    0 => rate(edit paid),u8(7)
    _ => return 0
  return paid
"""
        self.source.write_text(source)
        self.assert_rejected([VIVE, "check", self.source], "Specify a result type or a worker type argument")
        fn = self.export(source.replace("rate(edit paid)", "rate<u16>(edit paid)"), [WORD], outputs=1)
        assert observe(fn, 0)[0] == 16
        assert observe(fn, 1)[0] == 0
        self.check_framed("sourceProgram")

    def test_match_resolves_shared_fields_before_scalar_promotion(self):
        source = """record Cell<T> data:T derive copy forget
fn rate<T:integer>(edit paid:word):T
  paid = T.bit_width
  return T(5)
fn bundle<T:integer>(edit paid:word) -> x y:T leaf:Cell<T> items:T[1]
  v := rate<T>(edit paid)
  return v,v,Cell(v),[v]
pub fn caller(k:word) -> fee total:word
  paid := 0
  a b c d := match k
    0 => word(70000),rate(edit paid),Cell(u8(6)),[7]
    _ => bundle(edit paid)
  return paid,word(a) +% word(b)
"""
        digits = source.replace("rate(edit paid),Cell(u8(6))", "rate<u8>(edit paid),Cell(6)")
        discard = source.replace("a b c d :=", "let a b:word\n  a b _ _ =")
        self.source.write_text(discard)
        self.assert_rejected([VIVE, "check", self.source], "Discarded result 3", "Specify type arguments")
        discard = discard.replace("=> bundle(", "=> bundle<u8>(")
        for code, fee in ((source, 8), (digits, 64), (discard, 8)):
            fn = self.export(code, [WORD], outputs=2)
            assert observe(fn, 0) == (8, 70005)
            assert observe(fn, 1) == (fee, 10)
            self.check_framed("sourceProgram")
        # The retained Cell fixes the worker; the discarded first
        # result widens into a different storage width.
        widened = source.replace("a b c d :=", "_ b c d :=").replace("word(a) +% word(b)", "word(b)")
        fn = self.export(widened, [WORD], outputs=2)
        assert observe(fn, 0) == (8, 5)
        assert observe(fn, 1) == (8, 5)
        self.check_framed("sourceProgram")
        for code in (source, discard):
            self.source.write_text(code.replace("[7]", "[u16(7)]"))
            self.assert_rejected([VIVE, "check", self.source])

    def test_conversion_beside_discarded_literal_field(self):
        source = """record Cell<T> data:T derive copy forget
fn rate<T:integer>(n:T):T => n +% T(T.bit_width)
fn pair<T:integer>(n:T) -> x:T c:Cell<T>
  return rate<T>(n),Cell(n)
pub fn caller(k n:word):word
  let x:word
  x _ = match k
    0 => rate(.(n)),Cell(1)
    _ => pair(1)
  return x
"""
        fn = self.export(source, [WORD, WORD], outputs=1)
        assert observe(fn, 0, 70000)[0] == 70064
        assert observe(fn, 1, 70000)[0] == 65
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("let x:word\n  x _ =", "x _ :="))
        self.assert_rejected([VIVE, "check", self.source], "needs an expected type")

    def test_discarded_fields_keep_independent_conversion_widths(self):
        source = """record Fields<A,B> first:A second:B derive copy forget
fn amount<T:integer>(x:T,edit fee:word):T
  fee += T.bit_width
  return x
fn quote<A:integer,B:integer>() -> x:A y:B z:Fields<A,B>
  return 3,5,Fields<A,B>(7,9)
pub fn caller(k n:word):word
  fee := 0
  let x y:word
  on fail return fee
  x y _ = match k
    0 => quote()
    _ => amount(.(n),edit fee),amount(.(n),edit fee),Fields(7,u8(9))
  return fee +% 100
"""
        self.source.write_text(source)
        self.assert_rejected([VIVE, "check", self.source], "Discarded result 3", "Specify type arguments")
        fn = self.export(source.replace("=> quote()", "=> quote<word,u8>()"), [WORD, WORD], outputs=1)
        assert observe(fn, 1, 255)[0] == 172
        assert observe(fn, 1, 256)[0] == 64
        self.check_framed("sourceProgram")

    def test_discarded_forwarded_result_uses_method_receiver(self):
        source = """record Box<T> item:T derive copy forget
fn Box_pair<T>(self:&Box<T>) -> value:T, n:word
  return self.item, 1
pub fn caller(k:word):word
  b := Box(u8(5))
  rows := [b]
  _ kept := match k == 0
    true => {expression}
    false => u8(7), word(2)
  return kept
"""
        for expr in ("Box_pair(&b)", "b.pair()", "rows[0].pair()"):
            fn = self.export(source.format(expression=expr), [WORD], outputs=1)
            assert [observe(fn, k) for k in (0, 1)] == [(1,), (2,)]
            self.check_framed("sourceProgram")

    def test_discarded_forward_uses_input_equalities_not_equal_widths(self):
        source = """record Pair<T,U> first:T second:U derive copy forget
fn mirror<V:integer>(edit paid:word):Pair<V,V>
  paid = V.bit_width
  return Pair(1,2)
fn separate<V:integer,W:integer>(edit paid:word):Pair<V,W>
  paid = V.bit_width
  return Pair(1,2)
fn split<T:integer,U:integer>(row:Pair<T,U>) -> a:T b:U
  return row.first, row.second
pub fn caller(k:word):word
  paid := 0
  _ kept := match k == 0
{arms}
  return 100 *% paid +% word(kept)
"""
        for order in (1, -1):
            for item, peer, paid in (
                    ("mirror", "u8(1), u8(2)", 8),
                    ("mirror", "u8(1), word(2)", 64),
                    ("mirror", "word(1), u8(2)", None),
                    ("separate", "u8(1), u8(2)", None),
                    ("separate<u8,u8>", "word(1), u8(2)", 8)):
                arms = [f"    true => split({item}(edit paid))", f"    false => {peer}"]
                text = source.format(arms="\n".join(arms[::order]))
                if paid is None:
                    self.source.write_text(text)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                else:
                    fn = self.export(text, [WORD], outputs=1)
                    self.assertEqual([observe(fn, k) for k in (0, 1)], [(100 * paid + 2,), (2,)])
                    self.check_framed("sourceProgram")

    def test_discarded_forward_shares_nested_input_fields(self):
        # Charge both widths on every invocation, even when the retained
        # result is a fixed constant that does not expose its supplier.
        source = """record Pair<T,U> first:T second:U derive copy forget
record Cell<T> data:T derive copy forget
fn mirror<V:integer>(edit paid:word):Pair<V,Cell<V>>
  paid +%= 100 *% V.bit_width +% V.bit_width
  return Pair(1,Cell(2))
fn separate<V:integer,W:integer>(edit paid:word):Pair<V,Cell<W>>
  paid +%= 100 *% V.bit_width +% W.bit_width
  return Pair(1,Cell(2))
fn split<T,U>(row:Pair<T,U>) -> a:T b:U
  return row.first, row.second
fn fixed<T>(row:Pair<T,Cell<u8>>) -> a:T b:Cell<u8>
  return row.first, row.second
fn linked<T>(row:Pair<T,Cell<T>>) -> a:T b:Cell<u8>
  return row.first, Cell(u8(7))
pub fn caller(k:word) -> charge value:word
  paid := 0
  other := Cell(u8(3))
  _ kept := match k == 0
{arms}
  return paid, word(kept.data)
"""
        for order in (1, -1):
            for callee, worker, peer, expected in (
                ("split", "mirror", "u8", (808, 2)), ("split", "mirror", "word", (808, 2)),
                ("split", "separate<word,u8>", "u8", (6408, 2)), ("split", "separate<word>", "u8", (6408, 2)),
                ("split", "separate<u8>", "word", (808, 2)), ("split", "separate", "u8", None),
                ("fixed", "mirror", "word", (808, 2)), ("fixed", "separate<word>", "u8", (6408, 2)),
                ("fixed", "separate", "u8", None), ("linked", "separate<u8>", "word", (808, 7)),
                ("linked", "mirror", "u8", None),
            ):
                arms = [f"    true => {callee}({worker}(edit paid))", f"    false => {peer}(1), other"]
                text = source.format(arms="\n".join(arms[::order]))
                if expected is None:
                    self.source.write_text(text)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                else:
                    fn = self.export(text, [WORD], outputs=2)
                    self.assertEqual([observe(fn, k) for k in (0, 1)], [expected, (0, 3)])
                    self.check_framed("sourceProgram")

    def test_discarded_product_compares_only_worker_parameters(self):
        source = """record Cell<T> data:T derive copy forget
record Box<T> item:T derive copy forget
record Pair<U,V> one:U two:V derive copy forget
fn rate<T:integer>(edit paid:word):T
  paid += T.bit_width
  return T(5)
fn id<T>(x:T):T => x
pub fn caller(k:word):word
  paid := 0
  b := Box(u8(5))
  other := {peer}
  _ := match k == 0
{arms}
  return paid
"""
        for expr, peer, fee in (
                ("Cell(rate(edit paid) +% u8(1))", "Cell(word(7))", 8),
                ("Pair(id(b),1)", "Pair(b,u8(7))", 0),
                ("Pair(rate(edit paid) +% 1,1)", "Pair(word(7),u8(7))", 64),
                ("Pair(rate(edit paid) +% 1,1)", "Pair(u8(7),u8(7))", None),
                ("Pair(id(1),1)", "Pair(word(3),u8(7))", 0),
                ("Pair(id(1),1)", "Pair(u8(3),u8(7))", None),
                ("Cell(rate(edit paid))", "Cell(word(7))", None)):
            arms = [f"    true => {expr}", "    false => other"]
            for order in (1, -1):
                body = source.format(peer=peer, arms="\n".join(arms[::order]))
                if fee is None:
                    self.source.write_text(body)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                    continue
                fn = self.export(body, [WORD], outputs=1)
                assert [observe(fn, k) for k in (0, 1)] == [(fee,), (0,)]
                self.check_framed("sourceProgram")

    def test_discarded_sibling_evidence_is_not_a_fixed_input(self):
        source = """type Band = range<1,31,u8>
record Cell<T> data:T derive copy forget
record Twin<T> a:T b:T derive copy forget
fn rate<T:integer>(edit paid:word):T
  paid += T.bit_width
  return T(5)
fn buy<T>(edit paid:word):T
  fail
fn bit(edit paid:word):bool
  paid += 7
  return true
fn digit(edit paid:word):word
  paid += 3
  return 2
bind buy<bool> bit
bind buy<word> digit
pub fn caller(k:word):word
  paid := 0
  r := Band(17)
  other := {peer}
  _ := match k < 3
{arms}
  return paid
"""
        nested = "if k == 1 then r else (if k == 0 then {}(edit paid) else true)"
        for expr, peer, byte, wide in (
                ("[rate(edit paid),u8(1)]", "[T(7),T(8)]", 8, None),
                ("[rate(edit paid) +% u8(1),u8(1)]", "[T(7),T(8)]", 8, 8),
                ("Twin(rate(edit paid),u8(1))", "Twin(T(7),T(8))", 8, None),
                ("if k == 0 then Cell(rate(edit paid)) else Cell(u8(1))", "Cell(T(7))", 8, None),
                ("Cell(" + nested.format("rate") + ")", "Cell(T(7))", None, None),
                ("Cell(" + nested.format("buy") + ")", "Cell(T(7))", 7, 7),
                (nested.format("buy"), "T(7)", 7, 7)):
            arms = [f"    true => {expr}", "    false => other"]
            for width, fee in (("u8", byte), ("word", wide)):
                for order in (1, -1):
                    body = source.format(peer=peer.replace("T(", width + "("), arms="\n".join(arms[::order]))
                    if fee is None:
                        self.source.write_text(body)
                        self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                        continue
                    fn = self.export(body, [WORD], outputs=1)
                    assert [observe(fn, k) for k in (0, 3)] == [(fee,), (0,)]
                    self.check_framed("sourceProgram")

    def test_discarded_contextual_payloads_and_independent_defaults(self):
        source = """record Small value:u8 derive copy forget
record Large value:word derive copy forget
record Cell<T> value:T derive copy forget
record Twin<T> a:T b:T derive copy forget
fn hold<T:integer>(edit paid:word, x:&T):&T@x
  paid += T.bit_width
  return &x
fn rate<T:integer>(edit paid:word):T
  paid += T.bit_width +% T.is_signed
  return T(5)
fn pass<T:integer>(edit paid:word, n:T):T
  paid += T.bit_width
  return n
pub fn caller(k:word):word
  paid := 0
  other := {peer}
  _ := match k == 0
{arms}
  return paid
"""
        for expr, peer, fee in (
                (".(pass(edit paid,1))", "u8(7)", None),
                (".(pass(edit paid,1))", "word(7)", 64),
                (".(pass(edit paid,u8(1)))", "word(7)", 8),
                (".(.(rate(edit paid) +% 1))", "u8(7)", None),
                ("Cell(.(rate(edit paid) +% 1))", "Cell(u8(7))", None),
                (".(rate(edit paid) +% 1)", "Small(u8(7))", None),
                (".(rate(edit paid) +% 1)", "Large(word(7))", 64),
                (".(rate(edit paid) +% u8(1))", "word(7)", 8),
                ("rate(edit paid) +% (-1)", "i64(7)", 65),
                ("[rate(edit paid),-1]", "[i64(7),i64(8)]", 65),
                ("Twin(rate(edit paid),-1)", "Twin(i64(7),i64(8))", 65),
                ("hold(edit paid,1 +% 2)", "&k", 64)):
            arms = [f"    true => {expr}", "    false => other"]
            for order in (1, -1):
                body = source.format(peer=peer, arms="\n".join(arms[::order]))
                if fee is None:
                    self.source.write_text(body)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                    continue
                fn = self.export(body, [WORD], outputs=1)
                assert [observe(fn, k) for k in (0, 1)] == [(fee,), (0,)]
                self.check_framed("sourceProgram")

    def test_discarded_forwarding_uses_the_fragment_supplier(self):
        source = """record Twin<T> a:T b:T derive copy forget
fn rate<T:integer>(edit fee:word):T
  fee = T.bit_width
  return T(0)
fragment Pick(place k, place fee, place b, place other)
  _ := match k == 0
{arms}
pub fn caller(k:word):word
  fee := 0
  seed := u8(1)
  b := {local}(7)
  other := Twin({peer}(2),{peer}(3))
  expand Pick(k,fee,seed,other)
  return fee
"""
        for arg in ("..", "b"):
            for local in ("u8", "word"):
                for order in (1, -1):
                    arms = [f"    true => Twin(rate(edit fee), {arg})", "    false => other"]
                    body = source.format(arms="\n".join(arms[::order]), local=local, peer="word")
                    self.source.write_text(body)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                    for valid in (body.replace("rate(edit", "rate<u8>(edit"),
                                  source.format(arms="\n".join(arms[::order]), local=local, peer="u8")):
                        fn = self.export(valid, [WORD], outputs=1)
                        assert [observe(fn, k) for k in (0, 1)] == [(8,), (0,)]
                        self.check_framed("sourceProgram")

    def test_discarded_byte_inputs_keep_the_selected_layout(self):
        source = """record Twin<T> a:T b:T derive copy forget
fn pass<T:integer>(edit fee:word,x:T):T
  fee = T.bit_width
  return x
fragment Pick(place k, place fee, place b, place other)
  _ := match k == 0
{arms}
pub fn caller(k:word):word
  fee := 0
  seed:bytes := "AB"
  b := u8(7)
  other := Twin(word(2),word(3))
  expand Pick(k,fee,{place},other)
  return fee
"""
        for place in ("seed[0]", "seed.u16le[0]"):
            for owner in ("Twin", "."):
                for arg in ("..", "b"):
                    for order in (1, -1):
                        arms = [f"    true => {owner}(pass(edit fee,1), {arg})", "    false => other"]
                        body = source.format(arms="\n".join(arms[::order]), place=place)
                        fn = self.export(body, [WORD], outputs=1)
                        assert [observe(fn, k) for k in (0, 1)] == [(64,), (0,)]
                        self.check_framed("sourceProgram")

    def test_discarded_detached_fields_read_the_selected_value(self):
        source = """record Twin<T> a:T b:T derive copy forget
fn pass<T:integer>(edit fee:word,x:T):T
  fee = T.bit_width
  return x
fragment Pick(place k, place fee, {role} b, place other)
  _ := match k == 0
{arms}
pub fn caller(k:word):word
  fee := 0
  {seed}
  b := u8(7)
  other := Twin({peer}(2),{peer}(3))
  expand Pick(k,fee,{value},other)
  return fee
"""
        for seed, role, value in (
                ("x := word(1)\n  seed := &x", "place", "seed"),
                ('seed:bytes := "AB"', "syntax", "seed.len"),
                ('seed:bytes := "AB"', "syntax", "seed.u16le.stride"),
                ('seed:bytes := "AB"', "syntax", "seed.len.low"),
                ('seed:bytes := "AB"', "syntax", "seed.u16le[0,1][0]"),
                ("seed := [word(1),word(2)]", "syntax", "seed[0,2].len"),
                ("seed := u8(2)", "syntax", "seed.bits"),
                ("seed := u8(2)", "syntax", "seed.bits.high"),
                ("seed := u8(2)", "syntax", "seed.bits[0]"),
                ("seed := u8(2)", "syntax", "seed.bits[0..=2]")):
            for arg in ("..", "b"):
                for order in (1, -1):
                    arms = [f"    true => .(pass(edit fee,1), {arg})", "    false => other"]
                    inputs = dict(arms="\n".join(arms[::order]), seed=seed, role=role, value=value)
                    fn = self.export(source.format(**inputs, peer="word"), [WORD], outputs=1)
                    assert [observe(fn, k) for k in (0, 1)] == [(64,), (0,)]
                    self.check_framed("sourceProgram")
                    self.source.write_text(source.format(**inputs, peer="u8"))
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")

    def test_discarded_range_checks_the_supplied_method(self):
        source = """record Row n:word derive copy forget
record Twin<T> a:T b:T derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee += T.bit_width +% self.n
  return T(0)
fragment Pick(place k, syntax b, place other)
  _ := match k == 0
{arms}
pub fn caller(k:word):word
  fee := 0
  rows := [Row(3)]
  other := Twin({peer}(2),{peer}(3))
  expand Pick(k,rows[0].{method}(edit fee),other)
  return fee
"""
        # Only the written Twin links the two fields without a peer.
        # Its literal then supplies the independent word default.
        for owner, peer, method, fee in (
                (".", "u8", "rate", None), (".", "word", "rate", None),
                ("Twin", "u8", "rate", None), ("Twin", "word", "rate", 67),
                (".", "u8", "rate<u8>", 11), (".", "word", "rate<u8>", 11),
                ("Twin", "u8", "rate<u8>", 11), ("Twin", "word", "rate<u8>", 11)):
            arms = [f"    true => {owner}(1, ..)", "    false => other"]
            for order in (1, -1):
                body = source.format(arms="\n".join(arms[::order]), peer=peer, method=method)
                if fee is None:
                    self.source.write_text(body)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                    continue
                fn = self.export(body, [WORD], outputs=1)
                assert [observe(fn, k) for k in (0, 1)] == [(fee,), (0,)]
                self.check_framed("sourceProgram")

    def test_discarded_scalar_sibling_cannot_hide_a_supplied_worker(self):
        source = """record Row n:word derive copy forget
record Twin<T> a:T b:T derive copy forget
record Wrap<A,B> {fields} derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee += T.bit_width +% self.n
  return T(0)
fragment Pick(place k, syntax b, place other)
  _ := match k == 0
{arms}
pub fn caller(k:word):word
  fee := 0
  rows := [Row(3)]
  other := {peer}
  expand Pick(k,rows[0].{method}(edit fee),other)
  return fee
"""
        for field_order in (1, -1):
            def wrap(number, pair):
                return "Wrap(" + ", ".join([number, pair][::field_order]) + ")"

            fields = " ".join(["n:A", "pair:Twin<B>"][::field_order])
            arms = ["    true => " + wrap("k +% 1", ".(1, ..)"), "    false => other"]
            for order in (1, -1):
                for method, width, fee in (("rate", "u8", None), ("rate", "word", 67),
                                           ("rate<u8>", "u8", 11), ("rate<u8>", "word", 11)):
                    peer = wrap("word(4)", f"Twin({width}(2),{width}(3))")
                    body = source.format(fields=fields, arms="\n".join(arms[::order]), peer=peer, method=method)
                    if fee is None:
                        self.source.write_text(body)
                        self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                    else:
                        fn = self.export(body, [WORD], outputs=1)
                        assert [observe(fn, k) for k in (0, 1)] == [(fee,), (0,)]
                        self.check_framed("sourceProgram")

    def test_discarded_supplied_calls_keep_their_local_receiver(self):
        source = """record Row n:word derive copy forget
record Twin<T> a:T b:T derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee += T.bit_width +% self.n
  return T(0)
fn relay<T:integer>(b:T):T => b
fragment Pick(place k, syntax b, place other)
  _ := match k < 2
{arms}
pub fn caller(k:word):word
  fee := 0
  rows := [Row(3)]
  other := {peer}
  expand Pick(k,rows[0].{method}(edit fee),other)
  return fee
"""
        # Only the conditional inside the arm supplies a field width.
        # A relay supplies none: its integer bound is not a numeral.
        for width, fee in (('u8', 11), ('word', 67)):
            pair = f'Twin({width}(2),{width}(3))'
            for value, peer, method, expected in (
                    ('if k == 0 then .(1, ..) else other', pair, 'rate', [fee, 0, 0]),
                    ('if k == 0 then .(1, ..) else other', pair, 'rate<u8>', [11, 0, 0]),
                    ('relay(..)', f'{width}(7)', 'rate', None),
                    ('relay(..)', f'{width}(7)', 'rate<u8>', [11, 11, 0])):
                for order in (1, -1):
                    arms = [f'    true => {value}', '    false => other']
                    body = source.format(arms='\n'.join(arms[::order]), peer=peer, method=method)
                    if expected is None:
                        self.source.write_text(body)
                        self.assert_rejected([VIVE, 'check', self.source], 'Discarded result 1', 'Specify type arguments')
                        continue
                    fn = self.export(body, [WORD], outputs=1)
                    assert [observe(fn, k) for k in range(3)] == [(n,) for n in expected]
                    self.check_framed('sourceProgram')

    def test_discarded_supplied_literal_can_type_another_open_worker(self):
        source = """record Row n:word derive copy forget
record Twin<T> a:T b:T derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee += T.bit_width +% self.n
  return T(0)
fn Row_quote<T:integer>(self:&Row,edit fee:word, x:T):T
  fee += T.bit_width +% self.n
  return x
fragment Pick(place k, place fee, place rows, syntax b, place other)
  _ := match k < 2
    true => if k == 0 then .(rows[0].rate(edit fee), ..) else Twin(rows[0].rate(edit fee),rows[0].rate(edit fee))
    false => other
pub fn caller(k:word):word
  fee := 0
  rows := [Row(3)]
  other := Twin({width}(1),{width}(3))
  expand Pick(k,fee,rows,rows[0].quote(edit fee,1),other)
  return fee
"""
        # No width is written in the active arm. The one literal in
        # quote supplies the default for both fields of the local Twin.
        fn = self.export(source.format(width='word'), [WORD], outputs=1)
        assert [observe(fn, k) for k in range(3)] == [(134,), (134,), (0,)]
        self.check_framed('sourceProgram')
        self.source.write_text(source.format(width='u8'))
        self.assert_rejected([VIVE, 'check', self.source], 'Discarded result 1', 'Specify type arguments')

    def test_discarded_forwards_use_the_selected_case_default(self):
        source = """variant Box<T> = Empty | Full item:T bonus:word=7 derive copy forget
fn rate<T:integer>(edit fee:word,x:T):T
  fee = T.bit_width
  return x
pub fn caller(k:word):word
  fee := 0
  other := Box.Full(u8(3))
  _ := match k == 0
{arms}
  return fee
"""
        for rest in ("", ", ..", ", .., bonus: word(7)"):
            for order in (1, -1):
                arms = [f"    true => Box.Full(rate(edit fee,u8(2)){rest})", "    false => other"]
                fn = self.export(source.format(arms="\n".join(arms[::order])), [WORD], outputs=1)
                assert [observe(fn, k) for k in (0, 1)] == [(8,), (0,)]
                self.check_framed("sourceProgram")

    def test_discarded_forwarded_fields_keep_their_selected_parent(self):
        source = """record Amount base:u8 derive copy forget
record Price item(base):Amount derive copy forget
fn charge<T:integer>(edit fee:word,base:T):T
  fee = T.bit_width
  return base
pub fn caller(k:word):word
  fee := 0
  price := Price(Amount(u8(5)))
  _ := match k == 0
{arms}
  return fee
"""
        for arg in ("..price", "..price.item", "price.item.base", "..price, base: u8(3)"):
            for order in (1, -1):
                for peer in ("word(7)", "u8(7)"):
                    arms = [f"    true => charge(edit fee,{arg})", f"    false => {peer}"]
                    fn = self.export(source.format(arms="\n".join(arms[::order])), [WORD], outputs=1)
                    assert [observe(fn, k) for k in (0, 1)] == [(8,), (0,)]
                    self.check_framed("sourceProgram")

        opened = source.replace("fn charge", "variant Offer = Empty | Full price:Price derive copy forget\nfn charge")
        opened = opened.replace("  _ := match", "  offer := Offer.Full(price)\n  with edit offer as Full(held)?\n    _ := match")
        for arg in ("..offer.price", "..held", "offer.price.item.base"):
            for order in (1, -1):
                arms = [f"      true => charge(edit fee,{arg})", "      false => word(7)"]
                fn = self.export(opened.format(arms="\n".join(arms[::order])), [WORD], outputs=1)
                assert [observe(fn, k) for k in (0, 1)] == [(8,), (0,)]
                self.check_framed("sourceProgram")

    def test_discarded_methods_keep_the_captured_index(self):
        source = """record Row n:word derive copy forget
record Box row:Row derive copy forget
record Cover inner(row):Box derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee = T.bit_width +% self.n
  return T(0)
pub fn caller(k:word):word
  fee := 0
  boxes := [Box(Row(3)),Box(Row(4))]
  outer := Cover(Box(Row(3)))
  covers := [Cover(Box(Row(3))),Cover(Box(Row(4)))]
  index := 0
  place box = boxes[index]
  place row = box.row
  place item = covers[index]
  index = 1
  _ := match k == 0
{arms}
  return fee
"""
        for receiver in ("row", "box.row", "boxes[0].row", "outer.row", "outer.inner.row",
                         "item.row", "item.inner.row", "covers[0].row"):
            for order in (1, -1):
                for peer in ("word(7)", "u16(7)"):
                    arms = [f"    true => {receiver}.rate(edit fee)", f"    false => {peer}"]
                    body = source.format(arms="\n".join(arms[::order]))
                    self.source.write_text(body)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                    fn = self.export(body.replace(".rate(", ".rate<u16>("), [WORD], outputs=1)
                    assert [observe(fn, k) for k in (0, 1)] == [(19,), (0,)]
                    self.check_framed("sourceProgram")

    def test_discarded_opened_method_receivers(self):
        source = """record Row n:word derive copy forget
variant Packet = Empty | Full row:Row derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee = T.bit_width +% self.n
  return T(0)
pub fn caller(k:word):word
  fee := 0
  packet := Packet.Full(Row(3))
  with edit packet as Full(held)?
    _ := match k == 0
{arms}
  return fee
"""
        for receiver in ("packet.row", "held"):
            for order in (1, -1):
                for peer in ("word(7)", "u16(7)"):
                    arms = [f"      true => {receiver}.rate(edit fee)", f"      false => {peer}"]
                    body = source.format(arms="\n".join(arms[::order]))
                    self.source.write_text(body)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                    fn = self.export(body.replace(".rate(", ".rate<u16>("), [WORD], outputs=1)
                    assert [observe(fn, k) for k in (0, 1)] == [(19,), (0,)]
                    self.check_framed("sourceProgram")

    def test_discarded_yield_keeps_opened_payloads_and_exposed_fields(self):
        source = """record Row n:word derive copy forget
record Inner row:Row derive copy forget
record Wrap box(row):Inner derive copy forget
variant Packet = Empty | Full payload:{payload} derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee = T.bit_width +% self.n
  return T(0)
pub fn caller(k:word):word
  fee := 0
  packet := Packet.Full({initial})
  _ := match k == 0
{arms}
  return fee
"""
        wrap = "Wrap(Inner(Row(3)))"
        for payload, initial, receiver in (
                ("Row", "Row(3)", "packet.payload"),
                ("Wrap", wrap, "packet.payload.row"),
                ("Wrap", wrap, "packet.payload.box.row"),
                ("Wrap", wrap, "held.row"),
                ("array<Wrap,2>", f"[{wrap},Wrap(Inner(Row(4)))]", "packet.payload[0].row")):
            for order in (1, -1):
                for peer in ("word(7)", "u16(7)"):
                    arms = ["    true =>\n      with edit packet as Full(held)?\n"
                            f"        yield {receiver}.rate(edit fee)", f"    false => {peer}"]
                    body = source.format(payload=payload, initial=initial, arms="\n".join(arms[::order]))
                    self.source.write_text(body)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                    fn = self.export(body.replace(".rate(", ".rate<u16>("), [WORD], outputs=1)
                    assert [observe(fn, k) for k in (0, 1)] == [(19,), (0,)]
                    self.check_framed("sourceProgram")

    def test_discarded_receiver_uses_the_formal_borrow(self):
        source = """record Box<T> item:T derive copy forget
fn Box_read<T:integer>(self:&Box<T>,edit fee:word):T
  fee = T.bit_width +% word(self.item)
  return self.item
fn bill(k:word, r:&Box<u8>):word
  fee := 0
  _ := match k == 0
{arms}
  return fee
pub fn caller(k:word):word
  box := Box(u8(3))
  return bill(k,&box)
"""
        for call in ("r.read(edit fee)", "Box_read(r,edit fee)", "r.read<u8>(edit fee)"):
            for order in (1, -1):
                for peer in ("word(7)", "u8(7)"):
                    arms = [f"    true => {call}", f"    false => {peer}"]
                    fn = self.export(source.format(arms="\n".join(arms[::order])), [WORD], outputs=1)
                    assert [observe(fn, k) for k in (0, 1)] == [(11,), (0,)]
                    self.check_framed("sourceProgram")

    def test_discarded_conditional_arrays_loans_and_bounded_sums(self):
        source = """record Row n:word derive copy forget
fn hold<T>(edit fee:word, x:&T):&T@x
  fee += 7
  return &x
fn rate<T:integer>(edit fee:word):T
  fee += T.bit_width
  return T(0)
pub fn caller(k:word):word
  fee := 0
  b := Row(5)
  other := {peer}
  _ := match k < 2
{arms}
  return fee
"""
        array = "if k == 0 then [rate(edit fee),u16(1)] else [u16(2),u16(3)]"
        choice = "(if k == 0 then rate(edit fee) else true)"
        narrow = "[u16(7),u16(8)]"
        wide = "[word(7),word(8)]"
        for expr, peer, fee in (
                (array, narrow, 16),
                (array, wide, None),
                (array.replace("rate(", "rate<u16>("), wide, 16),
                ("if k < 2 then (" + array + ") else [u16(4),u16(5)]", wide, None),
                ("if k == 0 then hold(edit fee,&b) else &b", "&b", 7),
                (choice, "word(7)", None),
                (choice + " ^ true", "word(7)", 64),
                ("true ^ " + choice, "word(7)", 64),
                (choice + " << 0", "word(7)", 64),
                (choice + " ^ true", "u16(7)", None)):
            arms = ["    false => other", "    true => " + expr]
            for order in (1, -1):
                body = source.format(peer=peer, arms="\n".join(arms[::order]))
                if peer == wide and order == -1:
                    # A stored wide array cannot initialize a narrow array.
                    self.source.write_text(body)
                    self.assert_rejected([VIVE, "check", self.source], "expected array<u16,2>")
                elif fee is None:
                    self.source.write_text(body)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                else:
                    fn = self.export(body, [WORD], outputs=1)
                    assert [observe(fn, k) for k in (0, 1, 2)] == [(fee,), (0,), (0,)]
                    self.check_framed("sourceProgram")

    def test_discarded_open_scalar_prefixes_keep_their_workers(self):
        source = """record Twin<T> a:T b:T derive copy forget
fn pass<T:integer>(edit fee:word, n:T):T
  fee += T.bit_width
  return n
pub fn caller(k:word):word
  fee := 0
  other := Twin({peer}(7),{peer}(8))
  _ := match k == 0
    true => Twin(pass(edit fee,1), {prefix})
    false => other
  return fee
"""
        for prefix, fee in (
                ("if k == 1 then true else (" * 8 + "1" + ")" * 8, 64),
                (".(1) +% k" + " +% pass(edit fee,1) +% k" * 8, 576)):
            fn = self.export(source.format(peer="word", prefix=prefix), [WORD], outputs=1)
            assert [observe(fn, k) for k in (0, 1)] == [(fee,), (0,)]
            self.check_framed("sourceProgram")
        self.source.write_text(source.format(peer="u8", prefix="if k == 1 then true else "
                                             "(if k == 2 then true else 1)"))
        self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")

    def test_discarded_conversion_uses_the_actual_numeric_context(self):
        source = """record Bill value:word extra:word=0 derive copy forget
record Penny value:u8 extra:word=0 derive copy forget
record Part a:word derive copy forget
fn price<F:float>(edit paid:word, n:F):F
  paid += F.bit_width
  return n
fn pass<T:integer>(edit paid:word, n:T):T
  paid += T.bit_width
  return n
fn bill<P:integer>(k:word, p:P):word
  paid := 0
  part := Part(1)
  other := {peer}
  _ := match k == 0
{arms}
  return paid
pub fn caller(k:word):word => bill(k,u8(7))
"""
        for expr, peer, fee in (
                (".(pass(edit paid,1))", "p", None),
                (".(pass(edit paid,p))", "p", 8),
                (".(pass(edit paid,1))", "f32(7)", 64),
                (".(.(pass(edit paid,1)))", "f32(7)", 64),
                (".(price(edit paid,1.0))", "p", 64),
                (".(price(edit paid,1.0) + 1.0)", "p", 64),
                (".(.(price(edit paid,1.0) + 1.0))", "u8(7)", 64),
                (".(price(edit paid,1.0))", "f32(7)", None),
                (".(price(edit paid,f32(1.0)))", "f64(7)", 32),
                (".(pass(edit paid,1), ..)", "Bill(7)", 64),
                (".(pass(edit paid,1), ..part)", "Bill(7)", 64),
                (".(.., value: pass(edit paid,1))", "Bill(7)", 64),
                (".(pass(edit paid,1), ..)", "Penny(7)", None)):
            arms = [f"    true => {expr}", "    false => other"]
            for order in (1, -1):
                body = source.format(peer=peer, arms="\n".join(arms[::order]))
                if fee is None:
                    self.source.write_text(body)
                    self.assert_rejected([VIVE, "check", self.source], "Discarded result 1", "Specify type arguments")
                    continue
                fn = self.export(body, [WORD], outputs=1)
                assert [observe(fn, k) for k in (0, 1)] == [(fee,), (0,)]
                self.check_framed("sourceProgram")

    def test_discarded_product_keeps_supplied_fields_and_call_receivers(self):
        source = """record Cell<A,B> first:A second:B derive copy forget
fn tag<T:integer>(n:word,edit paid:word) -> x:T y:Cell<word,T>
  paid = T.bit_width +% n
  return T(5),Cell(1,T(6))
fn loose<U:integer>(edit paid:word) -> x:u8 y:Cell<word,U>
  paid = U.bit_width
  return 5,Cell(1,U(6))
fn cross<U:integer>(edit paid:word) -> x:u8 y:Cell<U,u8>
  paid = U.bit_width
  return 5,Cell(U(6),1)
pub fn caller(k:word):word
  paid := 0
  let x:u8
  x _ = match k
    0 => tag(3,edit paid)
    _ => tag(5,edit paid)
  return paid
"""
        for peer in ("cross(edit paid)", "loose(edit paid)"):
            self.source.write_text(source.replace("tag(5,edit paid)", peer))
            self.assert_rejected([VIVE, "check", self.source], "Discarded result 2", "Specify type arguments")
        for peer, fee in (("tag(5,edit paid)", 13), ("cross<word>(edit paid)", 64), ("loose<u8>(edit paid)", 8)):
            fn = self.export(source.replace("tag(5,edit paid)", peer), [WORD], outputs=1)
            assert observe(fn, 0)[0] == 11
            assert observe(fn, 1)[0] == fee
            self.check_framed("sourceProgram")
        self.source.write_text(source.replace("tag(5,edit paid)", "loose<word>(edit paid)"))
        self.assert_rejected([VIVE, "check", self.source])

    def test_discarded_buffer_loan_has_one_element_type(self):
        source = """record Pair<A,B> x:A y:B derive copy forget
record Stock a:buffer<Pair<u8,u8>> b:buffer<Pair<u8,word>>
fn pick<A:integer,B:integer>(s:&Stock,i:B) -> n:A row:&buffer<Pair<A,B>>@s
  fail
fn small(s:&Stock,i:u8) -> n:u8 row:&buffer<Pair<u8,u8>>@s
  return 8,&s.a
fn large(s:&Stock,i:word) -> n:u8 row:&buffer<Pair<u8,word>>@s
  return 64,&s.b
bind pick<u8,u8> small
bind pick<u8,word> large
pub fn caller(k:word):word
  using s := Stock(..0)
  let n:u8
  n _ = match k
    0 => pick(&s,u8(1))
    _ => pick(&s,2)
  return word(n)
"""
        self.source.write_text(source)
        self.assert_rejected([VIVE, "check", self.source], "Discarded result 2", "Specify type arguments")
        fn = self.export(source.replace("pick(&s,2)", "pick(&s,u8(2))"), [WORD], outputs=1)
        assert [observe(fn, k)[0] for k in range(2)] == [8, 8]
        self.check_proofs("sourceProgram")
        self.source.write_text(source.replace("pick(&s,2)", "pick(&s,word(2))"))
        self.assert_rejected([VIVE, "check", self.source])

    def test_discarded_product_cannot_select_a_worker_type(self):
        source = """record Cell<A,B> first:A second:B derive copy forget
fn both<T:integer,U:integer>(edit bill:word) -> x:T y:U pair:Cell<T,U>
  bill += 100*T.bit_width + U.bit_width
  return T(1),U(2),Cell(T(3),U(4))
fn alt<S:integer>(edit bill:word) -> x:S y:word pair:Cell<S,u8>
  bill += S.bit_width
  return S(5),6,Cell(S(7),u8(8))
pub fn caller(k:word):word
  bill := 0
  let a b:word
  a b _ = match k == 0
{arms}
  return bill
"""
        both = "    true => both(edit bill)"
        alt = "    false => alt(edit bill)"
        for arms in ((both, alt), (alt, both)):
            body = source.format(arms="\n".join(arms))
            for code in (body, body.replace("=> alt(", "=> alt<word>("),
                         body.replace("=> both(", "=> both<word>(")):
                self.source.write_text(code)
                self.assert_rejected([VIVE, "check", self.source], "Discarded result 3", "Specify type arguments",
                                     "statement match")
            self.source.write_text(body.replace("=> both(", "=> both<word,word>("))
            self.assert_rejected([VIVE, "check", self.source])
            pinned = body.replace("=> both(", "=> both<word,u8>(")
            separate = body.replace("a b _ = match", "match").replace("=> ", "=> a b _ = ")
            retained = body.replace("y:word pair:Cell<S,u8>", "y:u8 pair:Cell<S,u8>")
            for code, fee in ((pinned, 6408), (separate, 6464), (retained, 6408)):
                fn = self.export(code, [WORD], outputs=1)
                assert observe(fn, 0)[0] == fee
                assert observe(fn, 1)[0] == 64
                self.check_framed("sourceProgram")

    def test_handler_range_between_two_frames(self):
        source = """frame Pay left:word right:word
frame Results lo:word hi:word
proc fee(edit price:word, view a b middle:word, %Results)
  price = a *% 10000 +% b *% 1000 +% middle *% 100 +% lo *% 10 +% hi
  if middle == 0 fail
proc buy(edit paid:word, %Pay, view middle:word)
  b := 9
  lo := 4
  hi := 5
  rows:word[1] := ..0
  if try edit.call(fee, rows, 0, %Pay, .., lo, hi)
    paid = rows[0]
  else
    paid = rows[0] +% 100000
pub fn caller(amount:word):word
  first := 1
  second := 2
  paid := 0
  invoke buy(paid,first,second,amount)?
  return paid
"""
        fn = self.export(source, [WORD], outputs=1)
        assert observe(fn, 3) == (12345,)
        assert observe(fn, 0) == (112045,)
        self.check_framed("sourceProgram")

    def test_linked_predicate_keeps_the_supplied_width(self):
        worker = """record Cell<T> item:T derive copy forget
fn left<T:integer,U:integer>() -> x y:T row:Cell<U>
  return 1,2,Cell<U>(4)
fn right<T:integer,U:integer>(edit bill:word,n:word) -> x:T y:U row:Cell<U>
  bill = T.bit_width *% 100 +% U.bit_width
  return T(n),2,Cell<U>(4)
pub fn caller(edit bill:word,k:word,n:word):word
  x y row := match k
"""
        arms = ["    0 => left()", "    1 => right(edit bill,n)", "    2 => u8(1),true,Cell(4)"]
        for order in (arms, arms[::-1]):
            source = worker + "\n".join(order) + "\n    _ => fail\n  return word(x)\n"
            fn = self.export(source, [c.POINTER(WORD), WORD, WORD], outputs=1)
            bill = WORD(0)
            assert observe(fn, c.byref(bill), 1, 255) == (255,)
            assert bill.value == 808
            bill, out = WORD(0), WORD(99)
            assert not fn(c.byref(bill), 1, 256, c.byref(out))
            assert (bill.value, out.value) == (808, 99)
            self.check_framed("sourceProgram")

    def test_linked_product_checks_both_receivers(self):
        source = """type Band = range<2,9,u8>
fn pair<T:integer>(edit fee:word) -> a b:T c:T[1]
  fee = T.bit_width
  return 3,4,[T(5)]
pub fn caller(k:word):word
  fee := 0
  let a:u8
  let b:word
  r := Band(3)
  a b _ = match k
    0 => pair(edit fee)
    _ => r,(if k == 1 then true else &r),[4]
  return fee
"""
        for order in (source, source.replace("a b _ =", "b a _ =").replace(
            "r,(if k == 1 then true else &r)", "(if k == 1 then true else &r),r")):
            self.source.write_text(order)
            self.assert_rejected([VIVE, "check", self.source], "common result fields")
            fn = self.export(order.replace("=> pair(", "=> pair<u8>("), [WORD], outputs=1)
            assert observe(fn, 0)[0] == 8
            self.check_framed("sourceProgram")

    def test_partial_product_keeps_caller_parameters_rigid(self):
        fn = self.export("""record Pair<T,U> first:T second:U derive copy forget
fn pair<T:integer,U:integer>(edit bill:word) -> b:U c:T[1] d:Pair<T,U>
  bill += 100 * T.bit_width + U.bit_width
  return U(2),[T(1)],Pair(T(1),U(2))
fn seeded<T:integer,U:integer>(edit bill:word,x:T) -> b:U c:T[1] d:Pair<T,U>
  return pair<T,U>(edit bill)
fn choose<T:integer,U:integer>(k:word):word
  bill := 0
  let b:T
  let c:U[1]
  b c _ = match k
    0 => pair<U,T>(edit bill)
    1 => seeded(edit bill,U(1))
    2 => seeded<U>(edit bill,U(1))
    _ => pair(edit bill)
  return bill
pub fn caller(k:word):word => choose<u16,u8>(k)
""", [WORD], outputs=1)
        for k in range(4):
            assert observe(fn, k) == (816,)
        self.check_framed("sourceProgram")

    def test_generic_loan_fixes_a_discarded_scalar(self):
        fn = self.export("""record Item price:u8
fn ticket<T:integer>(stock:&Item,edit fee:word) -> paid:T cost:&T@stock
  fail
fn byte(stock:&Item,edit fee:word) -> paid:u8 cost:&u8@stock
  fee += 8
  return 8,&stock.price
bind ticket<u8> byte
fn choose<S:integer>(k:word):word
  using a := Item(7)
  using b := Item(17)
  fee := 0
  let cost:&S
  _ cost = match k
    0 => ticket(&a,edit fee)
    _ => ticket(&b,edit fee)
  return fee + word(cost)
pub fn caller(k:word):word => choose<u8>(k)
""", [WORD], outputs=1)
        assert observe(fn, 0) == (15,)
        assert observe(fn, 1) == (25,)
        self.check_framed("sourceProgram")

    def test_loan_receiver_fixes_a_discarded_field(self):
        fn = self.export("""record Cell<T> v:T derive copy forget
record Item part:u8
fn read<T:integer>(p:&Item) -> n:&T@p c:Cell<T>
  fail
fn byte(p:&Item) -> n:&u8@p c:Cell<u8>
  return &p.part,Cell(u8(1))
bind read<u8> byte
pub fn caller(k:word):word
  using a := Item(17)
  using b := Item(19)
  let n:&u8
  n _ = match k
    0 => read(&a)
    _ => read(&b)
  return word(n)
""", [WORD], outputs=1)
        assert observe(fn, 0) == (17,)
        assert observe(fn, 1) == (19,)
        self.check_framed("sourceProgram")

    def test_held_results_need_compatible_referents(self):
        source = """type Band = range<1,31,u8>
type Area = range<0,19,u8>
fn hold<T>(x:&T):&T@x => &x
pub fn caller(k:word):word
  flag := k == 1 || k == 2
  high := Band(21)
  low := Area(17)
  sale tax := match k < 2
    false => u8(7),hold(if flag then low else high)
    true => u8(7),(if flag then &high else &flag)
  return word(tax)
"""
        self.source.write_text(source)
        self.assert_rejected([VIVE, "check", self.source], "Specify a result type")
        code = source.replace("sale tax :=", "let sale tax:word\n  sale tax =")
        fn = self.export(code, [WORD], outputs=1)
        assert [observe(fn, k)[0] for k in range(4)] == [0, 21, 17, 21]
        self.check_framed("sourceProgram")

    def test_discarded_loan_choice_shares_the_worker_width(self):
        fn = self.export("""type Low = range<0,31,u8>
type High = range<16,99,u16>
fn quote<T:integer>(edit fee:word,v:T) -> x y:T
  fee += T.bit_width
  return v,v
pub fn caller(k n:word):word
  a := Low(21)
  b := High(22)
  fee := 0
  let result:word
  on fail return fee
  result _ = match k
    0 => quote(edit fee,.(n))
    _ => u16(1),(if k == 1 then &a else &b)
  return fee + result
""", [WORD, WORD], outputs=1)
        assert observe(fn, 0, 300) == (316,)
        assert observe(fn, 0, 65536) == (0,)
        assert observe(fn, 1, 65536) == (1,)
        self.check_framed("sourceProgram")

    def test_discarded_positions_in_match_and_shared_bindings(self):
        fn = self.export("""fn triple(k:word) -> small:u8, value:word, flag:bool
  return 7, k, true
fn tick(edit seen:word):word
  seen +%= 1
  return seen
pub fn caller(k:word):word
  seen := 0
  _ base:word := tick(edit seen)
  _ next:word := match k
    0 => tick(edit seen)
    _ => 7
  _ picked _ := match k
    0 => triple(10)
    _ => 8, 20, false
  _ later _ := match k
    0 => u8(8), 20, false
    _ => triple(12)
  return seen *% 100 +% base *% 10 +% next +% picked +% later
""", [WORD])
        assert [observe(fn, k)[0] for k in (0, 1)] == [242, 149]
        self.check_framed()

    def test_inline_handler_after_argument_named_or(self):
        fn = self.export("""fn step(n:word):word => 6 / n
pub fn caller(seed:word):word
  or := seed
  or = step(or) or return 9
  return or
""", [WORD])
        assert observe(fn, 0)[0] == 9
        assert observe(fn, 2)[0] == 3
        self.check_framed()

    def test_inline_handler_preserves_successful_bindings(self):
        issue = """fn issue(n:word) -> item:owner
  guard n > 0
  owner.from item n ?
"""
        fn = self.export(issue + """fn step(n:word):word => 6 / n
pub fn caller(n:word):word
  on fail return 90
  using item := issue(n) or return 80
  x := step(n -% 1) or return 70
  guard n > 2
  let value:word
  owner.load value item 0 ?
  return value +% x
""", [WORD])
        assert [observe(fn, n)[0] for n in range(4)] == [80, 70, 90, 6]
        self.check_framed()

        fn = self.export(issue + """pub fn caller(n:word):word
  on fail return 90
  using on fail item := issue(n) or return 80
  guard n > 1
  drop(item)
  return n
""", [WORD])
        assert [observe(fn, n)[0] for n in range(3)] == [80, 90, 2]
        self.check_framed()

        fn = self.export(issue + """fn prepare(n:word) -> item:owner ! reason:word
  let or fail:word
  or, fail = n, 80
  on fail fail 90
  using on fail item = issue(or) or fail fail
  guard n != 1

pub fn caller(n:word):word
  or return:word := n
  if !try invoke prepare(or, item, why) return why
  using item
  return item[0] +% return
""", [WORD])
        assert [observe(fn, n)[0] for n in range(4)] == [80, 90, 4, 6]
        self.check_framed("sourceOwnership")

    def test_lexical_scope_without_a_worker(self):
        fn = self.export("""fn issue(n:word) -> item:owner
  owner.from item n ?
pub fn caller(n:word):word
  chosen := n
  foreground := 0
  scope
    chosen := chosen +% 1
    using item := issue(chosen)
    scope
      foreground = chosen
    scope
      valid := foreground in 0..8
      guard valid
  return chosen +% foreground
""", [WORD])
        assert observe(fn, 4)[0] == 9
        self.check_framed()
        for body in ("scope\n    return 1\n  else\n    return 0",
                     "scope\n    n := foreground worker()\n    return n"):
            self.source.write_text("fn worker():word => 1\npub fn caller():word\n  " + body + "\n")
            self.assert_rejected([VIVE, "check", self.source], "spawn")

    def test_scoped_closure_authority(self):
        fn = self.export("""fn in(n:word):word => n
pub fn caller(n:word):word !{spawn}
  launch := fn(x:word):word !{spawn}
    scope
      h := spawn in(x)
      other := foreground in(x)
      first := await h
      return first +% other
  return launch(n)
""", [WORD])
        assert observe(fn, 4)[0] == 8
        self.check_framed()

    def test_discarded_assignment_positions(self):
        fn = self.export("""fn triple(k:word) -> small:u8, value:word, flag:bool ! small
  small = 7
  guard k < 9
  return 7, k, true
fn tick(edit seen:word):word
  seen +%= 1
  return seen
pub fn caller(k:word) -> score:word
  _ score _ = triple(2)
  on fail return score
  _ score _ = match k
    0 =>
      score := 4
      yield word(8), score, false
    _ => triple(k)
  _ score = tick(edit score), score
""", [WORD])
        assert [observe(fn, k)[0] for k in (0, 6, 9)] == [5, 7, 2]
        self.check_framed()
        export = [NATIVE, "export", self.source, "caller", "vive_caller"]
        self.source.write_text(self.source.read_text() + "  return _\n")
        self.assert_rejected(export, "unknown place '_'")
        self.source.write_text("""resource Job id:word
fn issue(x:word) -> item:Job, value:word
  return Job(x), x
pub fn caller(x:word) -> value:word
  _ value = issue(x)
""")
        self.assert_rejected(export, "must be vacant")

    def test_await_widens_the_completed_scalar(self):
        fn = self.export("""fn next(n:u8):u8 => n +% 1
pub fn caller(n:u8) -> result:word !{spawn}
  scope
    child := spawn next(n)
    result = await child
    return
  else return 99
""", [c.c_uint8], outputs=1)
        assert [observe(fn, n)[0] for n in (3, 255)] == [4, 0]
        self.check_framed()

    def test_discarded_task_output(self):
        fn = self.export("""fn pair(k:word) -> first last:word
  return k, k + 1
pub fn caller(k:word) -> result:word !{spawn}
  scope
    child := spawn pair(k)
    _ result = await child
    return
  else return 0
""", [WORD])
        assert observe(fn, 2)[0] == 3
        self.check_framed()

    def test_scoped_unnamed_owners(self):
        fn = self.export("""fn issue(n:word) -> item:owner
  owner.from item n ?
pub fn caller(n:word):word
  using _ := issue(n)
  using _:owner := issue(n)
  return n
""", [WORD])
        assert observe(fn, 3)[0] == 3
        self.check_framed()

    def test_match_shared_initializer_and_update(self):
        source = """fn bump(edit n:word):word
  n = n +% 1
  return n
pub fn caller(k:word):word
  calls := 0
  x y:word := match bump(edit calls)
    1 => 3
    _ => 9
  x y = match k
    1 => x, bump(edit x)
    _ =>
      x := k
      yield x, y
  place last = x
  let saved:word
  last saved = 0, x
  x = saved
  x y = if k == 0 then y else x, x +% y
  return calls *% 100 +% x *% 10 +% y
"""
        fn = self.export(source, [WORD])
        assert [observe(fn, k)[0] for k in range(3)] == [133, 137, 125]
        self.check_framed()
        self.source.write_text(source.replace("let saved:word\n  last saved = 0, x\n  x = saved", "last x = 0, x"))
        self.assert_rejected([VIVE, "check", self.source], "1 ('last')", "2 ('x')", "overlap")

    def test_call_overwrites_match_results(self):
        fn = self.export("""resource Job n:word
fn step(take job:Job, y:word) -> next:Job, score:word
  unpack job x
  guard x < y
  return Job(y), x +% 1
pub fn caller(k:word):word
  job rank := match k
    0 => Job(2), 6
    _ => Job(7), 3
  job rank = step(move job, rank)
  unpack job n
  return n *% 10 +% rank
""", [WORD])
        assert observe(fn, 0)[0] == 63
        out = WORD(99)
        assert not fn(1, c.byref(out), None, None)
        assert out.value == 99
        self.check_framed("sourceOwnership")

    def test_match_values(self):
        source = """fn check(edit n:word) -> value:word ! rejected:word
  n +%= 1
  if n >= 4 fail n
  return n
pub fn caller(key:word):word
  n := key
  value := match try check(edit n)
    err(x) => x
    ok(v) =>
      if v == 1 yield fail
      if v == 2 return n
      yield v +% 7
  n = match n
    0 | 3 => 20
    3 | 4 => 30
    _ => n
  return value +% n
"""
        fn = self.export(source, [WORD])
        assert [observe(fn, k)[0] for k in (1, 2, 3, 4)] == [2, 30, 34, 10]
        out = WORD(99)
        assert not fn(0, c.byref(out), None, None)
        assert out.value == 99
        self.check_framed()
        for missing, reason in (("    _ => n", "final '_' arm"),
                                ("      yield v +% 7", "must yield")):
            self.source.write_text(source.replace(missing, ""))
            self.assert_rejected([VIVE, "check", self.source], reason)

    def test_yield_array_with_open_field(self):
        fn = self.export("""record Row yield:array<word,2> derive copy forget
pub fn caller(key:word):word
  source := Row([2, 3])
  place source(yield)
  yield[0] = 7
  pair:array<word,2> := match key
    1 => [yield[1], yield[0]]
    _ =>
      yield [yield[0], yield[1]]
  return pair[0] *% 10 +% pair[1]
""", [WORD])
        assert [observe(fn, k)[0] for k in (0, 1)] == [73, 37]
        self.check_framed()

    def test_match_updates_resident(self):
        fn = self.export("""record Cell count:word keep:word derive copy forget
fn step(edit x:word):word
  prior := x
  x += 1
  return prior
pub fn caller(key:word):word
  cells:Cell[2] := ..0
  x := key
  cells[x].count = match step(edit x)
    0 => 5
    1 =>
      place keep = cells[1].keep
      keep = match key
        1 => 3
        _ => 0
      yield x
    _ => return 9
  return 10 * cells[0].count + 100 * cells[1].count + cells[1].keep
""", [WORD])
        assert [observe(fn, key)[0] for key in range(3)] == [50, 203, 9]
        self.check_framed()

    def test_match_updates_byte_field(self):
        fn = self.export("""pub fn caller(edit row:mutbytes, i:word):word
  x := i
  row.u16le[x] = match i
    0 =>
      x += 1
      yield 0x4719
    1 => 0x9340
    2 => fail
    _ => 3
  return row[i*2+1]
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 4)()
        assert [observe(fn, data, 4, i)[0] for i in (0, 1)] == [0x47, 0x93]
        out = WORD(99)
        for i in (2, 3):
            assert not fn(data, 4, i, c.byref(out), None, None)
            assert bytes(data) == bytes([0x19, 0x47, 0x40, 0x93]) and out.value == 99
        self.check_framed()

    def test_nested_yield(self):
        fn = self.export("""pub fn caller(key:word):word
  return match key < 5
    true =>
      match (key + 1)
        1 => yield 3
        _ =>
          yield match key
            2 | 4 => 7
            _ => 1
    false => key - 5
""", [WORD])
        assert [observe(fn, k)[0] for k in range(6)] == [3, 1, 7, 1, 7, 0]
        self.check_framed()

    def test_match_contextual_names(self):
        fn = self.export("""fn try(n:word):word => n
fn parallel(n:word):word => n
pub fn caller(n:word):word
  match try(n)
    0 => return 11
  match parallel(n)
    1 => return 22
    _ => return 33
""", [WORD])
        assert [observe(fn, n)[0] for n in range(3)] == [11, 22, 33]
        self.check_framed()

    def test_matched_worker_temporaries(self):
        fn = self.export("""mobile record Job id:word
fn finish(take j:Job):word
  unpack j x
  return x
pub fn caller(n:word):word !{spawn}
  match parallel finish(Job(n)) | finish(Job(n + 1))
    unstarted => return 0
    ok(_), err => fail
    err, ok(_) => fail
    err, err => fail
    ok(a), ok(b) => return a +% b
""", [WORD])
        assert observe(fn, 4)[0] == 9
        out = WORD(99)
        assert not fn(2**64 - 1, c.byref(out), None, None)
        assert out.value == 99
        self.check_framed()

    def test_matched_resident_window(self):
        source = """fn mark(edit b:mutbytes, row:word):word
  b[0] = 7
  guard row == 0
  return b.len

fn next(edit i:word):word
  old := i
  i +%= 1
  return old

pub fn caller(row offset:word):word
  rows:u8[4][2] := ..0
  i := row
  on fail return 100 +% i
"""
        matched = """  match try mark(edit rows[i][offset,2], next(edit i))
    ok(n) => return n
    err => return 10 +% word(rows[row][offset])
"""
        physical = """  if try invoke mark(edit rows[i][offset,2], next(edit i), n)
    return n
  return 10 +% word(rows[row][offset])
"""
        for body in (matched, physical):
            fn = self.export(source + body, [WORD, WORD])
            assert observe(fn, 0, 2)[0] == 2
            assert observe(fn, 1, 2)[0] == 17
            assert observe(fn, 1, 3)[0] == 102
            assert observe(fn, 2, 2)[0] == 103
            self.check_framed("sourceResidentEdit", "sourceOwnership")

    def test_matched_refusal(self):
        source = """resource Job id:word

fn classify(take job:Job, reject:word) -> accepted:word ! reason:word, job
  if reject != 0
    reason = reject
    fail
  unpack job accepted

pub fn caller(reject:word):word
  let offer:Job
  n := 40
  pack offer n
  match try classify(move offer, reject)
    err(code, recovered) =>
      unpack recovered n
      return n +% code
    ok(id) => return id
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 0)[0] == 40
        assert observe(fn, 2)[0] == 42
        self.check_framed()
        for old, new, reason in [
            ("ok(id) => return id", "", "missing exit arm"),
            ("ok(id) => return id", "ok(id) => return code", "code"),
            ("err(code, recovered)", "err(code)", "binding for each field"),
        ]:
            self.source.write_text(source.replace(old, new))
            self.assert_rejected([VIVE, "check", self.source], reason)

    def test_repeated_result(self):
        source = """places: word
arithmetic wrapping
record Item value derive copy forget
fn item(value):Item => .(..)
fn amount row:Item => row.value
fn read_small(i):word
  guard i < 3
  return i + 1

pub fn caller n -> sum accepted refused
  sum accepted refused = ..0
  for i in ..n
    if !try invoke read_small(i, part)
      refused += 1
      part = 0
    else accepted += 1
    sum += amount(item(part))
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 5) == (6, 3, 2)
        self.check_framed()
        src = self.work / "bad.vive"
        for bad, reason in [
            (source.replace("refused += 1", "refused += part"), "not definitely live"),
            (source.replace("  for i", "  part := 9\n  for i"), "must be vacant"),
        ]:
            src.write_text(bad)
            self.assert_rejected([NATIVE, "export", src, "caller", "vive_caller"], reason)

    def test_partial_result_updates(self):
        fn = self.export("""places: word
methods pair
fn pair(val key) -> low high ! low
  low = key
  guard key < 8
  high = key +% 1
pub fn caller key -> hits low high
  hits low high = 0 91 92
  on fail return hits low high
  keys:word[2] := .(key key)
  low high = keys[0].pair()
  hits +%= 1
  low high = pair(high)
  hits +%= 1
  low high = pair(high +% 1)
  hits +%= 1
""", [WORD])
        assert observe(fn, 1) == (3, 4, 5)
        assert observe(fn, 5) == (2, 8, 7)
        assert observe(fn, 7) == (1, 8, 8)
        assert observe(fn, 8) == (0, 8, 92)
        self.check_framed()

    def test_vacant_tuple_paths(self):
        fn = self.export("""places: word
record Pair low high:word derive copy forget
fn split k -> low high
  low high = k, k +% 1
fn choose k -> low high
  if (k & 1) != 0
    invoke split(k, ..)?
    return
  invoke split(0, ..)?
fn advance(edit row:Pair)
  place row(..)
  low high = split(high)
fn accumulate(n):word
  sum := 0
  for i in ..n
    low high := split(i)
    high++
    sum += low + high
  return sum
pub fn caller seed -> first second third
  let low high
  k := seed +% 1
  invoke choose(..)?
  row := Pair(low high)
  advance(edit row)
  return accumulate(low), row.low, row.high
""", [WORD])
        assert observe(fn, 2) == (12, 4, 5)
        assert observe(fn, 3) == (0, 1, 2)
        self.check_framed()

    def test_result_selection(self):
        source = """places: word
record Cell<T> low:T derive copy forget
type Selected<B> = B
record Packet cell:Cell<u8> derive copy forget

fn advance edit clock -> c:Cell<u8>
  clock += 1
  guard clock > 1
  return .(u8(clock))

fn digits a b c -> total => 100 * a + 10 * b + c
fn saved<T>(value:T) -> c:Selected<Cell<T>> => .(value)
fn lend data:bytes -> part:bytes@data => data[..]
fn borrow p:&Packet -> row:&Packet@p => &p
fn octet c:&Cell<u8> -> value:u8 => c.low

fn advance_row edit clock, data:bytes -> order byte successor
  n := digits(clock, advance(edit clock).low, clock)
  while clock < data.len && advance(edit clock).low < data.len
    continue
  item := lend(data)[clock & 1]
  p := Packet(Cell<u8>(u8(clock)))
  field := octet(&borrow(&p).cell)
  next := 1 + saved(field).low
  return n, item, next

pub fn caller val clock, data:bytes -> order byte successor
  if try invoke advance_row(..) return
  return clock, 0, 0
"""
        fn = self.export(source, [WORD, BYTE, c.c_size_t])
        self.check_framed()
        values = (c.c_uint8 * 2)(7, 8)
        assert observe(fn, 2, values, 2) == (233, 8, 4)
        longer = (c.c_uint8 * 6)(7, 8)
        assert observe(fn, 2, longer, 6) == (233, 7, 7)
        assert observe(fn, 0, values, 0) == (1, 0, 0)
        assert observe(fn, 2, values, 1) == (3, 0, 0)
        assert observe(fn, 254, values, 2) == (255, 0, 0)

    def test_call_assignment(self):
        fn = self.export("""places: word
record Meter peak:word seen:word derive copy forget
fn sample(edit m:Meter):word
  m.peak += 1
  m.seen += 1
  return m.seen

fn offer(peak step limit):word
  guard step <= limit
  return peak + step

fn apply(edit m:Meter, limit:word)
  m.peak .= offer(sample(edit m), limit)

pub fn caller limit -> peak seen accepted
  m := Meter(7 2)
  accepted = 0
  if try apply(edit m, limit) then accepted = 1
  peak seen = m.peak m.seen
  peak .= max(limit)
  seen .= min(limit)
""", [WORD])
        assert observe(fn, 2) == (8, 2, 0)
        assert observe(fn, 3) == (10, 3, 1)
        assert observe(fn, 12) == (12, 3, 1)
        self.check_framed()

    def test_indexed_call_assignment(self):
        fn = self.export("""places: word
fn next(edit i):word
  before := i
  i += 1
  return before

fn pair x y => x + y

pub fn caller initial -> sum other cursor
  buckets:word[2] := ..0
  buckets[0] = 7
  buckets[1] = 9
  i := initial
  buckets[i16(next(edit i))] .= pair(next(edit i))
  at := initial
  buckets[at] .= pair(next(edit at) + 1)
  sum other cursor = buckets[0] buckets[1] i
""", [WORD])
        assert observe(fn, 0) == (9, 9, 2)
        assert observe(fn, 1) == (7, 13, 3)
        self.check_framed()

    def test_returned_word_operations(self):
        fn = self.export("""places: word
fn packed(a b):word
  return lane.add(a,b,8)
fn leading(value):word
  return clz(value)
pub fn caller a b -> sum zeros physical
  sum = packed(a,b)
  zeros = leading(a)
  lane.add(physical,a,b,8)
""", [WORD, WORD])
        assert observe(fn, 0x1FF, 1) == (0x100, 55, 0x100)

    def test_returned_results(self):
        source = """places: word
record Row first last derive copy forget
fn row(first last):Row
  return .(..)
fn last(take read:Row):word
  using read
  return read.last
fn item data:bytes<u16le> pos -> sample ! sample
  sample = 99
  if data.len == 0 fail
  sample = data[pos]
methods load_item
fn load_item(data:bytes<u16le> pos):word
  return item(..)
fn lookup(data:bytes<u16le> pos):word
  return data.load_item(pos)
fn bounded(value):word
  return min(value, 2000)
fn pair_of(first last):Row
  return Row(first, bounded(last))
pub fn caller data:bytes<u16le> pos -> a b c
  if !try invoke lookup(data, pos, value) return ..0
  pair := row(pos value)
  limited := pair_of(pos, last(move pair))
  return last(move limited), pos, 1
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD])
        self.check_framed()
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
        assert observe(fn, data, len(data), 1) == (1027, 1, 1)
        assert observe(fn, data, len(data), 2) == (0, 0, 0)
        assert observe(fn, data, 0, 0) == (0, 0, 0)
        data[3] = 255
        assert observe(fn, data, len(data), 1) == (2000, 1, 1)
        for ty in ("f32", "f64"):
            self.source.write_text(f"pub fn caller(x y:{ty}):{ty}\n  return x + y\n")
            self.check_framed()
        entry = "fn missing(data:bytes<u16le> pos):word\n"
        for body in ("  item(data pos answer)", "  invoke item data pos answer ?", "  if pos != 0\n    data[pos]"):
            file = self.work / "bad.vive"
            file.write_text(source + entry + body + "\n")
            self.assert_rejected([VIVE, "check", file])

    def test_returned_float_and_mask(self):
        fn = self.export("""places: word
codes Signal
  Idle Retry=6
fn root(x:f64):f64
  return sqrt(x)
fn linear(x y:f64):f64
  return fma(x,y,1.0)
fn flags():word
  return maskof(Signal, Retry)
fn scale():f64
  return static(sqrt(4))
pub fn caller n -> root_bits linear_bits mask
  x:f64 := f64(n)
  a:f64 := root(x)
  b:f64 := linear(x,scale())
  return a.bits, b.bits, flags()
""", [WORD])
        # Binary64 encodings of 3 and 19, followed by the Retry mask.
        assert observe(fn, 9) == (0x4008000000000000, 0x4033000000000000, 64)
        self.check_framed()

    def test_ordered_value(self):
        source = (HERE / "ordered_value.vive").read_text()
        fn = self.export(source, [WORD, WORD])
        self.check_framed()
        assert observe(fn, 1, 99) == (33, 2, 1)
        assert observe(fn, 0, 7) == (22, 3, 1)
        assert observe(fn, 0, 0) == (11, 3, 1)
        assert observe(fn, 99, 7) == (0, 1, 0)
        assert observe(fn, 3, 7) == (0, 2, 0)
        for body in ("x", "x + 1", "x != 0 => 7", "match x\n    0 => 1"):
            self.source.write_text("pub fn caller(x:word):word\n  " + body + "\n  return 2\n")
            self.assert_rejected([VIVE, "check", self.source])

    def test_ordered_assignment(self):
        source = (HERE / "ordered_assignment.vive").read_text()
        update = self.export(source, [WORD])
        self.check_framed()
        assert observe(update, 0) == (17, 3, 1)
        assert observe(update, 1) == (17, 5, 0)
        assert observe(update, 4) == (13, 3, 1)
        assert observe(update, 7) == (99, 5, 1)
        assert observe(update, 8) == (17, 7, 0)
        assert observe(update, 16) == (81, 3, 1)
        assert observe(update, 24) == (115, 7, 1)

    def test_indexed_assignment(self):
        index = self.export("""places: word
fn store(edit cells:word[1], i, flag)
  static for n in [1 2]
    if flag == n then cells[i] = 22 + n
  if (flag ==
      3) then cells[i] |= 2
pub fn caller i flag -> cell accepted extra
  cells:word[1] := ..0
  cells[0] = 5
  status := 0
  if try `store`(edit cells, i, flag)
    status = 1
  return cells[0], status, 9
""", [WORD, WORD])
        self.check_framed()
        assert observe(index, 1, 0) == (5, 1, 9)
        assert observe(index, 1, 1) == (5, 0, 9)
        assert observe(index, 0, 1) == (23, 1, 9)

        assert observe(index, 0, 2) == (24, 1, 9)
        assert observe(index, 0, 3) == (7, 1, 9)
        assert observe(index, 1, 3) == (5, 0, 9)

    def test_positional_groups(self):
        fn = self.export("""module groups
fn pair(n step:word) -> low high:word
  return n, n +% step
pub fn caller(n:word) -> first other saved:word
  a b := pair(n 3)
  a b = b a
  return a b n
""", [WORD])
        assert observe(fn, 8) == (11, 8, 8)
        self.check_framed()

    def test_early_exits(self):
        fn = self.export("""places: word
pub fn caller n target -> position stop, kind=0
  cap := fn(value:word) -> limit:word
    if value > 8 return 8
    return value
  end := cap(n)
  for i in ..end
    match i
      2 => if target == 77 return i, end, 9
      _ =>
        if i == target return i, end
  return end end 1
""", [WORD, WORD])
        self.check_framed()
        assert observe(fn, 12, 77) == (2, 8, 9)
        assert observe(fn, 6, 4) == (4, 6, 0)
        assert observe(fn, 3, 2) == (3, 3, 1)

    def test_refusal_branch(self):
        source = """places: word
record Diagnostic reason:word derive copy forget
fn accept(take ticket:owner, mode) -> a b ! ticket, error:Diagnostic
  on fail error = Diagnostic(7)
  guard mode != 0
  a = ticket[0]
  drop ticket
  b = mode
fn consume(mode) -> x y ! x y
  x y = mode, 41
  guard mode != 0
pub fn caller(mode) -> left right seen
  let ticket:owner
  owner.from ticket 13 ?
  reason := 23
  if !try invoke accept(move ticket, mode, first, second, error)
    place error.reason
    on fail drop(ticket)
    left = ticket[0]
    drop ticket
    right = reason
  else
    left right = first, second
  if !try invoke consume(mode, x, y) return left, right, x +% y +% reason
  return left, right, x +% reason
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 0) == (13, 7, 64)
        assert observe(fn, 2) == (13, 2, 25)
        self.check_framed()

    def test_tuple_ranges(self):
        source = """places: word

fn mixed(tag) -> small:u8, value:f64, mark
  return ..0, tag

record Pair first second:word derive copy forget
record Envelope pair:Pair derive copy forget

fn unpack(envelope:&Envelope) -> first second
  return ..envelope.pair

fn decline(tag) -> left right ! left right
  fail ..6

pub fn caller(data:bytes, mode) -> a b c
  first second last := 17, ..2
  first second last = ..3, first
  if mode == 1
    small value mark := mixed(mode)
    return word(small), value.bits, mark
  if mode == 2 return ..0, data[0]
  if mode == 3
    low, high := ..-0.0
    return low.bits, high.bits, mode
  if mode == 5
    let left right
    if try invoke decline(mode, left, right)
      return ..0
    return left, right, mode
  if mode == 6
    envelope := Envelope(Pair(25,31))
    first second last = ..envelope.pair, first
    left, right := unpack(envelope)
    return first +% left, second +% right, last
  if mode == 7
    envelope := Envelope(Pair(7,11))
    row := Pair(0,0)
    row.first, row.second = ..envelope.pair
    envelope.pair.first, envelope.pair.second = envelope.pair.second, envelope.pair.first
    row.first, last = unpack(envelope)
    return row.first, row.second, last
  match mode
    4 => return 1, ..9
    _ => return first, second, last
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD])
        self.check_framed()
        data = (c.c_uint8 * 1)(42)
        expected = [(3, 3, 17), (0, 0, 1), (0, 0, 42), (1 << 63, 1 << 63, 3), (1, 9, 9), (6, 6, 5), (50, 62, 3), (11, 11, 7)]
        for mode, row in enumerate(expected):
            assert observe(fn, data, 1, mode) == row
        # The failing final operand leaves every output vacant.
        values = [WORD(i) for i in [12, 34, 56]]
        assert not fn(data, 0, 2, *(c.byref(v) for v in values))
        assert [v.value for v in values] == [12, 34, 56]

        path = self.work / "bad.vive"
        for invalid, message in [("..1, ..2", "one forwarded argument range"), ("..256, 0.0, tag", "outside u8")]:
            path.write_text(source.replace("..0, tag", invalid))
            check = [NATIVE, "export", path, "caller", "vive_caller"]
            self.assert_rejected(check, message)

    def test_result_cells(self):
        fn = self.export("""places: word
fn order x y -> first last ! first last
  first last = x y
  if x < y return first last
  first last = last first
  fail first last
pub fn caller x y -> ok a b
  if try invoke order(x y first last) return 1 first last
  return 0 first, last + 1
""", [WORD, WORD])
        assert observe(fn, 2, 7) == (1, 2, 7)
        assert observe(fn, 7, 2) == (0, 2, 8)
        self.check_framed()

    def test_tuple_columns(self):
        fn = self.export("""places: word
record Pair lo hi derive copy forget
fn step n => n +% 1
fn visit edit n, valid -> next
  guard valid != 0
  n +%= 1
  next = n
fn revise edit x y count, active
  x y = visit(edit count, each
    [static for valid in [1 active] => valid])
pub fn caller each:bytes active -> x y count
  let p q:word
  p q = each[0], each [1]
  lo hi := step(each [p q])
  lo = step(lo)
  a b := Pair(each [lo hi] each [1 2])
  x y = each [static for item in [a b] => item.lo +% each [a.hi b.hi]]
  x y = each [y x]
  count = 0
  if active == 2
    on fail
      first := step(count)
      count +%= step(first)
      goto again
    again:
    guard y <= count
    return
  if !try revise(edit x y count, active) return
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 2)(7, 13)
        assert observe(fn, data, 2, 0) == (16, 10, 1)
        assert observe(fn, data, 2, 1) == (1, 2, 2)
        assert observe(fn, data, 2, 2) == (16, 10, 14)
        self.check_framed()

        source = self.source
        for expr, diagnostic in [
            ("each [1 2] + each [1 2 3]", ":3:22: S_SYNTAX: expected 2 cells in 'each', found 3"),
            ("each [static for i in ..1 => i]", ":3:15: S_SYNTAX: expected at least two selected column operands"),
            ("each [1 18446744073709551616]", ":3:17: S_SYNTAX: integer does not fit in a word"),
        ]:
            source.write_text(f"places: word\npub fn caller n -> x y\n  x y = {expr}\n")
            self.assert_rejected([NATIVE, "export", source, "caller", "vive_caller"], diagnostic)

    def test_return_order(self):
        fn = self.export("""places: word
fn bump edit pos -> result
  result = pos
  pos +%= 1
pub fn caller val n -> pos result input
  pos = n
  return pos, bump(edit pos), pos
""", [WORD])
        assert observe(fn, 5) == (5, 5, 6)
        self.check_framed()

    def test_partial_tuple(self):
        fn = self.export("""places: word
fn accept n -> next
  guard n != 0
  return n + 1
fn revise edit x y z, n
  x y z = z, accept(n), x
pub fn caller n -> a b d
  a b d = 1 2 3
  if !try revise(edit a b d, n) return
  return d, b +% 2, a
""", [WORD])
        assert observe(fn, 0) == (1, 2, 3)
        assert observe(fn, 4) == (1, 7, 3)
        self.check_framed()


if __name__ == "__main__":
    unittest.main()
