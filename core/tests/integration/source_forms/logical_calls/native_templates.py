"""Native template substitution and table lookup."""
import ctypes as c
import subprocess
import unittest

from caller import BYTE, Caller, NATIVE, OUT, VIVE, WORD, observe


class NativeTemplates(Caller):
    def test_literal_name_suffix_survives_a_later_selection(self):
        fn = self.export("""fn readtail():word => 11
fn read2():word => 22
static for (root,tail) in [(read,2)]
  fn together():word => {root}tail()
static for tail in [2]
  pub fn caller() -> early late pieces:word
    early = together()
    static for root in [read]
      late = {root}tail()
      pieces = {root}{tail}()
""", [])
        self.assertEqual(observe(fn), (11, 11, 22))

    def test_static_integer_in_bare_operands(self):
        fn = self.export("""fn next(width:word):word => width +% 1
static for label T in [byte u8, half u16]
  static bits := T.bit_width
  static for cell in [bits]
    fn {label}_width(n:word) -> answer:word
      let raised:word
      invoke next cell raised ?
      plain := cell
      select.eq answer n bits raised plain
pub fn caller(n:word) -> first second high:word
  first = byte_width(n)
  second = half_width(n)
  static piece := i8.min.bits[4,4]
  static for item in [piece]
    high = item
""", [WORD])
        self.assertEqual(observe(fn, 8), (9, 16, 8))
        self.assertEqual(observe(fn, 16), (8, 17, 8))
        self.check_framed("sourceProgram")

    def test_workers_distinguish_their_input_and_both_files(self):
        (self.work / "provider.vive").write_text("""type T = u8
record Info repr C bit_width:word derive copy forget
fragment Width(place dst)
  dst = T.bit_width
pub fragment Make(place row, place client, place library, operand:word)
  f := fn(T:Info) -> stored supplied:word
    return T.bit_width, operand
  g := fn(T:Info) -> n:word
    expand Width(n)
  row client = f(Info(23))
  library = g(Info(99))
""")
        fn = self.export("""import provider (Make)
type T = u16
pub fn caller() -> stored supplied own:word
  expand Make(stored,supplied,own,T.bit_width)
""", [])
        self.assertEqual(observe(fn), (23, 16, 8))
        self.check_framed("sourceProgram")

    def test_a_stored_worker_inherits_the_interface_lender(self):
        source = """interface Read
  fn get(self:&Self, item other:&owner):&owner@other
fragment Compute(place dst)
  using f:Read := fn
    return &other
  using a := owner.from(11)
  using b := owner.from(19)
  using loan := f.get(&a,&b)
  dst = loan[0]
pub fn caller() -> dst:word
  expand Compute(dst)
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (19,))
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("return &other", "return &item"))
        self.assert_rejected([VIVE, "check", self.source], "must derive")

    def test_adjacent_worker_groups_keep_type_inputs_and_bind_roles(self):
        fn = self.export("""fragment Compute(place dst, syntax Ty, syntax y)
  f := fn(x:{Ty} y:{Ty}) -> a:Ty b:Ty
    a = x +% y
    b = 7
  first second := f(4,9)
  dst = first +% second
pub fn caller() -> out:word
  expand Compute(out,word,41)
""", [])
        self.assertEqual(observe(fn)[0], 20)
        self.check_framed("sourceProgram")

    def test_qualified_index_after_local_return_type(self):
        fn = self.export("""codes Slot = Pick=1
fn add(item:word):word => item +% 10
pub fn caller() -> selected left right:word
  n:word[2] := [3,17]
  read := fn():word => add(n[Slot::Pick])
  return read(), n[0], n[1]
""", [])
        self.assertEqual(observe(fn), (27, 3, 17))
        self.check_framed("sourceProgram")

    def test_the_inner_column_supplies_a_worker_result_lender(self):
        source = """record Job value:word derive copy forget
fragment Select(place dst, place a, place b)
  static for peer in [a]
    static for peer in [b]
      f := fn(x:word) -> r:&word@b
        return &peer.value
      q := f(0)
      ref.word(dst,q)
      drop(q)
pub fn caller() -> answer:word
  x := Job(11)
  y := Job(23)
  i:&Job := &x
  j:&Job := &y
  expand Select(answer,i,j)
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (23,))
        self.source.write_text(source.replace("@b", "@a"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive from")

    def test_a_defaulted_place_retains_its_lender_through_a_relay(self):
        source = """record Job value:word derive copy forget
fragment Read(place out, place target, place a, place b)
  f := fn(x:word) -> r:&word@target
    return &b.value
  q := f(0)
  ref.word(out,q)
  drop(q)
fragment Issue(place out, place a, place b, place target=b)
  expand Read(..)
pub fn caller() -> answer:word
  x := Job(11)
  y := Job(17)
  i:&Job := &x
  j:&Job := &y
  expand Issue(answer,i,j)
"""
        for lender, other, value in (("b", "a", 17), ("a", "b", 11)):
            with self.subTest(lender=lender):
                body = source.replace("target=b", "target=" + lender)
                accepted = body.replace("&b.value", "&" + lender + ".value")
                self.assertEqual(observe(self.export(accepted, [], outputs=1)), (value,))
                self.check_framed("sourceProgram")
                self.source.write_text(body.replace("&b.value", "&" + other + ".value"))
                self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive from")

    def test_a_relay_edits_only_the_selected_field(self):
        source = """record Pair Cost_One:u8[1] Cost_Three:u8[1] derive copy forget
fragment Write(place pair, syntax tag)
  pair.Cost_{tag}[0] = 71
fragment Relay(place pair, syntax column, syntax tag=column)
  expand Write(..)
pub fn caller() -> first second kept:word
  pair := Pair([11],[9])
  held:bytes := pair.Cost_HELD[..]
  static for key in [Three]
    expand CALL
  return word(pair.Cost_One[0]), word(pair.Cost_Three[0]), word(held[0])
"""
        for call, held, edited, expected in [
            ("Write(pair,One)", "Three", "One", (71, 9, 9)),
            ("Relay(pair,key)", "One", "Three", (11, 71, 11)),
        ]:
            with self.subTest(call=call):
                caller = source.replace("CALL", call)
                self.assertEqual(observe(self.export(caller.replace("HELD", held), [])), expected)
                self.source.write_text(caller.replace("HELD", edited))
                self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read")

    def test_nested_columns_select_the_inner_byte_index(self):
        fn = self.export("""fragment Edit(place dst, place left, place right)
  static for slot in [left]
    static for slot in [right]
      dst[slot] = 65
pub fn caller(edit dst:mutbytes, i j:word):word
  expand Edit(dst,i,j)
  return dst[j]
""", [BYTE, c.c_size_t, WORD, WORD], outputs=1)
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
        self.assertEqual(observe(fn, data, len(data), 1, 3), (65,))
        self.assertEqual(list(data), [1, 2, 3, 65, 5])

    def test_selected_byte_layout_and_price_are_independent(self):
        source = """codes Fee = Left=7 Middle=13
type Lane_Left = bytes<u8>
type Lane_Middle = bytes<u32le>
fragment Put(place dst, syntax label, syntax price=label)
  dst.Lane_{label}[0] = word(Fee::{price})
fragment Write(place dst, syntax field)
  static for key in [Left]
    expand Put(dst,fieldEXTRA)
pub fn caller(edit dst:mutbytes):word
  static for key in [Middle]
    expand Write(dst,key)
  return word(dst[0])
"""
        for extra, price in (("", 13), (",key", 7)):
            with self.subTest(extra=extra):
                fn = self.export(source.replace("EXTRA", extra), [BYTE, c.c_size_t], outputs=1)
                data = (c.c_uint8 * 4)(17, 34, 51, 68)
                self.assertFalse(fn(data, 1, c.byref(WORD())))
                self.assertEqual(list(data), [17, 34, 51, 68])
                self.assertEqual(observe(fn, data, 4), (price,))
                self.assertEqual(list(data), [price, 0, 0, 0])
                self.check_framed("sourceProgram")

    def test_a_field_label_and_a_runtime_value_can_share_a_name(self):
        fn = self.export("""record Row first alternate:word derive copy forget
codes Fee = first=3 alternate=7
type Lane_first = bytes<u32le>
type Lane_alternate = bytes<u8>
fragment Put(place dst, syntax key, value:word, rate:word=word(Fee::{key}))
  row := Row(0,0)
  held := &row.alternate
  row.{key} = value
  dst.Lane_{key}[0] = rate +% row.first +% word(held)
pub fn caller(edit dst:mutbytes):word
  first := 13
  static for name in [first]
    expand Put(dst,name,first)
  return word(dst[0])
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 4)(17, 34, 51, 68)
        self.assertFalse(fn(data, 1, c.byref(WORD())))
        self.assertEqual(list(data), [17, 34, 51, 68])
        self.assertEqual(observe(fn, data, 4), (16,))
        self.assertEqual(list(data), [16, 0, 0, 0])
        self.check_framed("sourceProgram")

    def test_relayed_width_preserves_the_other_bytes(self):
        fn = self.export("""type Wide = bytes<u64be>
type Narrow = bytes<u16le>
fragment Edit(place data, syntax layer=Narrow)
  data.{layer}[0] = 513
fragment Send(place data, syntax layer)
  expand Edit(..)
pub fn caller(edit data:mutbytes):word
  expand Send(data,Wide)
  return 0
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 8)(*b"ABCDEFGH")
        self.assertEqual(observe(fn, data, len(data)), (0,))
        self.assertEqual(bytes(data), b"\x01\x02CDEFGH")

    def test_relayed_tuple_columns_and_layout_keep_their_suppliers(self):
        fn = self.export("""type Part = u8
fragment Add(place dst, amount:word)
  dst +%= amount
fragment Pick(place dst, syntax rows)
  static for (Alpha,Beta) in rows
    dst = Alpha *% 10 +% Beta
    expand Add(dst,Alpha)
fragment Relay(place value, place size, syntax rows, syntax kind)
  expand Pick(value,rows)
  size = word(kind.bit_width)
pub fn caller(Alpha Beta:word) -> value size:word
  expand Relay(value,size,[(3,4)],Part)
""", [WORD, WORD], outputs=2)
        self.assertEqual(observe(fn, 91, 23), (37, 8))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_tuple_columns_have_lexical_names(self):
        source = """fragment Pair(place dst, x:word, y:word)
  dst = x *% 100 +% y
fragment Make(place dst)
  static for x in [1]
    static for (x,y) in [(3,4)]
      expand Pair(..)
pub fn caller() -> result alternate:word
  expand Make(result)
  static for (first,`last-column`) in [(2,3)]
    alternate = first *% 10 +% `last-column`
"""
        fn = self.export(source, [], outputs=2)
        self.assertEqual(observe(fn), (304, 23))
        self.check_framed("sourceProgram", "sourceEvaluation")
        self.source.write_text(source.replace("(x,y)", "(x,`x`)"))
        self.assert_rejected([VIVE, "check", self.source], "S_SYNTAX")

    def test_type_pairs_remain_in_order_through_a_fragment(self):
        fn = self.export("""fragment Pair(place dst, syntax types)
  static for First in [u8]
    static for (First,Second) in types
      dst = word(First.bit_width) *% 100 +% word(Second.bit_width)
pub fn caller() -> a b c:word
  expand Pair(a,[(u16,u32)])
  expand Pair(b,[(u32,u64)])
  expand Pair(c,[(u32,u16)])
""", [])
        self.assertEqual(observe(fn), (1632, 3264, 3216))

    def test_a_byte_layout_default_joins_columns_from_both_scopes(self):
        fn = self.export("""bytefields Pair_Outer_Peer 12 tag:u8@0
fragment Give(place dst,syntax left,syntax right,n:word=Pair_{left}_{right}.extent)
  dst = n
fragment Select(place dst,syntax left)
  static for right in [Peer]
    expand Give(..)
pub fn caller() -> x y:word
  static for right in [Outer]
    expand Select(x,right)
    expand Give(y,right,Peer)
""", [], outputs=2)
        self.assertEqual(observe(fn), (12, 12))

    def test_nested_rows_forward_distinct_columns(self):
        fn = self.export("""fragment Pick(place dst, left:word, right:word)
  dst = left *% 100 +% right
fragment Select(place dst)
  static for left in [11]
    static for right in [17]
      expand Pick(..)
pub fn caller() -> result:word
  expand Select(result)
""", [], outputs=1)
        self.assertEqual(observe(fn), (1117,))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_catalog_generator_uses_its_declared_default(self):
        fn = self.export("""family Pick(name,cell=7)
  static codes name columns rank:word
    Row cell
instantiate Pick(Supplied,3)
instantiate Pick(Defaulted)
pub fn caller() -> explicit implicit:word
  return Supplied::Row.rank, Defaulted::Row.rank
""", [], outputs=2)
        self.assertEqual(observe(fn), (3, 7))
        self.check_framed("sourceProgram")

    def test_signed_syntax_inputs_keep_their_sign_through_defaults(self):
        fn = self.export("""pub fragment Set(place dst, syntax n=-128, syntax value=n)
  dst = value
  previous := dst.bits
  dst = .(..value)
  guard dst.bits == previous
pub fn caller() -> signed zero:word
  a:i8 := 0
  b:f64 := 0.0
  expand Set(a)
  expand Set(b,-0.0)
  before := b.bits
  expand Set(b,-0)
  guard b.bits == before
  expand Set(b,(-0))
  return a.bits,b.bits
""", [], outputs=2)
        self.assertEqual(observe(fn), (2**64 - 128, 2**63))
        self.check_framed("sourceProgram")

    def test_a_default_can_name_a_captured_constant(self):
        fn = self.export("""fragment Read(place dst, value:word)
  dst = value
fragment Take(place dst, static n, static saved=n)
  static for value in [3]
    expand Read(dst,saved)
pub fn caller() -> result:word
  expand Take(result,9)
""", [], outputs=1)
        self.assertEqual(observe(fn), (9,))
        self.check_framed("sourceProgram")

    def test_the_selected_price_edits_its_matching_field(self):
        source = """codes Fee = left=8 right=16 middle=42
record Pair left right middle:word derive copy forget
fragment Write(place row, syntax field, n:word=word(Fee::{field}))
  row.{field} = n
fragment Select(place row, syntax selected, syntax field=selected)
  expand Write(..)
pub fn caller():word
  pair := Pair(3,5,7)
  hold := &pair.HELD
  static for key in [FIELD]
    expand Select(pair,key)
  return word(hold) +% pair.FIELD
"""
        for field, held, value in (("left", "right", 13), ("middle", "left", 45)):
            with self.subTest(field=field):
                body = source.replace("FIELD", field)
                fn = self.export(body.replace("HELD", held), [], outputs=1)
                self.assertEqual(observe(fn), (value,))
                self.check_framed("sourceProgram", "sourceOwnership")
                self.source.write_text(body.replace("HELD", field))
                self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_a_layout_and_price_use_the_same_default_label(self):
        fn = self.export("""type middle_Lane = bytes<u32le>
type right_Lane = bytes<u16be>
codes Cost_middle = Fee=513
codes Cost_right = Fee=769
fragment Write(place dst,syntax field,syntax lane={field}_Lane,n:word=word(Cost_{field}::Fee))
  dst.{lane}[0] = n
fragment Select(place dst,syntax alt,syntax field=alt)
  static for key in [right]
    expand Write(..)
pub fn caller(edit dst:mutbytes):word
  static for key in [middle]
    expand Select(dst,key)
  return word(dst[0])
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 4)(17, 34, 51, 68)
        self.assertFalse(fn(data, 2, c.byref(WORD())))
        self.assertEqual(list(data), [17, 34, 51, 68])
        self.assertEqual(observe(fn, data, 4), (1,))
        self.assertEqual(list(data), [1, 2, 0, 0])
        self.check_framed("sourceProgram")

    def test_a_selected_field_keeps_its_type_and_loan(self):
        source = """type Bits_left = u8
type Bits_right = u16
record Pair left right:word derive copy forget
fragment Put(place row, syntax field, width:word=Bits_{field}.bit_width)
  row.{field} = width
fragment Pick(place row, place live, syntax target, syntax field=target)
  static for key in [left]
    live = Bits_{key}.bit_width
    expand Put(..)
pub fn caller() -> live chosen:word
  pair := Pair(1,2)
  hold := &pair.left
  expand Pick(pair,live,right)
  chosen = word(hold) +% pair.right
"""
        self.assertEqual(observe(self.export(source, [], outputs=2)), (8, 17))
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("&pair.left", "&pair.right"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_a_selected_catalog_or_member_keeps_its_destination(self):
        source = """record Pair left right:word derive copy forget
codes Bonus = left=1 right=5
fragment Read(place dst,syntax pick,n:word=word(Bonus::{pick}))
  dst = dst *% 10 +% n
fragment Store(place row,syntax peer)
  static expand key in [left]
    bonus := 0
    expand Read(bonus,key)
    expand Read(bonus,peer)
    row.{peer} = bonus
pub fn caller(n:word):word
  row := Pair(n,3)
  hold := &row.left
  static for key in [right]
    expand Store(row,key)
  return word(hold) *% 10 +% row.right
"""
        catalog = source.replace("codes Bonus = left=1 right=5", "codes left = Bonus=1\ncodes right = Bonus=5")
        catalog = catalog.replace("word(Bonus::{pick})", "pick::Bonus")
        for program in (source, catalog):
            self.assertEqual(observe(self.export(program, [WORD]), 7)[0], 85)
            self.check_framed("sourceProgram", "sourceOwnership")
            self.source.write_text(program.replace("&row.left", "&row.right"))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_a_defaulted_field_keeps_an_independent_loan(self):
        source = """record Row left right third:word derive copy forget
fragment Store(place row, syntax field=third)
  static for key in [field]
    row.{key} = 7
pub fn caller():word
  row := Row(1,2,3)
  hold := &row.left
  expand Store(row)
  return word(hold) *% 10 +% row.third
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (17,))
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("&row.left", "&row.third"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_a_saved_list_and_a_single_default_keep_their_input(self):
        source = """record Pair left right:word derive copy forget
fragment Pick(place row, syntax target, syntax field, syntax saved=[field], syntax old=field)
  static for entry in saved
    row.{target} = row.{entry} +% row.{old}
pub fn caller(value:word):word
  row := Pair(3,value)
  expand Pick(row,TARGET,right)
  return row.left *% 10 +% row.right
"""
        for target, result in (("left", 147), ("right", 44)):
            fn = self.export(source.replace("TARGET", target), [WORD])
            self.assertEqual(observe(fn, 7)[0], result)
            self.check_framed("sourceProgram")

    def test_inner_columns_leave_the_other_input_in_scope(self):
        source = """codes Fee = left=5 middle=6 right=7
record Row left middle right:word derive copy forget
fragment Put(place row, syntax pick, n:word=word(Fee::{pick}))
  row.{pick} = n
fragment Select(place row, syntax peer)
  static for pick in [left,middle]
    expand Put(..)
  expand Put(row,peer)
pub fn caller():word
  row := Row(1,2,3)
  expand Select(row,right)
  return row.left *% 100 +% row.middle *% 10 +% row.right
"""
        self.assertEqual(observe(self.export(source, []))[0], 567)
        self.check_framed("sourceProgram", "sourceOwnership")
        held = source.replace("  expand Select", "  held := &row.right\n  expand Select")
        self.source.write_text(held.replace("+% row.right", "+% word(held)"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_a_field_edit_can_read_an_independent_default(self):
        source = """record Pair left right:word derive copy forget
fragment Add(place row, syntax target, syntax source)
  row.{target} += row.{source}
fragment Store(place row, syntax key, syntax source=key)
  static expand target in [left]
    row.{target} = 5
    expand Add(..)
pub fn caller(n:word):word
  row := Pair(1,n)
  held := &row.right
  expand Store(row,right)
  return row.left +% word(held)
"""
        for actual in ("right", "right,right"):
            fn = self.export(source.replace("Store(row,right)", f"Store(row,{actual})"), [WORD])
            self.assertEqual(observe(fn, 7)[0], 19)
            self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("&row.right", "&row.left"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_forwarded_fields_preserve_a_loan_on_a_separate_field(self):
        program = """record Pair left right key:word derive copy forget
fn change(edit slot:word)
  slot +%= 1
fragment Put(place row,syntax field,place slot=row.{field})
  change(..)
fragment Each(place row)
  static for field in [left,right]
    expand Put(..)
pub fn caller():word
  cell := Pair(1,2,3)
  held := &cell.key
  expand Each(cell)
  return cell.left *% 100 +% cell.right *% 10 +% word(held)
"""
        self.assertEqual(observe(self.export(program, []))[0], 233)
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(program.replace("held := &cell.key", "held := &cell.right"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_forwarded_index_needs_the_complete_caller_name(self):
        program = """fn change(edit ref:u8)
  ref = 77
fragment Put(place data,syntax stem,syntax ref=data[{stem}2])
  change(..)
pub fn caller():word
  right2 := 1
  data:u8[2] := [11,29]
  expand Put(data,right)
  return word(data[1])
"""
        self.source.write_text(program)
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "fragment needs an input for 'right2'")
        supplied = program.replace("{stem}2", "stem").replace("data,right)", "data,right2)")
        self.assertEqual(observe(self.export(supplied, []))[0], 77)
        self.check_framed("sourceProgram", "sourceOwnership")

    def test_a_private_field_keeps_the_supplied_receiver(self):
        program = """record Pair left right:word derive copy forget
fn change(edit ref:word)
  ref = 9
fragment Put(syntax row,syntax key,syntax ref=row.{key})
  change(..)
fragment Update(syntax target)
  static for field in [left]
    expand Put(target,field)
pub fn caller():word
  cell := Pair(1,2)
  held := &cell.right
  expand Update(cell)
  return cell.left *% 10 +% word(held)
"""
        self.assertEqual(observe(self.export(program, []))[0], 92)
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(program.replace("held := &cell.right", "held := &cell.left"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_forwarded_field_reads_the_same_default_as_an_explicit_edit(self):
        source = """record Box first second:word derive copy forget
fn change(edit slot:word):word
  slot = 99
  return 8
fragment Write(place dst,place slot)
  dst = change(..)
fragment Act(place dst,place row,syntax field,place slot=row.{field})
  expand Write(..)
pub fn caller() -> done seen held:word
  left := Box(11,22)
  right := Box(33,44)
  borrowed := &right.second
  static for (target,key) in [(left,second)]
    expand Act(done,target,key)
  seen = left.second
  held = word(borrowed)
"""
        for arg in ("..", "edit slot"):
            fn = self.export(source.replace("change(..)", f"change({arg})"), [])
            self.assertEqual(observe(fn), (8, 99, 44))
            self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("[(left,second)]", "[(right,second)]"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_an_indexed_edit_keeps_its_receiver_index_and_field(self):
        fn = self.export("""record Box one two:word derive copy forget
fn change(edit item:word)
  item = 99
fragment Act(place row,syntax pos,syntax key,place item=row[pos].{key})
  change(..)
fragment Choose(place row,syntax pos,syntax key)
  expand Act(..)
pub fn caller() -> edited untouched peer:word
  let left:Box[2], right:Box[2]
  array.fill(left,Box(1,2))
  array.fill(right,Box(3,4))
  first := 0
  last := 1
  static for (r,index,k) in [(left,first,one),(right,last,two)]
    expand Choose(r,index,k)
  return left[0].one, right[0].two, right[1].two
""", [])
        self.assertEqual(observe(fn), (99, 4, 99))
        self.check_framed("sourceProgram", "sourceOwnership")

    def test_projected_defaults_follow_the_declared_input_order(self):
        source = """family Emit(n,width=7,cell=n)
  static codes Rows columns amount:word
    row_{width} cell
instantiate Emit(3)
pub fn caller():word
  total := word(Rows::row_7)
  static for name value in Rows
    total +%= value
  return total
"""
        fn = self.export(source, [])
        self.assertEqual(observe(fn)[0], 3)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("cell=n", "cell=later,later=2"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "column 'amount': expected")

    def test_forwarded_code_indices_keep_their_sources(self):
        (self.work / "provider.vive").write_text("""codes Slot columns rank:word
  Skip 1
  Pick 1
fn bump(edit item:word)
  item +%= 10
fragment Update(place data, syntax index=(Slot::*.len - 1), place item=data[index][Slot::Pick])
  bump(..)
pub fragment At(place data, syntax index)
  expand Update(data,index)
pub fragment Direct(place data, place item)
  expand Update(data,0,item)
pub fragment Last(place data)
  expand Update(data)
fn chosen(i:word):word => i
pub fragment Select(place data)
  bits:word[2] := [0,1]
  static for i in [bits[Slot::Pick]]
    expand Update(data, 0, data[i][chosen(..) -% i])
""")
        fn = self.export("""import provider (At, Direct, Last, Select)
codes Slot columns rank:word
  Pick 0
fn position(i:word, offset:bytes):word => i +% (offset.len -% 1)
fn nth(key:word):word => key
fragment Wrap(place first, place second, place third, i:word)
  data:word[2][2] := [[3,17],[41,83]]
  expand At(data, Slot::Pick)
  expand Direct(data, data[Slot::rank[position(.. offset:b"[")]][Slot::*.len -% 1])
  expand Last(data)
  expand Select(data)
  first = data[0][1]
  second = data[0][0]
  third = data[1][1] *% 100 +% data[1][0]
signature Index(values:word[2], key:word)
fn exercise(..ids:Index) -> a b c:word
  Slot:word[1] := [91]
  let local peer fallback:word
  static for key in [ids.key]
    expand Wrap(local, peer, fallback, ids.values[nth(..)])
  return local, peer, fallback
pub fn caller() -> a b c:word
  values:word[2] := [1,0]
  return exercise(values,1)
""", [])
        self.assertEqual(observe(fn), (27, 13, 9351))
        self.check_framed("sourceProgram")

    def test_generated_public_frame_keeps_each_field_type(self):
        (self.work / "provider.vive").write_text("""type Lane = u8
pub family Make name T
  pub frame name x:Lane y:T
""")
        fn = self.export("""import provider (Make)
type Lane = word
instantiate Make Both Lane
proc bump(%Both.empty) -> %Both
  x = 255
  y = 255
  x +%= 1
  y +%= 1
pub fn caller() -> left right:word
  invoke bump(a,b)?
  return word(a), word(b)
""", [])
        self.assertEqual(observe(fn)[:2], (0, 256))
        self.check_framed("sourceProgram")

    def test_a_generated_range_edits_the_selected_input(self):
        fn = self.export("""record Box n:word derive copy forget
signature Batch edit n other:word
fn readValue(n:word):word => n
fn bump(edit n:word):word
  n +%= 1
  return n
family Make name n
  pub fn name ..Batch -> explicit implicit grouped nested:word
    first := bump(edit n)
    next := bump(..)
    let box:Box
    pack box ..
    packed := box.n
    unpack box ..
    box = Box(17)
    unpack box ..
    worker := fn(n:word):word => readValue(..)
    return first, next, packed, worker(5)
instantiate Make caller other
""", [OUT, OUT], outputs=4)
        n, other = WORD(3), WORD(9)
        assert observe(fn, c.byref(n), c.byref(other)) == (10, 11, 11, 5)
        assert (n.value, other.value) == (3, 17)
        self.check_framed("sourceProgram")

    def test_generated_declarations_forward_places(self):
        fn = self.export("""fn pass(item:word):word => item
fragment Apply(place dst, term:word)
  static for item in [17]
    dst = term
family Make(item)
  fn from_family(n:word):word
    let out:word
    expand Apply(out, pass(..))
    return out +% n +% 1
  fn local(n extra:word):word => pass(..)
instantiate Make(n)
signature Pair(a b:word)
fn sum(..item:Pair):word => item.a +% item.b
static for item in [x]
  fn from_loop(..x:Pair):word
    let out:word
    expand Apply(out, sum(..))
    return out
pub fn caller() -> generated own selected:word
  return from_family(3), local(5,7), from_loop(5,6)
""", [])
        self.assertEqual(observe(fn), (7, 5, 11))
        self.check_framed("sourceProgram")
        self.source.write_text("""fn pass(item:word):word => item
family Make(term, item)
  pub fn caller(n:word):word => term
instantiate Make((pass(..)), n)
""")
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "no visible place 'item' to forward")

    def test_generated_local_function(self):
        (self.work / "firm.vive").write_text("""fn inner(x:word):word => x +% 10
fragment Apply(place dst, value:word)
  dst = inner(value)
pub family Read
  namespace wire
    pub fn outer(value:word) -> direct shared:word
      inner := fn(x:word):word => x
      expand Apply(shared, value)
      return inner(value), shared
""")
        fn = self.export("""import firm (Read)
fn inner(x:word):word => x +% 20
instantiate Read
pub fn caller(x:word) -> local helper client:word
  a b := wire_outer(x)
  return a, b, inner(x)
""", [WORD])
        self.assertEqual(observe(fn, 3), (3, 13, 23))
        self.check_framed("sourceProgram")

    def test_fragment_forwarding_scope(self):
        source = """fn update(edit n:word):word
  n +%= 1
  return n
fragment Save(place dst, value:word)
  dst = value
fragment Add(place n, place dst)
  expand Save(dst, update(..))
pub fn caller(val n:word) -> changed original result:word
  changed = 0
  expand Add(changed,result)
  expand Save(original,update(..))
  return changed, n, result
"""
        fn = self.export(source, [WORD])
        self.assertEqual(observe(fn, 14), (1, 15, 1))
        self.check_framed("sourceProgram")
        for body in ("dst = n", "n += 1"):
            self.source.write_text(source.replace("dst = value", body))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                                 "needs an input for 'n'")

    def test_using_a_named_output_owns_one_record(self):
        fn = self.export("""record Pair item:u8 tag:word
fragment Build(syntax dst)
  small:u8 := 17
  using dst:Pair := Pair(item:small, tag:29)
pub fn caller():word
  expand Build(row)
  return word(row.item) +% row.tag
""", [])
        self.assertEqual(observe(fn)[0], 46)
        self.check_framed("sourceProgram")

    def test_forwarded_keyword_follows_the_private_and_selected_places(self):
        fn = self.export("""fn pick(`read` `true`:word):word => `read` +% `true`
fragment Take(place dst, place item)
  `read` := 17
  `true` := 5
  static for `read` in [item]
    dst = pick(..)
    dst +%= `read`
  dst +%= pick(..)
pub fn caller(`read`:word) -> result:word
  expand Take(result,`read`)
""", [WORD])
        self.assertEqual(observe(fn, 7)[0], 41)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_supplied_tuple_keeps_an_independent_field_edit(self):
        source = """record Row left middle right:word derive copy forget
fragment Write(place row,syntax fields)
  static for (first,second) in fields
    row.{first} = 71
    row.{second} = 83
pub fn caller() -> first second last:word
  row := Row(3,5,7)
  hold := &row.middle
  expand Write(row,[(right,left)])
  return row.left, row.right, word(hold)
"""
        self.assertEqual(observe(self.export(source, [])), (83, 71, 5))
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("&row.middle", "&row.right"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_an_input_and_its_default_edit_the_same_field(self):
        source = """record Row left right:word derive copy forget
fragment Apply(place row,syntax key,syntax held=key)
  row.{key} = 4
  row.{held} +%= 5
pub fn caller():word
  row := Row(1,2)
  keep := &row.left
  static for column in [right]
    expand Apply(row,column)
  return word(keep) *% 10 +% row.right
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (19,))
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("&row.left", "&row.right"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_a_keyword_can_name_a_private_place(self):
        fn = self.export("""fn pick(x:word):word => x
fragment Read(place x, place dst)
  dst = pick(..)
fragment Take(place dst)
  `let`:word := 17
  let selected:word
  selected = 5
  expand Read(selected,dst)
  dst +%= `let`
pub fn caller() -> result:word
  expand Take(result)
""", [])
        self.assertEqual(observe(fn)[0], 22)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_an_imported_relay_keeps_the_selected_worker_and_place(self):
        (self.work / "provider.vive").write_text("""fn worker(a b:word):word => a *% 100 +% b
fn next(item:word):word => item
fragment Apply(place total, place item, syntax worker)
  total +%= worker(next(..), 4)
pub fragment Bind(place total, place item, syntax worker)
  expand Apply(..)
""")
        source = """import provider (Bind)
fn worker(a b:word):word => min(a,b)
fn digits(a b:word):word => a *% 10 +% b
pub fn caller():word
  total := 0
  item := 19
  source := 3
  static for item in [source]
    expand Bind(..)
    expand Bind(total,item,digits)
  expand Bind(total,item,digits)
  return total
"""
        self.assertEqual(observe(self.export(source, []))[0], 231)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_fragment_forwards_a_quoted_input_by_name(self):
        source = """fn amount(`unit-price`:word):word => `unit-price`
fragment Read(place dst, place `unit-price`)
  dst +%= amount(..)
fragment Send(place dst, place `unit-price`)
  expand Read(..)
  expand Read(dst,`unit-price`)
pub fn caller():word
  dst := word(0)
  `unit-price` := word(3)
  billed := word(17)
  expand Send(dst,billed)
  return `unit-price` +% dst
"""
        self.assertEqual(observe(self.export(source, []))[0], 37)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_range_selects_a_catalog_in_its_own_column(self):
        source = """codes Original = Base=3
codes First = Base=5
codes Second = Base=7
fragment Add(place dst, syntax book, n:word=word(book::Base))
  dst = dst *% 10 +% n
fragment Choose(place dst)
  static for book in [First]
    static for `other-book` in [Second]
      expand Add(..)
      expand Add(dst,Original)
      expand Add(dst,`other-book`)
pub fn caller():word
  dst := word(0)
  expand Choose(dst)
  return dst
"""
        self.assertEqual(observe(self.export(source, []))[0], 537)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_supplied_destinations_and_private_places_keep_their_roles(self):
        source = """fn add(left right:word):word => left *% 10 +% right
fragment Put(place dst, syntax first, syntax right, syntax third)
  left := 7
  first := 2
  extra := 19
  right := 3
  middle := 11
  third := 13
  dst = add(..) +% extra +% middle
pub fn caller():word
  right := 23
  let r:word
  expand Put(r, a, b, c)
  return r +% a +% b +% right +% c
"""
        self.assertEqual(observe(self.export(source, []))[0], 144)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_worker_range_follows_its_inner_static_column(self):
        source = """fn next(item:word):word => item +% 1
fragment Compute(place dst, place outer)
  twice := fn(item alt:word):word => next(static for item in [alt] => next(..))
  dst = twice(7, 12) +% outer
pub fn caller():word
  n := 10
  let score:word
  expand Compute(score,n)
  return score
"""
        self.assertEqual(observe(self.export(source, []))[0], 24)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_pack_and_unpack_follow_the_same_selected_field(self):
        source = """record Input `if`:word derive copy forget
record Item slot:word derive copy forget
fragment Inc(place rec)
  static for slot in [rec.`if`]
    let temp:Item
    pack temp ..
    temp.slot +%= 1
    unpack temp ..
family Start(field)
  pub fn caller():word
    rec := Input(4)
    static for slot in [field]
      let first:Item
      pack first ..
      first.slot +%= 1
      unpack first ..
    slot := 64
    static for slot in [rec.`if`]
      let temp:Item
      pack temp ..
      temp.slot +%= 2
      unpack temp ..
    expand Inc(rec)
    return slot +% rec.`if` *% 10
instantiate Start(rec.`if`)
"""
        self.assertEqual(observe(self.export(source, []))[0], 144)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_invoke_forwards_the_selected_live_input_and_named_vacancy(self):
        source = """codes Slot = Last=1
fn bump(edit item:word) -> output:word
  item +%= 1
  return item
fragment Bind(place dst)
  data:word[2] := [3,17]
  let first:word
  invoke bump(edit data[0], first)?
  dst = first
  static for item in [data[Slot::Last]]
    let output:word
    invoke bump(..)?
    dst +%= output +% item
pub fn caller():word
  data:word[2] := [93,99]
  let score:word
  expand Bind(score)
  return score
"""
        self.assertEqual(observe(self.export(source, []))[0], 40)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_forwarded_edit_uses_the_callers_scope(self):
        source = """fn bump(edit item:word):word
  item +%= 1
  return item
fragment Later(place dst, updated:word)
  temp := 8
  static for item in [temp]
    dst = updated
pub fn caller():word
  item := 64
  data:word[2] := [3,17]
  score := 0
  static for item in [data[0] data[1]]
    score +%= bump(..)
  let extra:word
  expand Later(extra, bump(..))
  return score +% item +% extra
"""
        self.assertEqual(observe(self.export(source, []))[0], 152)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_forwarded_edits_use_the_selected_field_or_element(self):
        source = """codes Slot = Last=1
record Row value:word
fn bump(edit item:word):word
  item +%= 1
  return item
fragment Take(place dst)
  using row := Row(17)
  data:word[2] := [3,5]
  dst = 0
  static for item in [row.value data[Slot::Last] data[false]]
    dst +%= bump(..)
  dst +%= row.value +% data[1]
pub fn caller():word
  let score:word
  expand Take(score)
  return score
"""
        self.assertEqual(observe(self.export(source, []))[0], 52)
        self.check_framed("sourceProgram", "sourceEvaluation")
        self.source.write_text(source.replace("data[Slot::Last]", "data[secret]")
                                     .replace("let score:word", "secret := 1\n  let score:word"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "fragment needs an input for 'secret'")

    def test_a_missing_place_is_reported_at_the_selected_column(self):
        self.source.write_text("""fragment Count(place dst)
  static for item in [missing]
    dst +%= item
pub fn caller():word
  total := 0
  expand Count(total)
  return total
""")
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "caller.vive:2:23:", "unknown place 'missing'")

    def test_a_fragment_constant_stays_private(self):
        fn = self.export("""fragment Count(place dst)
  static size := 3
  dst = size
pub fn caller():word
  static size := 7
  let n:word
  expand Count(n)
  return size +% n
""", [])
        self.assertEqual(observe(fn)[0], 10)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_static_rows_keep_complete_signed_and_field_operands(self):
        fn = self.export("""record Row small:i16 derive copy forget
fn addSmall(edit dst:i16, value:i16)
  dst +%= value
pub fn caller():word
  row := Row(15)
  `else`:i16 := 3
  amount:i16 := 0
  static for tag value in [
    Low row.small,
    Adjust -1,
    High `else`,
  ]
    addSmall(edit amount, value)
  slots:array<i16,1> := [amount]
  static expand key in [picked]
    edit slots[0] as n -> key:word?
      yield word(n)
  return picked
""", [])
        self.assertEqual(observe(fn)[0], 17)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_typed_destinations_keep_call_labels(self):
        source = """fn nextByte(item:u8):word => word(item) +% 1
family Build(item)
  fn next(n:u8):word
    let item:u8
    item = n
    return nextByte(item # literal call label
      :item)
instantiate Build(stored)
fragment Save(syntax item, n:u8)
  item:word := nextByte(item
    :n)
pub fn caller(item:u8) -> first second third:word
  after := next(item)
  expand Save(total, item)
  buffer:array<u8,2> := [17, 9]
  static expand key in [chosen]
    edit buffer[0] as entry -> key:word?
      yield nextByte(item:entry)
  return after, total, chosen
"""
        fn = self.export(source, [c.c_uint8])
        self.assertEqual(observe(fn, 255), (256, 256, 18))
        self.check_framed("sourceProgram")

    def test_edit_resident_and_destination_share_a_column_name(self):
        fn = self.export("""pub fn caller() -> before after:word
  buffer:array<word,1> := [17]
  static expand key in [previous]
    edit buffer[0] as key -> key:word?
      key +%= 1
      yield key -% 1
  return previous, buffer[0]
""", [], outputs=2)
        self.assertEqual(observe(fn), (17, 18))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_forwarded_place_label_selects_the_named_field(self):
        fn = self.export("""record Bid dst out:word derive copy forget
fragment Price(place dst, place row, syntax key)
  place cost = row.{key}
  add dst row.{key} cost
  dst += row.{key} + (row).{key}
fragment Quote(place dst, place row)
  expand Price(dst,row,dst)
pub fn caller(n:word) -> total kept:word
  dst := 71
  out := word(0)
  bid := Bid(n,9)
  expand Quote(out,bid)
  return out,dst
""", [WORD], outputs=2)
        self.assertEqual(observe(fn, 7), (28, 71))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_forwarded_field_label_in_static_value_and_list(self):
        fn = self.export("""fragment Widths(place dst, syntax key)
  static first := u8.{key}
  static for next in [u16.{key}]
    dst = word(first) + word(next)
fragment Sum(place bit_width)
  expand Widths(bit_width,bit_width)
pub fn caller():word
  out := word(0)
  expand Sum(out)
  return out
""", [], outputs=1)
        self.assertEqual(observe(fn), (24,))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_forward_fields_of_a_captured_private_record(self):
        fn = self.export("""record Limits lo hi:word derive copy forget
fn width(lo hi:word):word => hi - lo
fragment Measure(place dst, place bounds)
  lo hi := ..bounds
  guard lo < hi
  dst = width(..bounds)
fragment Work(place dst, n:word)
  bounds := Limits(7,n)
  expand Measure(..)
pub fn caller(n:word) -> dst other:word
  bounds := Limits(91,100)
  expand Work(dst,n)
  other = bounds.lo
""", [WORD])
        self.assertEqual(observe(fn, 13)[:2], (6, 91))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_quoted_fragment_inputs(self):
        (self.work / "provider.vive").write_text("""fragment Add(place `true`, `if`:word, place cell=`true`, step=`if`)
  guard true
  cell +%= step
pub fragment Wrap(place `true`, `if`:word)
  expand Add(..)
""")
        fn = self.export("""import provider (Wrap)
record Box value:word derive copy forget
pub fn caller(x:word) -> result original:word
  box := Box(x)
  place `true` = box.value
  `if` := 91
  expand Wrap(..,7)
  return box.value, `if`
""", [WORD])
        self.assertEqual(observe(fn, 13)[:2], (20, 91))
        self.check_framed("sourceProgram")

    def test_the_default_and_body_can_use_distinct_catalogs(self):
        fn = self.export("""codes Keys = One=1
codes Alt = One=2
fragment Read(place dst, syntax book, cost:word=book::One, price:word=(cost *% 10))
  dst = price +% Keys::One
fragment Visit(place dst, syntax color=Alt)
  static for book in [color]
    expand Read(..)
pub fn caller():word
  n := 0
  expand Visit(n)
  return n
""", [])
        self.assertEqual(observe(fn)[0], 21)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_supplied_label_and_a_typed_operand_stay_distinct(self):
        fn = self.export("""fn join(`else`:word=0, right:word=0):word => `else` *% 100 +% right
fragment Sum(place dst,first:word,syntax label=right)
  dst = join(`else`:first, {label}:7)
fragment Work(place dst)
  right := 2
  expand Sum(dst,right)
pub fn caller(n:word) -> value original:word
  right := n
  expand Work(value)
  original = right
""", [WORD])
        self.assertEqual(observe(fn, 91)[:2], (207, 91))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_quoted_input_and_a_private_place_are_distinct(self):
        fn = self.export("""fragment Add(place value, item:word, `first-name`:word)
  hundreds := 3
  value = hundreds *% 100 +% item *% 10 +% `first-name`
pub fn caller(n:word) -> result:word
  expand Add(result,n,7)
""", [WORD])
        self.assertEqual(observe(fn, 2)[0], 327)
        self.check_framed("sourceProgram")

    def test_static_fragment_headers_keep_their_declarations(self):
        (self.work / "provider.vive").write_text("""signature Params(n:word=3)
signature Blue(n:word=5)
type Lane = u16
type Narrow = u8
record Second<A,T> value:T derive copy forget
fn pass<T>(v:T):T => v
pub fragment Read(place literal, place cell)
  static for (Selected,Width,size) in [(Blue,Narrow,4)]
    f := fn(..Params):word => n
    g := fn(..Selected):word => n
    v:Second<u8[(2+3)],Lane> := .(257)
    h := fn(x:Lane):word => pass<Second<u8[(2+3)],Lane>>(.(x)).value.bits
    xs:array<Width,size> := [1,2,3,4]
    literal = f() +% h(v.value)
    cell = g() +% xs.len
""")
        fn = self.export("""import provider (Read)
signature Params(n:word=9)
type Lane = u8
pub fn caller() -> a b:word
  expand Read(a,b)
""", [])
        self.assertEqual(observe(fn)[:2], (260, 9))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_selected_private_place_names_a_worker_input(self):
        fn = self.export("""fragment Get(place dst,n:word)
  selected := n
  static for item in [selected]
    f := fn({item} alt:word):word => selected +% {item}
    dst = f(7,12) +% selected
pub fn caller(n:word) -> out:word
  expand Get(out,n)
""", [WORD])
        self.assertEqual(observe(fn, 3)[0], 17)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_worker_input_can_default_to_a_captured_place_name(self):
        fn = self.export("""fn digits(a b value:word):word => a *% 100 +% b *% 10 +% value
fragment Pair(place dst, place value, syntax key=value)
  saved := value
  g := fn({key}:word):word => digits(saved,{key},..)
  dst = g(9)
pub fn caller(src:word) -> omitted supplied:word
  expand Pair(omitted,src)
  expand Pair(supplied,src,arg)
""", [WORD])
        self.assertEqual(observe(fn, 5)[:2], (599, 595))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_quoted_input_leaves_the_worker_keyword_literal(self):
        fn = self.export("""fragment Work(place dst, static `fn`, place outer)
  selected := 3
  static for `word` in [selected]
    f := fn(x:word):word => x + `word` + `fn`
    dst = f(7)
  dst +%= outer
pub fn caller(inp:word) -> dst:word
  expand Work(dst,5,inp)
""", [WORD])
        self.assertEqual(observe(fn, 91)[0], 106)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_captured_worker_uses_the_supplied_signature(self):
        fn = self.export("""signature Whole(item:word) -> out:word
fragment Pick(place dst, saved:word, syntax header)
  f := move fn:header => item +% saved
  dst = f(7)
pub fn caller(n:word) -> result:word
  expand Pick(result,n,Whole)
""", [WORD])
        self.assertEqual(observe(fn, 13)[0], 20)
        self.check_framed("sourceEvaluation")

    def test_a_worker_returns_nested_records(self):
        fn = self.export("""record Box<T> value:T
fragment Choose(place dst)
  work := fn(arg:word):Box<Box<word>> => Box(Box(arg +% arg))
  using pair := work(7)
  dst = pair.value.value
pub fn caller() -> out:word
  expand Choose(out)
""", [])
        self.assertEqual(observe(fn)[0], 14)
        self.check_framed("sourceProgram")

    def test_a_worker_keeps_the_callers_type_and_selected_field(self):
        (self.work / "provider.vive").write_text("""type left = u8
record Triple left right alternate:word derive copy forget
signature Fields(row(left right):Triple)
pub fragment Read(place dst, syntax T, fallback:word, syntax field)
  worker := fn(..Fields):word => left * 100 + row.{field} * 10 + sizeof<T>()
  dst = worker(Triple(7,5,fallback))
""")
        fn = self.export("""import provider (Read)
type left = u16
fragment Relay(place selected,place separate,syntax T,value:word)
  expand Read(selected,T,value,right)
  expand Read(separate,T,value,alternate)
pub fn caller() -> inherited independent selected separate:word
  left := 6
  let a b c d:word
  expand Read(a,left,left,right)
  expand Read(b,left,left,alternate)
  static for TypeName in [left]
    expand Relay(c,d,TypeName,left)
  return a, b, c, d
""", [], outputs=4)
        self.assertEqual(observe(fn), (752, 762, 752, 762))
        self.check_framed("sourceProgram")

    def test_a_worker_keeps_the_lexical_byte_layout(self):
        fn = self.export("""type left = bytes<u16le>
type right = bytes<u32be>
fragment Read(place dst, syntax format)
  worker := fn(left right:word):word => "abcd".{format}[@0] + right
  dst = worker(7,5)
pub fn caller() -> dst:word
  left := 6
  expand Read(dst,left)
""", [])
        self.assertEqual(observe(fn)[0], 0x6261 + 5)
        self.check_framed("sourceProgram")

    def test_worker_roles_are_distinct_from_captured_inputs(self):
        fn = self.export("""signature Data src:bytes
fn identity(k:word):word => k
fn pick(key n:word):word => key +% n
fragment Work(place dst, saved:word, static extra, syntax action)
  f := fn(key n:word):word => pick(..) +% key +% n +% saved +% extra
  tail := action(saved)
  dst = f(7,5) +% tail
fragment Count(place dst, syntax fields, static start=1)
  f := fn(..key:fields, ceiling:u8=u8.max) -> view:bytes@key.src
    return key.src[start..]
  data := "abc"
  suffix:bytes@data := f(data)
  dst = suffix.len
pub fn caller(input:word) -> value size:word
  subtotal := 0
  expand Work(subtotal,input,3,identity)
  expand Count(size,Data)
  value = subtotal
""", [WORD])
        self.assertEqual(observe(fn, 91)[:2], (209, 2))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_worker_role_shadows_its_enclosing_static_column(self):
        program = """fn next(item:word):word => item +% 1
fragment Compute(place dst)
  selected := 3
  static for item in [selected]
    twice := fn(item `else`:word) -> result:word
      static for item in [4]
        guard item == 4
        static for item in [8]
          guard item == 8
      return next(next(..)) +% selected +% `else`
    dst = twice(7,12) +% item
pub fn caller(n:word) -> value original:word
  expand Compute(value)
  original = n
"""
        heading = "(item `else`:word) -> result:word"
        inherited = "signature Step" + heading + "\n" + program.replace("fn" + heading, "fn:Step")
        for body in (program, inherited):
            fn = self.export(body, [WORD])
            self.assertEqual(observe(fn, 91)[:2], (27, 91))
            self.check_framed("sourceProgram", "sourceEvaluation")

    def test_worker_roles_leave_value_matches_and_cleanup_operands_visible(self):
        fn = self.export("""record Box k:word derive copy forget
interface Check
  fn test(self:ref<Self>,first:word)
fragment Probe(place dst, value:word, syntax rows=[2])
  values:word[1] := [static for x in rows => x]
  first := fn(item:word):word => item
  using p:Check := move fn(item:word)
    guard item == 7
  p.test(first(7))
  using row:Box := Box(value)
    x := match value
      0 => values[0]
      _ => row.k
    dst = x
pub fn caller(n:word) -> dst:word
  expand Probe(dst,n)
""", [WORD])
        self.assertEqual(observe(fn, 0)[0], 2)
        self.assertEqual(observe(fn, 91)[0], 91)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_family_worker_and_quoted_static_column(self):
        fn = self.export("""fn `pick-digit`(a b:word):word => a *% 10 +% b
fn small(a b:word):word => min(a, b)
family Make(name, worker, `if`=2)
  fn name(a:word):word
    if a == 3
      return worker(a, `if`)
    return min(a, 6)
instantiate Make(first, small)
instantiate Make(second, `pick-digit`, 9)
pub fn caller() -> total:word
  n := first(3) +% second(3) +% second(4)
  static for `slot-index`, `else` in [3,4]
    if `slot-index` == 0
      n +%= 3
    else
      n +%= `else`
  total = n
""", [])
        self.assertEqual(observe(fn)[0], 52)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_protected_columns_select_signatures_types_and_catalogs(self):
        fn = self.export("""signature Args value:word
signature Blue key:word
type Lane = u8
type Wide = u16
static table Rows
  3
static table More
  5
fragment Work(place dst)
  static for `Args` in [Blue]
    static for `Lane` in [Wide]
      static for `Rows` in [More]
        static for x in `Rows`
          f := fn(..`Args`, n:`Lane`):word => key +% word(n +% 1) +% x
          dst = f(7,255)
pub fn caller() -> out:word
  expand Work(out)
""", [])
        self.assertEqual(observe(fn)[0], 268)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_columns_distinguish_type_properties_and_record_fields(self):
        fn = self.export("""type T = u16
type Tag<U> = U
codes Flags = Keep Drop
codes Mode = Bit=3
record Entry bit_width:word derive copy forget
record Box item:Entry derive copy forget
fn get(x:Entry):word => x.bit_width
methods get
fragment Pick(place width,place lane,place value,place box)
  static for (A,B,key) in [(T,Tag,bit_width)]
    width = A.{key}
    lane = B<u32>.bit_width
  static for field in [box.item]
    value = field.bit_width +% field.get()
  static for (code,length,flag) in [(Mode::Bit,len,mask)]
    value +%= Flags::*.{length} +% code.{flag} +% code.bits
pub fn caller() -> width lane value:word
  `source-box` := Box(Entry(23))
  expand Pick(width,lane,value,`source-box`)
""", [])
        self.assertEqual(observe(fn), (16, 32, 59))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_columns_distinguish_declared_calls_and_local_workers(self):
        (self.work / "provider.vive").write_text("pub fn get():word => 11\n")
        fn = self.export("""import "provider.vive" as Peer
fn Name():word => 11
fn Pick<X>(n:X):word => 31
fragment Run(place declared, place worker, place typed, syntax op)
  static for (G,H,P) in [(Name,Pick,Peer)]
    invoke P.get(declared)?
    declared +%= G()
    invoke op(3,worker)?
    worker = op(worker)
    typed = H<word>(5)
pub fn caller() -> declared worker typed:word
  f := fn(n:word):word => n +% 2
  expand Run(declared,worker,typed,f)
""", [])
        self.assertEqual(observe(fn), (22, 7, 31))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_distinct_columns_supply_a_type_and_a_computed_count(self):
        fn = self.export("""type T = u8
type Next = u64
fragment Read(place literal,place current,place extent)
  static for (Selected,n) in [(Next,2)]
    literal = sizeof<T>()
    current = sizeof<Selected>()
    extent = sizeof<array<T,n + 1>>()
pub fn caller() -> a b c:word
  expand Read(a,b,c)
""", [])
        self.assertEqual(observe(fn), (1, 8, 3))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_nested_columns_retain_the_catalog_and_indexed_place(self):
        (self.work / "provider.vive").write_text("""codes T = Item=5 Ix=0
codes Next = Item=7
fragment Work(place dst, syntax book, v:word=book::Item)
  dst = v
pub fragment Via(place dst, syntax key)
  expand Work(dst,key)
pub fragment Pick(place dst,syntax data)
  static for item in [data[T::Ix]]
    static for alias in [item]
      dst = alias
""")
        fn = self.export("""import provider (Via, Pick)
codes T = Item=11 Ix=1
codes Next = Item=17
pub fn caller() -> a b c:word
  data := [23,31]
  expand Pick(c,data)
  static for chosen in [Next]
    static for original in [T]
      expand Via(a,original)
      static for k in original
        a +%= 1
    expand Via(b,chosen)
""", [])
        self.assertEqual(observe(fn), (13, 17, 23))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_protected_family_catalog_keeps_its_suppliers_site(self):
        (self.work / "provider.vive").write_text("""codes Slot = Pick=1
pub static table Rows
  Slot::Pick
pub family Build(name, `source-key`)
  static for x in `source-key`
    static for y in {`source-key`}
      pub fn {name}():word => x *% 10 +% y
""")
        fn = self.export("""import provider (Build, Rows as Issued)
codes Slot = Pick=7
static table Rows
  Slot::Pick
instantiate Build(first, Issued)
instantiate Build(second, Rows)
pub fn caller():word => first() +% second()
""", [])
        self.assertEqual(observe(fn)[0], 88)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_forwarding_in_workers_follows_the_inner_row(self):
        source = """fn fetch(item:word):word => item
fragment First(place dst)
  f := fn(item alt:word):word
    static for item in [alt]
      return fetch(..)
  dst = f(7,12)
fragment Second(place dst)
  f := fn(item alt:word):word
    return fetch(static for item in [alt] => fetch(..))
  dst = f(3,4)
pub fn caller(item:word) -> x y:word
  expand First(x)
  expand Second(y)
"""
        inherited = "signature Both(item alt:word)\n" + source.replace("fn(item alt:word)", "fn(..Both)")
        for program in (source, inherited):
            fn = self.export(program, [WORD])
            self.assertEqual(observe(fn, 91)[:2], (12, 4))
            self.check_framed("sourceProgram", "sourceEvaluation")

    def test_generated_declarations_keep_written_worker_roles(self):
        fn = self.export("""family Make(name, saved)
  fn name(n:word):word
    worker := fn(`else`:word):word => `else` +% saved
    return worker(7)
instantiate Make(first,n)
static for base in [3]
  fn second():word
    worker := move fn(item:word):word => item +% base
    return worker(7)
family Nested(T)
  static for base in [3]
    fn third():word
      worker := fn(item other:word):word
        sum := fn(v:T):word => item +% other +% base +% v
        return sum(2)
      return worker(7,5)
instantiate Nested(word)
pub fn caller(n:word):word => first(n) +% second() +% third()
""", [WORD])
        self.assertEqual(observe(fn, 91)[0], 125)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_worker_opens_the_named_record_argument(self):
        fn = self.export("""record Cell repr C value:word derive copy forget
fragment Work(place out)
  one := move fn(mode:word):word => mode
  two := fn(row(value):Cell):word => value
  cell := Cell(5)
  out = one(3) +% two(row:cell)
pub fn caller() -> n:word
  expand Work(n)
""", [])
        self.assertEqual(observe(fn)[0], 8)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_keywords_can_name_quoted_worker_inputs(self):
        fn = self.export("""fragment Get()
  f := move fn(`move` `fn`:word):word => `move` +% `fn`
  return f(2,3)
pub fn caller():word
  expand Get()
""", [])
        self.assertEqual(observe(fn)[0], 5)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_quoted_fragment_places(self):
        source = """record Box Tag:word derive copy forget
fragment Add(place dst, a:word, b:word)
  dst = a +% b
fragment Read(place dst, item:Box)
  `match`:word := item.Tag
  `true` := `match`
  Tag := 11
  `fn` := Tag
  value := fn(x:word):word => x
  `expand` := value(`fn`)
  `scope` := `expand`
  scope
    guard true
    expand Add(dst, `true`, `scope`)
pub fn caller(`true`:word) -> result original:word
  expand Read(result, Box(5))
  original = `true`
"""
        fn = self.export(source, [WORD])
        self.assertEqual(observe(fn, 27)[:2], (16, 27))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("`true` :=", "true :="))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "true is a Boolean literal")

    def test_fragment_private_labels(self):
        source = """fragment Count(place n, syntax target)
  again:
  n +%= 1
  guard n < 8 else target
  if n < 3 goto again
pub fn caller(base:word) -> a b c:word
  a = base
  b = 0
  expand Count(a, done)
  again:
  expand Count(b, done)
  done:
  return a, b, base
"""
        fn = self.export(source, [WORD])
        self.assertEqual(observe(fn, 1), (3, 3, 1))
        self.assertEqual(observe(fn, 9), (10, 0, 9))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("else target", "else done"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "caller label 'done'")

    def test_fragment_role_in_static_copies(self):
        source = """fn step(edit n:word):word
  n +%= 1
  return n
fragment Visit(place n, place dst)
  again:
  dst = step(..)
  if n < 2 goto again
pub fn caller(x:word) -> a b last:word
  a = x
  b = 11
  static expand item in [a b]
    expand Visit(item, last)
  return a, b, last
"""
        for text in (source, source.replace("static expand item", "static for item")):
            fn = self.export(text, [WORD])
            self.assertEqual(observe(fn, 0), (2, 12, 12))
            self.assertEqual(observe(fn, 7), (8, 12, 12))
            self.check_framed("sourceProgram")

    def test_fragment_selected_physical_roles(self):
        source = """fn step(edit n:word)
  n +%= 1
fragment Inner syntax n
  invoke step .. ?
fragment Outer syntax fields
  static expand item in fields
    expand Inner item
pub fn caller() -> cell_a cell_b sum:word
  cell_a = 7
  cell_b = 11
  expand Outer [cell_a cell_b]
  static for key in [a b]
    expand Inner cell_{key}
  return cell_a, cell_b, cell_a +% cell_b
"""
        fn = self.export(source, [])
        self.assertEqual(observe(fn), (9, 13, 22))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("in fields", "in [cell_a cell_b]"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "no visible place 'n'")

    def test_fragment_pack_and_unpack_selected_roles(self):
        fn = self.export("""record Item n:word derive copy forget
fragment Bump(place dest, syntax n)
  pack dest ..
  dest.n +%= 1
  unpack dest ..
pub fn caller() -> first second total:word
  a := 3
  b := 7
  static for v in [a b]
    let item:Item
    expand Bump(item, v)
  return a, b, a +% b
""", [])
        self.assertEqual(observe(fn), (4, 8, 12))
        self.check_framed("sourceProgram")

    def test_fragment_shared_fresh_destinations(self):
        source = """fn give() -> byte:word
  return 9
fragment Read syntax dst
  bytes.load dst "A" 0 ?
fragment Give syntax dst
  invoke give dst ?
pub fn caller() -> a b c:word
  expand Read left
  expand Give right
  return left, right, left +% right
"""
        fn = self.export(source, [])
        self.assertEqual(observe(fn), (65, 9, 74))
        self.check_framed("sourceProgram")
        for op, name in (("bytes.load", "left"), ("invoke give", "right")):
            self.source.write_text(source.replace(op + " dst", op + " " + name))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                                 f"list '{name}' after local")

    def test_fragment_editor_forwards_a_fresh_destination(self):
        source = """fn replace(edit item:word, value:word) -> old:word
  old = item
  item = value

fragment Change(place holder, value, syntax old)
  edit.call replace holder 0 .. ?

pub fn caller() -> a b c:word
  let holder:buffer<word>
  buffer.init holder 1 ?
  using holder
  initial := 7
  buffer.put holder initial ?
  expand Change(holder, 17, prior)
  return holder[0], prior, holder[0] + prior
"""
        fn = self.export(source, [])
        self.assertEqual(observe(fn), (17, 7, 24))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("0 .. ?", "0 value prior ?"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "list 'prior' after local")

    def test_fragment_annotated_array_and_view(self):
        fn = self.export("""type Lane = word
fragment Read(place score, Lane, static count, row:Lane[count], part:view<Lane>)
  score = Lane + row[0] + part[1]
pub fn caller() -> a b c:word
  data:word[2] := ..0
  data[0] = 2
  data[1] = 17
  let score:word
  expand Read(score, 5, 2, data, data[..])
  return score, data[0], data[1]
""", [])
        self.assertEqual(observe(fn), (24, 2, 17))
        self.check_framed("sourceProgram")

    def test_a_signature_binds_in_both_generated_headers(self):
        source = """fn pair(x:word, Sig:word):word => x +% Sig
signature Step(value:u8)
family Make(Name, Sig)
  fn Name<T:integer>:Sig:word
    f := fn:Sig:word => word(value +% 1)
    n := f(value)
    return pair(n, Sig: sizeof<T>())
instantiate Make(readByte, Step)
pub fn caller() -> direct wide selected:word
  direct = readByte<u16>(255)
  wide = readByte<u32>(254)
  static for Sig in [Step]
    f := fn:Sig:word => word(value +% 1)
    selected = pair(f(255), Sig: 0)
"""
        fn = self.export(source, [])
        self.assertEqual(observe(fn), (2, 259, 0))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_numeric_parameter_keeps_its_lexical_scope(self):
        provider = self.work / "provider.vive"
        fragment = """pub fragment Mix(place dst,place n,syntax Shape)
  dst = T(n) +% Shape(n).bits
"""
        provider.write_text("fn T(n:word):word => n +% 1\n" + fragment)
        fn = self.export("""import provider (Mix)
namespace bits
  fn convert<T:integer>(n:word):word
    let dst:word
    expand Mix(dst,n,T)
    invoke T(n,total)?
    return dst +% total
  fn encode<T:float>(n:word):word => `T`(n).bits
  fn T(n:word):word => n +% 7
pub fn caller(n:word) -> sum bits:word
  return bits_convert<u8>(n), bits_encode<f32>(n)
""", [WORD])
        self.assertEqual(observe(fn, 255)[:2], (773, 0x437f0000))
        out = WORD(71)
        self.assertFalse(fn(256, c.byref(out), None, None))
        self.assertEqual(out.value, 71)
        self.check_framed("sourceProgram")
        provider.write_text(fragment)
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "Pass T as a syntax input")

    def test_template_parameters_preserve_foreign_nominals(self):
        (self.work / "provider.vive").write_text("""type Tag = u8
fn bump<T:integer>(n:word):word => word(T(n) +% 1)
pub fragment Mix(place dst, place n, syntax Shape, syntax Size)
  dst = bump<Tag>(n) +% bump<Shape>(n) +% sizeof<Size>()
pub family Make(Name, Shape, Bound)
  pub fn {Name}<Tag:integer,{Bound}:integer>(n:Shape):word
    return bump<Tag>(word(n)) +% word(n +% 1) +% Bound.bit_width
  pub record Box<Tag> value:Shape derive copy forget
""")
        fn = self.export("""import provider (Mix,Make)
type Tag = u8
type Lane = u8
instantiate Make(read, Tag, Lane)
fn outer<Tag:integer,Free>(n:word):word
  let out:word
  expand Mix(out,n,Tag,Free)
  return out
pub fn caller() -> a b c:word
  row:Box<u16> := Box<u16>(255)
  return outer<u16,u32>(255), read<u16,u32>(255), word(row.value +% 1)
""", [])
        self.assertEqual(observe(fn), (260, 288, 0))
        self.check_framed("sourceProgram")

    def test_supplied_call_keeps_its_own_declaration(self):
        (self.work / "provider.vive").write_text("""pub family Make(Name,Shape)
  fn {Name}<T:integer>(n:word):word => Shape(n).bits
""")
        source = """import provider (Make)
instantiate Make(read,T)
pub fn caller(n:word):word => read<u8>(n)
"""
        for decl, expected in [("type T = u16", 256), ("fn T(n:word):word => n +% 7", 263)]:
            fn = self.export(source + decl, [WORD])
            self.assertEqual(observe(fn, 256)[0], expected)
            self.check_framed("sourceProgram")
        self.source.write_text(source)
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "supply a visible worker or type")

    def test_family_uses_a_client_record_and_forward_alias(self):
        (self.work / "provider.vive").write_text("""pub family Receive(Entry, Item, Width)
  record Sized<I,T> value:T derive copy forget
  pub type Narrow<Index> = Sized<Index,Width>
  pub fn {Entry}<Tag:integer>(row:&Item):word
    batch:Item[1] := [Item(row.value)]
    return word(batch[0].value +% 1)
""")
        fn = self.export("""import provider (Receive)
record Tag value:u8 derive copy forget
instantiate Receive(read, Tag, Index)
type Index = u8
pub fn caller() -> a b c:word
  row:Tag := Tag(255)
  return read<u16>(&row), sizeof<Narrow<u16>>(), word(row.value)
""", [])
        self.assertEqual(observe(fn), (0, 1, 255))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_fragment_endpoint_binds_each_type_at_its_source(self):
        (self.work / "provider.vive").write_text("""type Tag = u8
type Lane<T> = T
fn copy(n:word):word => n
pub fragment Read(place x, place y, place z, syntax Shape)
  guard Lane<Tag>.max.bits == 255
  x = Lane<Shape>.max.bits
  invoke copy(Lane<Tag>.bit_width, y)?
  Tag:Tag := Tag.max
  Lane:Lane<Shape> := Lane<Shape>.from_bits(word(Tag)) +% 1
  z = word(Lane)
""")
        fn = self.export("""import provider (Read)
type Tag = u32
type Lane<T> = T[1]
pub fn caller() -> a b c:word
  expand Read(a, b, c, Tag)
""", [])
        self.assertEqual(observe(fn), (4294967295, 8, 256))
        self.check_framed("sourceProgram")

    def test_a_fragment_column_preserves_the_supplied_type_scope(self):
        (self.work / "lib.vive").write_text("""type x = u8
type y = u32
type z = u16
fragment Charge(place dst, n:word)
  dst = n
pub fragment Choose(place dst, place same, syntax T)
  static for z in [y]
    expand Charge(dst,sizeof<T>())
    same = T.bit_width
""")
        fn = self.export("""import lib (Choose)
type z = word
pub fn caller() -> dst same:word
  expand Choose(dst,same,z)
""", [])
        self.assertEqual(observe(fn)[:2], (8, 64))
        self.check_framed("sourceProgram")

    def test_a_private_prefix_selects_the_provider_declaration(self):
        (self.work / "lib.vive").write_text("""fn get_A_C():word => 5
fn A_C():word => 73
fragment Read(place dst, input:word)
  dst = input
pub fragment Choose(place code, place cost, syntax extra)
  static for first unit in [A C]
    base := 11
    code = {first}_{unit}()
    expand Read(cost,base)
    cost +%= get_{first}_{extra}()
""")
        fn = self.export("""import lib (Choose)
fn get_A_C():word => 44
fn A_C():word => 22
pub fn caller() -> code cost:word
  static for last in [C]
    expand Choose(code,cost,last)
""", [])
        self.assertEqual(observe(fn)[:2], (73, 16))
        self.check_framed("sourceProgram")

    def test_omitted_segment_keeps_the_helper_default(self):
        fn = self.export("""codes Left = Width=1
codes Last = Width=2
fragment Read(place dst, syntax key=eft, n:u8=L{key}::Width)
  dst = word(n)
fragment Work(place dst, place other)
  static for key in [ast]
    expand Read(..)
    expand Read(other,key)
pub fn caller() -> out other:word
  expand Work(out,other)
""", [])
        self.assertEqual(observe(fn)[:2], (1, 2))
        self.check_framed("sourceProgram")

    def test_interpolated_calls_keep_each_defaulted_column(self):
        (self.work / "provider.vive").write_text("""fn get_AC_C_A():word => 7
fn get_BD_D_B():word => 13
fn CA_get():word => 17
fragment Pick(place o, place p, syntax key=A, syntax item=C)
  o = get_{key}{item}_{item}_{key}()
  p = {item}{key}_get()
pub fragment Make(place o, place p)
  expand Pick(o,p)
""")
        fn = self.export("""import provider (Make)
fn get_AC_C_A():word => 17
fn CA_get():word => 117
pub fn caller() -> o p:word
  static for key item in [B D]
    expand Make(..)
""", [])
        self.assertEqual(observe(fn)[:2], (7, 17))
        self.check_framed("sourceProgram")

    def test_worker_arguments_keep_both_type_scopes(self):
        (self.work / "provider.vive").write_text("""type A = u8
type B = u32
pub fragment Make(place before, place inner, place outer, syntax T, seed:u8)
  f := fn(n:word):word => n +% T.bit_width
  before = f(word(seed +% 2))
  static for localType in [A]
    inner = localType.bit_width
    outer = T.bit_width
""")
        fn = self.export("""import provider (Make)
type A = u16
type B = u64
pub fn caller() -> a b c:word
  static for kind start in [B u8(255)]
    expand Make(a,b,c,kind,start)
""", [])
        self.assertEqual(observe(fn), (65, 8, 64))
        self.check_framed("sourceProgram")

    def test_a_nested_worker_receives_the_enclosing_type(self):
        fn = self.export("""type T = u8
fragment Make(place dst, syntax T, value:word)
  f := fn(n:word):word => sizeof<T>() +% n
  dst = f(value)
fragment Forward(place a, place b, place c, syntax T, value:word)
  expand Make(a,T,value)
  expand Make(b,T,3)
  nested := fn(value:word) -> x:word
    expand Make(x,T,value)
  c = nested(9)
pub fn caller() -> a b c:word
  expand Forward(a,b,c,word,21)
""", [])
        self.assertEqual(observe(fn), (29, 11, 17))
        self.check_framed("sourceProgram")

    def test_opened_worker_formal_shadows_a_catalog(self):
        fn = self.export("""codes Tag = A B
record Row repr C Tag:word[3] derive copy forget
signature Whole(x(..):Row) -> result:word
fragment Run(syntax header, place dst)
  f := fn:header => Tag.len *% 10 +% x.Tag.len
  dst = f(Row([1 2 3]))
fragment Read(place dst)
  expand Run(Whole,dst)
pub fn caller() -> result:word
  Tag := [4 5 6 7]
  expand Read(result)
""", [])
        self.assertEqual(observe(fn)[0], 33)
        self.check_framed("sourceProgram")

    def test_fragment_places_shadow_catalogs_at_their_use_site(self):
        (self.work / "provider.vive").write_text("""codes Tag columns cost:u8
  A 31
  B 29
type Size = u8
record Box repr C values:word[3] derive copy forget
pub fragment Read(place dst, syntax Alias)
  Tag := Box([1 2 3])
  dst = Tag.values[1] +% Tag::A.cost +% sizeof<u8[Tag::*.len]>() +% Alias.len
pub fragment Local(place dst)
  Tag := [1 2 3]
  readPair := fn(pair:&word[Tag::*.len], x:word):word => pair.len +% x
  pair:word[2] := ..0
  values := [0 0 0 1]
  dst = readPair(&pair, x: values[Tag.len + Tag::A])
pub fragment Count(place dst)
  guard Size.max.bits == 255
  dst = Tag::*.len
pub fragment CheckAlias()
  item := Box([1 2 3])
  place Tag = item.values
  guard Tag.len == 3 && Tag[1] == 2
pub fragment Worker(place dst)
  length := fn(Tag:word[3]) => Tag.len
  dst = length([1 2 3])
""")
        fn = self.export("""import provider (Read, Local, Count, Worker, CheckAlias)
codes Tag = A=7
type Size = u16
record Item repr C Tag:word[4] Size:word derive copy forget
pub fn caller() -> a b c:word
  let x y z w:word
  expand Local(x)
  expand CheckAlias()
  item := Item([3 4 5 6], 42)
  place item(..)
  expand Read(y, Tag)
  expand Count(z)
  expand Worker(w)
  guard w == 3
  return x, y, z
""", [])
        self.assertEqual(observe(fn), (3, 39, 2))
        self.check_framed("sourceProgram")

    def test_fragment_counts_and_members_keep_catalog_origins(self):
        provider = self.work / "provider.vive"
        provider.write_text("""codes Tag = A=3 B=4
pub fragment Read(place x, place y, place z, syntax Alias)
  Tag:word := 9
  A:word := 10
  static expand key in [g]
    guard sizeof<u8[Ta{key}::*.len]>() == 2
  guard Tag::A in Tag::[A,B]
  guard sizeof<u8[(Tag::*.len+Alias::*.len)*2]>() == 6
  x = sizeof<u8[Tag::*.len]>()
  y = sizeof<u8[Alias::*.len]>()
  z = Tag +% A +% Alias::A
""")
        fn = self.export("""import provider (Read)
codes Tag = A=7
pub fn caller() -> a b c:word
  expand Read(a, b, c, Tag)
""", [])
        self.assertEqual(observe(fn), (2, 1, 26))
        self.check_framed("sourceProgram")
        provider.write_text(provider.read_text().replace("codes Tag = A=3 B=4", "")
                            .replace("  guard Tag::A in Tag::[A,B]", ""))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "'Tag' is not in the template's defining scope")

    def test_fragment_generated_names_keep_private_roots(self):
        (self.work / "provider.vive").write_text("""type Tag_a = u8
type Tag_b = u16
fn step_a(n:word):word => n +% 1
fn step_b(n:word):word => n +% 3
methods step_a as bump
pub fragment Count(place dst)
  rows:word[1] := [0]
  static for key in [a b]
    edit rows[0] as n -> value:Tag_{key}?
      value = Tag_{key}(255)
    step := step_{key}(word(value +% 1))
    dst +%= step.bump()
pub fragment Pair(syntax prefix)
  static expand key in [a b]
    {prefix}_{key}:word := 123
""")
        fn = self.export("""import provider (Count, Pair)
type Tag_a = u16
type Tag_b = u8
pub fn caller() -> acc existing chosen:word
  Tag_a := 7
  Tag_b := 9
  n := 0
  static expand round in [0 1]
    expand Count(n)
  expand Pair(selected)
  return n, Tag_a +% Tag_b, selected_a +% selected_b
""", [])
        self.assertEqual(observe(fn), (524, 16, 246))
        self.check_framed("sourceProgram")

    def test_static_copies_of_implicit_fragment_roles(self):
        source = """record Cell x:word derive copy forget
fn combine(x:word, edit sum:word)
  sum +%= x
fragment Accumulate(syntax arg, syntax sum) local x
  place arg(..)
  combine(..)
pub fn caller() -> a b c:word
  x := 93
  value := Cell(5)
  total := 0
  static expand k in [0 1]
    expand Accumulate(value,total)
  return total, x, value.x
"""
        for projection in ("arg(..)", "arg.x"):
            fn = self.export(source.replace("arg(..)", projection), [])
            self.assertEqual(observe(fn), (10, 93, 5))
            self.check_framed("sourceProgram")

        command = [NATIVE, "export", self.source, "caller", "vive_caller"]
        self.source.write_text(source.replace("combine(..)", "place arg(..)"))
        self.assert_rejected(command, "caller.vive:6:13:", "duplicate local 'x'")
        self.source.write_text(source.replace("place arg(..)\n  combine(..)", "sum = x"))
        self.assert_rejected(command, "caller.vive:5:9:", "unknown place 'x'")

    def test_missing_selected_place_points_to_the_fragment_input(self):
        self.source.write_text("""fragment Fill(syntax names)
  static expand k in names
    {k} = 7
pub fn caller():word
  expand Fill([missing])
  return 0
""")
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "caller.vive:2:22:", "unknown place 'missing'")

    def test_fragment_field_ranges_use_inputs_and_locals(self):
        fn = self.export("""record Pair x y:word derive copy forget
fragment Read(place row, place dst) local x
  with edit row as ..
    dst +%= x
  place row.x, part = row.y
  dst +%= x +% part
fragment Expose(place row, syntax y)
  place row(..)
fragment Add(place row, place dst) local x
  let .. row
  x = row.x +% 3
  dst +%= x
pub fn caller() -> a b c:word
  x := 99
  y := 93
  item := Pair(2,4)
  total := 0
  static expand round in [0 1]
    expand Read(item,total)
  expand Expose(item,last)
  expand Add(item,total)
  return x, y, total +% last
""", [])
        self.assertEqual(observe(fn), (99, 93, 25))
        self.check_framed("sourceProgram")

    def test_fragment_selected_names_need_a_binding(self):
        source = """fragment Choose syntax names
  static expand name in names
    {name}:word := 17
pub fn caller() -> a b c:word
  expand Choose [first last]
  return first, last, first +% last
"""
        self.assertEqual(observe(self.export(source, [])), (17, 17, 34))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("in names", "in [first last]"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "list 'first' after local")

    def test_fragment_lenders_and_fields_ignore_caller_groups(self):
        (self.work / "provider.vive").write_text("""record Row len:word derive copy forget
signature Bounds len:word
signature Data src:bytes
fn length ..part:Bounds -> n:word => part.len
fn scale(len:word):word => len *% 10
fn tail(src:bytes) -> view:bytes@src => src[1..]
pub fragment Measure(place dst)
  text := "abc"
  part := Row(text.len)
  pick := fn(..part:Data) -> view:bytes@part.src
    guard part.src.len > 0
    return tail(..part)
  suffix:bytes@text := pick(text)
  dst = scale(..part) +% part.len +% length(..) +% suffix.len
""")
        fn = self.export("""import provider (Measure)
signature Meta len:word
pub fn caller ..part:Meta -> size other:word
  expand Measure(size)
  other = part.len
""", [WORD])
        self.assertEqual(observe(fn, 91)[:2], (38, 91))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_fragment_qualifiers_follow_their_source(self):
        provider = self.work / "provider.vive"
        source = """type Small = u8
fn value(bits:word):word => bits
pub fragment Count(place dst, syntax source)
"""
        provider.write_text(source + "  dst = word(Small.max) +% source.max +% source.inner.bits.bits[0] +% value(..source.inner)\n")
        fn = self.export("""import provider (Count)
type Small = u16
signature Entry bits:word
signature Meta max:word ..inner:Entry
pub fn caller ..Small:Meta -> result other:word
  own:Small := Small(Small.max)
  get := fn(..Small:Meta) -> n:word
    expand Count(n,Small)
  result = get(11, Small.inner.bits)
  other = word(own)
""", [WORD, WORD])
        self.assertEqual(observe(fn, 91, 7)[:2], (274, 91))
        self.check_framed("sourceProgram", "sourceEvaluation")
        provider.write_text(source + "  invoke value(..Small.inner, dst)?\n")
        self.assert_rejected([VIVE, "check", self.source], "pass the input group 'Small'")

    def test_fragment_private_places_preserve_literal_callees(self):
        (self.work / "provider.vive").write_text("""type Lane<T> = T
type Next = u16
fn adjust(n:word):word => n +% 5
pub fragment Compute(place x, place y, place z)
  Lane:Lane<u8> := Lane<u8>(255)
  Next := fn(n:word) => n +% 3
  adjust:word := adjust(255)
  y = Next(255)
  x = word(Lane +% 1)
  z = adjust
""")
        fn = self.export("""import provider (Compute)
type Lane<T> = T[1]
fn adjust(n:word):word => n
pub fn caller() -> a b c:word
  expand Compute(a,b,c)
""", [])
        self.assertEqual(observe(fn), (0, 258, 260))
        self.check_framed("sourceProgram")

    def test_fragment_workers_return_loans_from_a_formal_and_a_capture(self):
        fn = self.export("""record Job value:word derive copy forget
fragment Bind(place loan, syntax name, syntax f, syntax g)
  f := fn(loan:&Job) -> current:&word@loan
    return &loan.value
  g := fn({name}:&Job) -> current:&word@loan
    return &loan.value
pub fn caller() -> a b c:word
  first:Job := Job(11)
  second:Job := Job(17)
  held:&Job := &first
  loan:&Job := &second
  expand Bind(held, loan, chosen, saved)
  p := chosen(..)
  q := saved(..)
  ref.word(a,p)
  ref.word(b,q)
  drop(p)
  drop(q)
  return a, b, first.value
""", [])
        self.assertEqual(observe(fn), (17, 11, 11))
        self.check_framed("sourceProgram")

    def test_defaulted_worker_positions_keep_lender_order(self):
        source = """opaque record Side anchored bytes index:word
opaque record Pair paired left right left right:Side
fn pair(a b:bytes) -> out:Pair@a&b
  return Pair(Side(0), Side(0))
fn observe(a b:bytes, take p:Pair@a&b):word
  unpack p l r
  unpack l li
  unpack r ri
  return a[li] *% 100 +% b[ri]
fragment Bind(place base, place other, syntax g, syntax outer, syntax name=loan) local q missed
  g := fn({outer}:bytes, sub:word):word
    task := fn({name}:bytes) -> current:Pair@{name}&{outer} ! missed:Pair@{outer}&base
      if sub == 1
        bad := pair({outer}, base)
        fail move bad
      return pair({name}, {outer})
    if try invoke task(loan: other, current: q, missed: missed)
      return observe(other, {outer}, move q)
    return observe({outer}, base, move missed)
pub fn caller(pick:word):word
  held := "A"
  loan := "B"
  extra := "C"
  expand Bind(held, extra, saved, arg)
  return saved(loan, pick)
"""
        fn = self.export(source, [WORD], outputs=1)
        self.assertEqual([observe(fn, i) for i in range(2)], [(6766,), (6665,)])
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("observe({outer}, base", "observe(base, {outer}"))
        self.assert_rejected([VIVE, "check", self.source], "different ordered pair")

    def test_nested_lenders_preserve_both_exits(self):
        source = """record Job value:word derive copy forget
fragment Bind(place saved, place other, syntax g) local q missed
  g := fn(outer:&Job, pick:word):word
    nested := fn(inner:&Job) -> current:&word@inner|saved ! missed:&word@outer
      if pick == 1
        fail &outer.value
      if pick == 2
        return &inner.value
      return &saved.value
    let value:word
    if try invoke nested(other, q, missed)
      ref.word(value,q)
      drop(q)
      return value
    ref.word(value,missed)
    drop(missed)
    return value
pub fn caller(pick:word):word
  first := Job(11)
  second := Job(17)
  third := Job(23)
  held:&Job := &first
  loan:&Job := &second
  extra:&Job := &third
  expand Bind(held,extra,run)
  return run(loan,pick)
"""
        alternate = source.replace("@outer", "@inner").replace("fail &outer", "fail &inner")
        for program, refused in ((source, 17), (alternate, 23)):
            fn = self.export(program, [WORD], outputs=1)
            self.assertEqual([observe(fn, i) for i in range(3)], [(11,), (refused,), (23,)])
            self.check_framed("sourceProgram")
            self.source.write_text(program.replace("@inner|saved", "@saved"))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive")

    def test_nested_worker_lenders_follow_their_supplier(self):
        source = """record Job value:word derive copy forget
signature Data(job:&Job)
fragment Bind(place held, syntax g)
  g := fn(..outer:Data):word
    middle := fn(..peer:Data):word
      get := fn(..inner:Data) -> cell:&word@outer.job
        return &outer.job.value
      last := Job(7)
      q := get(&last)
      let v:word
      ref.word(v,q)
      drop(q)
      return held.value *% 100 +% v *% 10 +% peer.job.value
    next := Job(5)
    return middle(&next)
fragment Relay(place held,syntax g)
  expand Bind(..)
pub fn caller():word
  first := Job(1)
  row := Job(3)
  expand Relay(first,saved)
  return saved(&row)
"""
        fn = self.export(source, [], outputs=1)
        self.assertEqual(observe(fn), (135,))
        self.check_framed("sourceProgram", "sourceEvaluation")
        self.source.write_text(source.replace("return &outer", "return &inner"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive")
        capture = source.replace("@outer.job", "@held").replace("&outer.job.value", "&held.value")
        self.assertEqual(observe(self.export(capture, [], outputs=1)), (115,))
        self.source.write_text(capture.replace("@held", "@first"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "unknown borrow source")

    def test_a_supplied_signature_opens_the_worker_field(self):
        fn = self.export("""record Job value:word derive copy forget
signature Input(edit item.value:Job)
fragment Start(place dst, syntax apply)
  expand apply(dst,Input)
fragment Take(place dst, syntax header)
  item := Job(3)
  value := word(2)
  worker := fn(..header):word
    value = value +% 1
    return value
  sample := Job(7)
  n := worker(edit sample)
  dst = n *% 10 +% sample.value
pub fn caller() -> result:word
  expand Start(result,Take)
""", [], outputs=1)
        self.assertEqual(observe(fn), (88,))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_relayed_signature_keeps_its_field_and_edit_mode(self):
        source = """record Item value:word derive copy forget
record Pair left:Item right:Item derive copy forget
signature Left(edit row.left.value:Pair)
signature Right(edit row.right.value:Pair)
fragment Relay(place dst,syntax apply,syntax header)
  expand apply(dst,header)
fragment Change(place dst,syntax header)
  worker := fn(..header):word
    value = 9
    return word(0)
  pair := Pair(Item(1),Item(2))
  done := worker(edit pair)
  dst = pair.left.value *% 10 +% pair.right.value
pub fn caller() -> result:word
  static for selected in [HEADER]
    expand Relay(result,Change,selected)
"""
        for header, result in (("Left", 92), ("Right", 19)):
            with self.subTest(header=header):
                program = source.replace("HEADER", header)
                self.assertEqual(observe(self.export(program, [], outputs=1)), (result,))
                self.check_framed("sourceProgram")
                self.source.write_text(program.replace(f"{header}(edit ", f"{header}("))
                self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                                     "assignment requires an edit parameter")

    def test_a_relay_can_supply_a_read_only_worker_signature(self):
        fn = self.export("""record Item value:word derive copy forget
record Pair left:Item right:Item derive copy forget
signature Sample(row.left.value:Pair)
fragment Relay(place dst,syntax apply,syntax header)
  expand apply(..)
fragment Take(place dst,syntax header)
  worker := fn(..header):word => value
  pair := Pair(Item(6),Item(8))
  dst = worker(pair)
pub fn caller() -> result:word
  expand Relay(result,Take,Sample)
""", [], outputs=1)
        self.assertEqual(observe(fn), (6,))

    def test_worker_lender_needs_its_own_group_member(self):
        source = """signature Data slot:&owner
fragment Bind(syntax g, syntax group, syntax key=loan)
  g := fn(..{group}:Data):word
    inner := fn({key}:word) -> r:&owner@{group}.slot
      return &{group}.slot
    r := inner(3)
    return r[0]
pub fn caller():word
  using a := owner.from(5)
  expand Bind(saved,loan)
  return saved(&a)
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (5,))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("@{group}", "@{key}"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "unknown borrow source")

    def test_fragment_worker_group_can_share_a_captured_record_name(self):
        source = """record Item n:word derive copy forget
record Job value:Item derive copy forget
signature Data(value:Item)
fragment Bind(place loan, syntax g, syntax name=loan)
  captured := loan
  g := fn({name}:Job):word
    inner := fn(..{name}:Data):word
      return captured.value.n *% 10000 +% loan.value.n *% 100 +% {name}.value.n
    return inner(Item(23))
pub fn caller() -> own supplied:word
  held := Job(Item(11))
  next := Job(Item(17))
  expand Bind(held, first)
  expand Bind(held, second, arg)
  return first(next), second(next)
"""
        fn = self.export(source, [], outputs=2)
        self.assertEqual(observe(fn), (112323, 111123))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_selected_worker_labels_keep_list_cells_separate_from_captures(self):
        source = """record Job value:word derive copy forget
signature Data(value:word)
fragment Bind(place dst, place first, place last, syntax names=[first last])
  static for a b in names
    worker := fn(input:Job, ..tail:Data):word
      return a.value *% 1000 +% b.value *% 100 +% input.value *% 10 +% tail.value
    dst = worker(Job(3), 4)
pub fn caller() -> result:word
  input := Job(1)
  tail := Job(2)
  expand Bind(result,input,tail)
"""
        for body in (source, source.replace("in names", "in [first last]")):
            fn = self.export(body, [], outputs=1)
            self.assertEqual(observe(fn), (1234,))
            self.check_framed("sourceProgram", "sourceEvaluation")

    def test_fragment_workers_forward_their_bound_input_groups(self):
        fn = self.export("""record Row value:word derive copy forget
signature S value:word
fn fetch ..`true`:S ..other:S -> total:word => `true`.value +% other.value
fragment Grab(place dst, syntax `true`, syntax `other`)
  guard true
  dst = fetch(..) +% `other`.value
fragment Plain(place dst, syntax `true`)
  dst = `true`.value
fragment Work(place dst)
  `true` := Row(19)
  f := fn(..`true`:S, ..read:S) -> value:word
    expand Grab(value, `true`, read)
  both := f(7,5)
  expand Plain(dst, ..)
  dst +%= both
pub fn caller ..`true`:S -> result original:word
  expand Work(result)
  original = `true`.value
""", [WORD])
        self.assertEqual(observe(fn, 91)[:2], (36, 91))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_worker_member_stays_one_compact_operand(self):
        fn = self.export("""signature Args(x:word)
fragment Sum(place saved)
  f := fn(..key:Args):word
    let n:word
    add n key.x saved
    return n
  return f(3)
pub fn caller(seed:word):word
  expand Sum(seed)
""", [WORD])
        self.assertEqual(observe(fn, 4)[0], 7)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_worker_group_labels_preserve_call_modes(self):
        source = """fn Bump(edit dst:word,take n:word):word
  dst = dst +% n
  return dst
signature Args(x:word)
fn Score(..a:Args, y:word):word => a.x +% y
fragment Sum(left:word, right:word)
  f := fn(..a:Args, ..b:Args):word
    dst := a.x
    amount := b.x
    let out:word
    invoke Bump(edit dst, move amount, out)?
    return dst +% out
  return f(left,right)
pub fn caller(seed:word):word
  n := word(3)
  expand Sum(seed,n)
"""
        self.assertEqual(observe(self.export(source, [WORD]), 4)[0], 14)
        self.check_framed("sourceProgram", "sourceEvaluation")
        for first in ("..a", "a.x"):
            ranged = source.replace("return dst +% out", f"return Score({first},b.x)")
            self.assertEqual(observe(self.export(ranged, [WORD]), 4)[0], 7)
            self.check_framed("sourceProgram", "sourceEvaluation")
        self.source.write_text(source.replace("move amount", "`move` amount"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"])

    def test_forwarding_and_direct_edits_choose_the_same_field(self):
        source = """record Row i j k:word derive copy forget
fragment Write(place row, syntax key)
  row.{key} = 9
fragment Pick(place row, syntax item)
  static for other in [k]
    expand Write(row,item)
fragment Relay(place row, syntax input)
  expand Pick(row,input)
pub fn caller() -> first second third:word
  dst := Row(1,2,3)
  static for key in [j]
    expand Relay(dst,key)
  return dst.i, dst.j, dst.k
"""
        direct = source.replace("expand Write(row,item)", "row.{item} = 9")
        for program in (source, direct):
            self.assertEqual(observe(self.export(program, [])), (1, 9, 3))
            self.check_framed("sourceProgram", "sourceEvaluation")

    def test_an_explicit_override_changes_the_worker_lender(self):
        source = """record Cell value:word derive copy forget
signature Pair lane_i:&Cell lane_j:&Cell
fragment Borrow(place dst, syntax label)
  f := fn(..g:Pair) -> result:&word@g.lane_{label}
    return &g.lane_j.value
  a := Cell(1)
  b := Cell(2)
  r := f(&a,&b)
  ref.word(dst,r)
  drop(r)
fragment Choose(place dst, syntax lender=j)
  expand Borrow(dst,lender)
pub fn caller() -> value:word
  static for lender in [i]
    expand Choose(value)
"""
        for program in (source, source.replace("lane_", "")):
            self.assertEqual(observe(self.export(program, [], outputs=1)), (2,))
            self.check_framed("sourceProgram", "sourceEvaluation")
            self.source.write_text(program.replace("Choose(value)", "Choose(value,lender)"))
            self.assert_rejected([VIVE, "check", self.source], "must derive")

    def test_forwarded_move_label_names_the_inner_worker_input(self):
        fn = self.export("""fragment Digits(place a, place `move`)
  return a *% 10 +% `move`
fragment Pick(place dst, place saved, syntax key)
  outer := fn({key}:word):word
    inner := fn(`move`:word):word
      expand Digits(saved,..)
    return inner(9)
  dst = outer(2)
pub fn caller(`move`:word) -> dst:word
  expand Pick(dst,`move`,`move`)
""", [WORD])
        self.assertEqual(observe(fn, 5)[0], 59)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_fragment_range_uses_the_nearest_worker_with_that_role(self):
        source = """signature First(i:word)
signature Second(j:word)
fragment Read(syntax i)
  return i
fragment Inside(place dst, syntax i) local f
  static for S in [First, Second]
    f := fn(..S):word
      expand Read(..)
    dst +%= f(7)
fragment Wrap(place dst, syntax i) local w d
  w := fn(..First):word
    d := 0
    expand Inside(d,..)
    return d
  dst = w(13)
pub fn caller() -> answer:word
  expand Wrap(answer,(11 +% 12))
"""
        fn = self.export(source, [])
        self.assertEqual(observe(fn)[0], 20)
        self.check_framed("sourceEvaluation")


    def test_inherited_worker_forwards_the_innermost_edit(self):
        source = """signature Both(edit i:word, edit alt:word)
fn bump(edit i:word)
  i +%= 10
fragment Relay(place i)
  bump(..)
fragment Apply(place x, place y, place answer)
  f := fn(..Both):word
    static for i in [alt]
      bump(..)
      expand Relay(i)
    return i
  answer = f(edit x,edit y)
pub fn caller() -> a b c:word
  a = 7
  b = 5
  expand Apply(a,b,c)
"""
        for header in ("..Both", "edit i:word, edit alt:word"):
            fn = self.export(source.replace("..Both", header), [])
            self.assertEqual(observe(fn), (7, 25, 7))
            self.check_framed("sourceEvaluation")


    def test_fragment_worker_forwards_its_authored_names(self):
        source = """fragment Bind(place x, syntax f)
  f := fn(edit x y:word) -> result:word
    x +%= y
    result = x
  y := 2
  inner := f(..)
pub fn caller() -> a b c:word
  base := 11
  x := 3
  y := 4
  expand Bind(base, g)
  a = g(..)
  return a, x, base
"""
        fn = self.export(source, [])
        self.assertEqual(observe(fn), (7, 7, 13))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("  x := 3\n", "").replace("return a, x, base", "return a, y, base"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "no visible place 'x' to forward")

    def test_fragment_worker_opens_its_own_result_place(self):
        fn = self.export("""record Cell item other:word derive copy forget
signature Bump(edit row:Cell) -> item:word
fragment Read(place out, syntax arg)
  f := fn:Bump
    with edit row as ..
      item +%= 1
    return row.item
  out = f(edit arg)
pub fn caller() -> a b c:word
  item := 99
  input := Cell(2,1)
  expand Read(a,input)
  return a, input.item, item
""", [])
        self.assertEqual(observe(fn), (3, 3, 99))
        self.check_framed("sourceProgram")

    def test_fragment_worker_roles(self):
        fn = self.export("""fn next(x:word):word => x +% 1
fragment Compute(place dst)
  f := fn(x:word) => next(..)
  dst = f(7)
pub fn caller(x:word) -> a b c:word
  expand Compute a
  return a, x, a +% x
""", [WORD])
        self.assertEqual(observe(fn, 50), (8, 50, 58))
        self.check_framed("sourceProgram")

    def test_fragment_call_keeps_its_binding(self):
        source = """fn worker(n:word):word => n +% 17
fragment Choose(place dst, syntax callback)
  left := worker(2)
  dst = left +% callback(3)
namespace job
  fn worker(n:word):word => n +% 43
  fn named() -> value:word
    expand Choose(value, job_worker)
pub fn caller(base:word) -> a b c:word
  worker := fn(n:word) => n +% base
  expand Choose(a, worker)
  return a, worker(4), job_named()
"""
        self.assertEqual(observe(self.export(source, [WORD]), 10), (32, 14, 65))
        self.check_framed("sourceProgram")
        self.source.write_text(source.split("\n", 1)[1])
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "defining scope")

    def test_private_storage_names_in_indexed_edits(self):
        fn = self.export("""type Cursor = u8
codes Offset = First=1
record Position max:word
fragment Measure(place dst, n:word)
  Table:word[1] := ..0
  edit Table[0] as entry?
    entry = n
  using Cursor := Position(1)
  static for slot first in [Cursor.max Offset::First]
    `take`:word := slot -% word(first)
    static for item in [Table[`take`]]
      dst = item
pub fn caller(n:word) -> result untouched:word
  Table:word[1] := [91]
  buffer:word[1] := ..0
  let value:word
  expand Measure(value,n)
  edit buffer[0] as entry?
    entry = value
  return buffer[0], Table[0]
""", [WORD])
        self.assertEqual(observe(fn, 17)[:2], (17, 91))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_selected_array_and_index_keep_their_own_scopes(self):
        provider = self.work / "provider.vive"
        declaration = """pub codes Slot = Last=1
pub fragment Select(place dst, syntax other, syntax family, syntax idx=1)
  data:word[2] := [3,17]
  dst = 0
  static for item in [data[family::Last] other[family::Last] data[idx]]
    static for cell in [item]
      dst +%= cell
"""
        provider.write_text(declaration)
        fn = self.export("""import provider (Select, Slot as Issued)
codes Slot = Last=0
pub fn caller() -> defaults supplied:word
  let a b:word
  provided:word[2] := [2,7]
  choose := 0
  expand Select(a, provided, Issued)
  expand Select(b, provided, Slot, choose)
  return a, b
""", [])
        self.assertEqual(observe(fn)[:2], (41, 8))
        self.check_framed("sourceProgram", "sourceEvaluation")
        provider.write_text(declaration.replace("other[family::Last]", "other[choose]"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "fragment needs an input for 'choose'")

    def test_fragment_editor_requires_an_input(self):
        source = """record Pair x y:word derive copy forget
fragment Update(place row, place buf)
  with edit row as ..
    edit buf[0] as cell?
      cell = 3
pub fn caller() -> a b c:word
  row := Pair(1, 2)
  buf:u8[2] := ..0
  expand Update ..
  return row.x, row.y, word(buf[0])
"""
        self.assertEqual(observe(self.export(source, [])), (1, 2, 3))
        for name in ("row", "buf"):
            inputs = "place buf" if name == "row" else "place row"
            self.source.write_text(source.replace("place row, place buf", inputs))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                                 f"needs an input for '{name}'")

    def test_a_computed_suffix_keeps_the_assemblers_place_scope(self):
        source = """fragment Use(place dst,place slot)
  slot = 89
  dst = slot
fragment Relay(place dst,syntax stem,static tail=3,syntax name={stem}{tail})
  expand Use(dst,name)
pub fn caller() -> value after:word
  right3 := 29
  static for x in [right]
    expand Relay(value,x)
  after = right3
"""
        self.source.write_text(source)
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "needs an input for 'right3'")
        supplied = source.replace("Relay(value,x)", "Relay(value,x,3,right3)")
        self.assertEqual(observe(self.export(supplied, [], outputs=2)), (89, 89))

    def test_joined_alias_cannot_read_or_assign_a_caller_local(self):
        source = """fragment Access(place dst,syntax field,syntax slot={field}_Offer)
  BODY
fragment Relay(place dst,syntax field)
  expand Access(..)
pub fn caller() -> seen after:word
  middle_Offer := 11
  right_Offer := 23
  expand Relay(seen,middle)
  after = right_Offer
"""
        read = "task := fn(x:word) -> result:word\n    return slot\n  dst = task(0)"
        write = "slot = 99\n  dst = 0"
        for body, result in ((read, (23, 23)), (write, (0, 99))):
            omitted = source.replace("BODY", body)
            self.source.write_text(omitted)
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                                 "needs an input for 'middle_Offer'")
            supplied = omitted.replace("Relay(seen,middle)", "Access(seen,right,right_Offer)")
            self.assertEqual(observe(self.export(supplied, [], outputs=2)), result)

    def test_fragment_physical_forwarding(self):
        fn = self.export("""fn shift(by:word, edit n:word) -> value:word
  n +%= by
  return n
fragment Shift(syntax n, syntax value)
  invoke shift(2 +% 3, ..) ?
pub fn caller(val n:word) -> changed original result:word
  changed = 0
  expand Shift changed result
  return changed, n, result
""", [WORD])
        self.assertEqual(observe(fn, 14), (5, 14, 5))
        self.check_framed("sourceProgram")

    def test_literal_and_interpolated_members(self):
        fn = self.export("""record Pair key other:word derive copy forget
codes Signal = key=11 other=20
codes Role = Busy=3
fragment Select(syntax member,place row,place dst)
  saved:word := row.{member}
  dst += saved + Signal::{member}
fragment Bits(place dst)
  static low := Role::Busy.mask
  dst += low
static codes Options columns cost:u8 flags:u8=0
  static maskValue := Role::Busy.mask
  static for key in [other]
    {key} Signal::{key} flags: maskValue
pub fn caller() -> direct forwarded bits:word
  guard Options::other.flags == 8 && Options::other.cost == 20
  saved := 42
  a := 0
  b := 0
  static for key in [other]
    p := Pair(key: 1, {key}: 5)
    a += p.key + p.{key} + Signal::key + Signal::{key}
    expand Select(key,p,b)
  expand Bits(saved)
  return a, b, saved
""", [])
        self.assertEqual(observe(fn), (37, 25, 50))
        self.check_framed("sourceProgram")

    def test_declaration_catalog_origins(self):
        (self.work / "book.vive").write_text("""pub static table Rows
  A 9, B 3
codes Signal = A=11 B=5
pub family Build(name, entries, incoming, defaults)
  static for i, names in [Rows entries defaults]
    static for key n in names
      static extra := Signal::{key} + incoming::{key}
      fn {name}_{i}_{key}():word => n + extra
codes Strides = Stride=100
pub family Derive(entries,incoming,defaults)
  static codes Derived
    static for i, names in [defaults entries]
      static for key n in names
        static for _ step in Strides
          static value := step * i + n + Signal::{key} + incoming::{key}
          {key}_{i}=value
pub family Limit(cap,plain)
  static codes Bounds columns mark:bytes capacity:u16 next:u16 plain:u16 signal:u8
    static next := cap +% 1
    (Full Alias) b"π(" cap next plain Signal::A
""")
        fn = self.export("""import book (Build, Derive, Limit, Rows as Issued)
static table Rows
  A 4, B 7
codes Signal = A=1 B=2 C=3
instantiate Build(weight, Rows, Signal, Issued)
instantiate Derive(Rows, Signal, Issued)
instantiate Limit(u8(255), (0xff))
pub fn caller() -> literal supplied defaulted:word
  guard Bounds::Full.capacity == 255 && Bounds::Alias.plain == 255
  guard Bounds::Alias.next == 0 && Bounds::Alias.signal == 11
  a := weight_0_A() + weight_0_B()
  b := weight_1_A() + weight_1_B()
  c := weight_2_A() + weight_2_B()
  guard Derived::A_0 == weight_0_A() && Derived::B_0 == weight_0_B()
  guard Derived::A_1 == 100 + weight_1_A() && Derived::B_1 == 100 + weight_1_B()
  return a, b, c
""", [])
        self.assertEqual(observe(fn), (31, 30, 31))
        self.check_framed("sourceProgram")

    def test_static_arithmetic_combines_both_catalogs(self):
        (self.work / "book.vive").write_text("""codes Sizes = W=3
pub family Measure(part)
  static delta := Sizes::W
  static count := part + delta
  static if count > part
    fn measured():word => count
""")
        fn = self.export("""import book (Measure)
codes Sizes = W=4
instantiate Measure(Sizes::W)
pub fn caller():word => measured()
""", [])
        self.assertEqual(observe(fn)[0], 7)
        self.check_framed("sourceProgram")

    def test_generated_catalog_scope(self):
        (self.work / "book.vive").write_text("""codes Flag = Active=30
static table Weights
  20
fragment Add syntax weights syntax total
  static for n in weights
    total += n
pub family Build(name)
  codes Flag = Active=5
  static table Weights
    1, 2, 3
  fn name():word
    total := Flag::Active
    expand Add(Weights, total)
    return total
pub fragment Other syntax total
  total += Flag::Active
  expand Add(Weights, total)
""")
        fn = self.export("""import book (Build, Other)
instantiate Build(inside)
pub fn caller() -> first second both:word
  a := inside()
  b := 0
  expand Other(b)
  return a, b, a + b
""", [])
        assert observe(fn) == (11, 50, 61)
        self.check_framed("sourceProgram")

    def test_defaulted_physical_template(self):
        fn = self.export("""family Pair(name, step=7)
  pub proc name(n a? b? sum?:word) ok = a b sum err =
    add a n step
    add b a step
    add sum a b
    return ok
  end
instantiate Pair(caller)
""", [WORD])
        assert observe(fn, 3) == (10, 17, 27)

    def test_fragment_record_selector_supplies_names(self):
        source = """record Pair first second:word derive copy forget
fragment Bump(place row, syntax fields)
  static for field in fields(..)
    row.{field} +%= 1
pub fn caller(base:word) -> a b c:word
  first := base
  row := Pair(first,9)
  expand Bump(row,Pair)
  return row.first, row.second, first
"""
        fn = self.export(source, [WORD])
        self.assertEqual(observe(fn, 3), (4, 10, 3))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("fields(..)", "fields"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "select record fields with 'Pair(..)'")
        self.source.write_text(source.replace("row.{field}", "first"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "needs an input for 'first'")

    def test_family_layout_uses_selected_types(self):
        (self.work / "book.vive").write_text("""type Lane = u8
pub family Grid(T)
  pub fn caller() -> a b c:word
    return sizeof<Lane[6]>(), sizeof<T[2]>(), sizeof<T>()
""")
        fn = self.export("""import book (Grid)
type Lane = u16
instantiate Grid(Lane)
""", [])
        self.assertEqual(observe(fn), (6, 4, 2))
        self.check_framed("sourceProgram")

    def test_fragment_catalog_origins(self):
        (self.work / "book.vive").write_text("""static table Rows
  A 9, B 3
codes Signal = A=11 B=5
pub fragment Tally syntax entries syntax tags syntax x syntax y syntax flags
  static for key n in Rows
    x += n + Signal::{key}
  static for key n in entries
    y += n + tags::{key}
  static bits := maskof(Signal, B)
  flags = bits + maskof(tags, A) + {(10 * Signal::*.len + tags::*.len)}
""")
        fn = self.export("""import book (Tally)
static table Rows
  A 4, B 7
codes Signal = A=1 B=2 C=3
pub fn caller() -> literal supplied flags:word
  a := 0
  b := 0
  expand Tally(Rows, Signal, a, b, flags)
  return a, b, flags
""", [])
        assert observe(fn) == (28, 14, 57)
        self.check_framed("sourceProgram")

    def test_private_static_name_preserves_caller_place(self):
        fn = self.export("""fragment Read(place dst)
  static number := 7
  static if number == 7
    dst = number
  static else
    dst = 0
pub fn caller(n:word) -> dst other:word
  number := n
  expand Read(dst)
  other = number
""", [WORD])
        self.assertEqual(observe(fn, 91)[:2], (7, 91))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_private_columns(self):
        (self.work / "cost.vive").write_text("""codes Price columns value:u8
  Cheap 7
  Dear 11
pub family Build(name)
  pub fn name(i:word):word => Price::value[i] + Price::Cheap.value
pub fragment Add syntax i syntax dest
  dest += Price::value[i] + Price::Cheap.value
""")
        fn = self.export("""import cost (Build, Add)
codes Price columns value:u8
  Cheap 2
  Dear 1
instantiate Build(issued)
pub fn caller(i:word) -> first total own:word
  base := issued(i)
  out := base
  expand Add(i, out)
  return base, out, Price::value[i]
""", [WORD])
        assert observe(fn, 0) == (14, 28, 2)
        assert observe(fn, 1) == (18, 36, 1)
        self.check_framed("sourceProgram")
        emitted = self.work / "entry.vive"
        subprocess.run([VIVE.with_name("surfaceCompiler"), "emit-core-export", self.source,
                        "--entry", "caller", "--output", emitted], check=True)
        expected = subprocess.check_output([VIVE, "run", self.source, "caller", "1"])
        assert subprocess.check_output([VIVE, "run", emitted, "caller", "1"]) == expected

    def test_editor_result_type_origins(self):
        (self.work / "weigh.vive").write_text("""type Tag = u8
pub fragment Measure(place cells, syntax narrow, syntax wide, syntax Shape)
  edit cells[0] as n -> narrow:Tag, wide:Shape?
    yield Tag(n), Shape(n)
""")
        fn = self.export("""import weigh (Measure)
type Tag = u16
pub fn caller() -> small big:word
  xs:array<word,1> := [255]
  expand Measure(xs, left, right, Tag)
  return word(left +% 1), word(right +% 1)
""", [])
        assert observe(fn)[:2] == (0, 256)
        self.check_framed()

    def test_local_function_type_origins(self):
        (self.work / "weigh.vive").write_text("""type Tag = u8
fn bump<T:integer>(x:word):word => word(T(x) +% 1)
pub fragment Measure(place direct, place mixed, place src, syntax Shape) local calc
  calc := fn(x:word):word
    return bump<Tag>(x) *% 3 +% bump<Shape>(x)
  direct = bump<Tag>(src)
  mixed = calc(src)
""")
        fn = self.export("""import weigh (Measure)
type Tag = u16
pub fn caller(n:word) -> lit mix:word
  let a b:word
  expand Measure(a, b, n, Tag)
  return a, b
""", [WORD])
        assert observe(fn, 255)[:2] == (0, 256)
        self.check_framed()

    def test_nested_template_call_origins(self):
        (self.work / "weigh.vive").write_text("""fn item_cost(x:word): word
  return x * 11
pub fragment Tally syntax callback syntax literal syntax supplied
  static for x in 1..=2
    static if x > 0
      literal += item_cost(x)
      supplied += callback(x)
pub fragment Pick syntax one syntax calls syntax cost
  static for operation in [item one]
    static for repeated in [operation]
      cost += {repeated}_cost(2)
  static for selected in calls
    cost += selected(3)
""")
        fn = self.export("""import weigh (Tally, Pick)
fn item_cost(x:word): word
  return x * 3
pub fn caller() -> local_cost supplied_cost selected_cost:word
  a := 0
  b := 0
  c := 0
  expand Tally(item_cost, a, b)
  expand Pick(item, [item_cost], c)
  return a, b, c
""", [])
        assert observe(fn) == (33, 9, 37)

    def test_static_boolean_bindings(self):
        source = """codes Mode = Wide=3
pub fn caller(x:word) -> mask choice count:word
  static wide := 1 < 2
  static selected := if wide then true else false
  static bits := maskof(Mode, Wide: selected)
  static if selected || 7 / 0 == 1
    count = 2
  static else
    count = 3
  mask = bits
  choice = if selected then x else 0
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 9) == (8, 9, 2)
        for test in ("1", "true || 2", "if wide then true else 0"):
            self.source.write_text(source.replace("selected || 7 / 0 == 1", test))
            self.assert_rejected([VIVE, "check", self.source], "bool condition")

    def test_static_byte_literals(self):
        fn = self.export(r"""static codes Label columns message:bytes
  static marker := b"A\0é\xff"
  static if marker.len == 5 && marker.stride == 1
    Greeting marker
family Measure k
  fn {k}() -> n:word ! reason:word
    static marker := b"\\\"{k}"
    return marker.len
instantiate Measure size
pub fn caller() -> length last blank:word
  static blankText := ""
  msg := Label::Greeting.message
  guard msg[..4] == "A\0\u{e9}"
  return size(), msg[4], blankText.len
""", [])
        assert observe(fn) == (5, 255, 0)

    def test_forwarded_table_cells(self):
        source = """family Sums items missing
  static for label values in [filled items, empty missing]
    fn sum_{label} -> n:word
      x := 0
      static for i in values
        x += i
      return x
instantiate Sums([2,3], [])
pub fn caller() -> a b c:word
  return sum_filled(), sum_empty(), 0
"""
        assert observe(self.export(source, [])) == (5, 0, 0)

    def test_forwarded_value_cells(self):
        fn = self.export("""family Terms first last
  static for key arg in [left first, right last]
    fn value_{key}(x:word) -> y:word => word(arg)
instantiate Terms((x +% 1), u8.max)
pub fn caller(x:word) -> a b c:word
  return value_left(x), value_right(x), x
""", [WORD])
        assert observe(fn, 3) == (4, 255, 3)

    def test_selected_fields(self):
        fn = self.export("""record Point x y:word derive copy forget
fragment add_fields(item:Point, place sum)
  static for T in [u8]
    static for value in [item.x, T.max]
      sum +%= word(value)
pub fn caller(n:word) -> x y total:word
  p:Point := .(n, 7)
  sum := 0
  expand add_fields(p, sum)
  q:Point := .(static for field in [p.y p.x] => field)
  return q.x, q.y, sum
""", [WORD])
        assert observe(fn, 5) == (7, 5, 260)

    def test_selected_static_properties(self):
        fn = self.export("""codes Color = White=4 Black=1
static codes Meta
  static len := 3
  static White := 8
  static if Color::White < White && Color::*.len < len
    static for label prop in [High u8.max, Count Color::*.len]
      static value := prop
      label=value
family Read len White
  pub fn caller() -> count limit total:word
    sum := Color::White
    static for i in ..len
      sum +%= i
    static for prop in [Color::*.len u16.max]
      static n := prop
      static if prop > 1
        sum +%= n
    return Meta::Count, Meta::High, sum
instantiate Read(3, 8)
""", [])
        assert observe(fn) == (2, 255, 65544)

    def test_qualified_column_cells(self):
        fn = self.export("""codes Span columns stop:word
  First 2
  Last 6
static table Bounds
  Span::First.stop, Span::Last.stop
family Total last
  pub fn caller() -> sum limit mask:word
    acc := 0
    static for bound in Bounds
      static n := bound
      acc +%= n
    return acc, last, Span::Last.mask
instantiate Total(Span::Last.stop)
""", [])
        assert observe(fn) == (8, 6, 2)

    def test_computed_static_bounds(self):
        source = """codes Level = A B C
static for i in Level::B..=Level::C
  fn param_{i}():word => i
static codes Items
  static for i in ..=Level::*.len
    Item{i}=i
fn pair(x y:word):word => x *% 10 +% y
pub fn caller() -> count pairValue total:word
  static n := 4
  acc := 1
  static for i in u64.max..=u64.max
    acc +%= i
  static for n in ..(if n > 0 then n - 1 else 1 / 0)
    acc +%= n
  static for k in Level::*.len..(
    2 + n)
    acc +%= k
  result := pair(static for k in (Level::*.len - 1)
    ..=(n - 1) => k)
  return Items::Item3, result, param_2() +% acc
"""
        assert observe(self.export(source, [])) == (3, 23, 17)
        self.source.write_text(source.replace("Level::*.len..(\n    2", "Level::*.len..\n    (2"))
        self.assert_rejected([VIVE, "check", self.source], "keep a static selection on one logical line")

    def test_imported_static_length(self):
        labels = self.work / "labels.vive"
        labels.write_text("""family Labels T
  pub codes Device{T} = First=8 Last=3
  pub static table Counts
    Members
instantiate Labels Level
""")
        (self.work / "middle.vive").write_text("pub import labels (DeviceLevel as Level, Counts)\n")
        source = """import middle (Level, Counts)
static codes Summary
  static count := Level::*.len
  static for label in Counts
    label=count
type Samples = u16[Level::*.len]
pub fn caller() -> size total width:word
  static n := if true then Level::*.len else Missing.len
  return n, Summary::Members, sizeof<Samples>() +% sizeof<u8[Level::First]>()
"""
        assert observe(self.export(source, [])) == (2, 2, 12)

    def test_qualified_catalog_selectors(self):
        (self.work / "palette.vive").write_text("""pub codes Color columns width:u8
  Red 4
  Blue 9
pub static table Sizes
  small 3, large 5
pub codes Shade = Pale Dark Extra Warm
pub fragment Inspect(syntax source, static expected)
  static for Selected in [source]
    static count := Selected::*.len
    guard count == expected && Color::*.len == 2
    static for tag value in Selected
      static if value == 1
        guard Selected::{tag}.mask == 2
        guard Color::width[1] == 9
pub fragment Extent(place sequence)
  static for items in [sequence]
    static for size in [items.len]
      guard size == 1 && Color::Blue.width == 9
""")
        fn = self.export("""import palette as p
codes Order columns tag:u8<p.Color> bits:u8<p.Color.mask>
  First Blue Red
  Second Red Blue
codes Color = First Last Extra
codes Totals = Total=8
static for name n in Totals
  fn name():word => n
family Mirror(input)
  static codes Counts
    static for key n in input
      key=n
    static for key n in Totals
      key=n
instantiate Mirror(p.Sizes)
fragment Verify()
  static cap := u8(5)
  rows:Pair[1] := [.(3, 5)]
  static for entry in [rows[0]]
    guard word(entry.large) == cap.bits
  values:word[1] := [Counts::Total]
  static for _ n in Totals
    static for i in n..(n + 1)
      for value in values
        guard value == i
type Pixels = u8[p.Color::*.len]
record Pair repr C ..p.Sizes:u8 derive copy forget
pub fn caller(i:word) -> widths lengths flags:word
  total := 0
  static for key n in p.Sizes
    total += n
  expand Verify()
  expand p.Inspect(Color, 3)
  expand p.Inspect(p.Shade, 4)
  items:word[1] := [8]
  expand p.Extent(items)
  guard total == Total()
  guard total == Counts::small + Counts::large
  static w := p.Color::Blue.width
  label := nameof(p.Color, i)
  bits := p.Color::Blue.mask
  width := total + w + p.Color::width[i]
  size := label.len + p.Color::Blue + sizeof<Pixels>() + sizeof<Pair>() + p.Color::*.len
  match i as p.Color
    Red => return width, size, bits
    Blue => return width, size, Order::tag[0] + Order::bits[1]
    _ => fail
""", [WORD])
        assert observe(fn, 0) == (21, 10, 2)
        assert observe(fn, 1) == (26, 11, 3)

    def test_family_projected_collections(self):
        (self.work / "palette.vive").write_text("""pub static table Rows
  Blue 19, Red 31
pub static table Seed
  Start 4
pub family Paint(name, T, input, seed)
  pub static codes name lookup find_{name}
    columns width:T marker:u16=be"::"
    static for key value in seed
      key value
    static for key value in input
      key value
  pub static table Entries_{name} =
    static for key value in input
      (key, value)
""")
        fn = self.export("""import palette (Paint, Rows as Issued, Seed as First)
static table Rows
  Red 3, Blue 7
static table Seed
  Start 11
static for name in [Small]
  instantiate Paint(name, u8, Rows, Seed)
instantiate Paint(Large, u16, Issued, First)
namespace
  static codes Order
    static for key value in Entries_Large
      key=value
pub fn caller() -> ours theirs ordinal:word
  guard Order::Red == 31 && Large::Start.marker == 0x3a3a
  a := Small::Start.width + Small::Blue.width
  b := Large::Start.width + Large::Blue.width
  return a, b, find_Small("Red")
""", [])
        assert observe(fn) == (18, 23, 1)
        self.check_framed("sourceProgram")

        self.source.write_text(self.source.read_text().replace("Rows, Seed", "Rows, MissingSeed"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "palette.vive:8:29: S_SYNTAX: unknown table or code family 'MissingSeed'")

    def test_exported_projection_keeps_source_rows_private(self):
        (self.work / "provider.vive").write_text("""static table Hidden
  Fast 7
pub static table Modes =
  static for key value in Hidden
    (key, value)
pub static codes Mode lookup find_mode
  static for key value in Modes
    key=value
""")
        source = """import provider (Modes, Mode, find_mode)
pub fn caller() -> size code tag:word
  n := 0
  static for _ value in Modes
    n += value
  return n, Mode::Fast, find_mode("Fast")
"""
        assert observe(self.export(source, [])) == (7, 7, 7)
        self.source.write_text(source.replace("in Modes", "in Hidden"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "Hidden")

    def test_a_tuple_forwards_two_distinct_member_labels(self):
        source = """codes Tag = First=3 i=5 j=6
fragment Use(place dst, syntax a, syntax b)
  dst = word(Tag::{a}) *% 10 +% word(Tag::{b})
fragment Pair(place dst, syntax a, syntax b)
  expand Use(..)
pub fn caller() -> dst:word
  static for (a,b) in [(i,j)]
    expand Pair(..)
"""
        self.assertEqual(observe(self.export(source, []))[0], 56)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_supplied_type_is_independent_of_the_inner_columns(self):
        source = """type First = u32
fragment Read(place dst, place base, syntax target)
  static for (Left,Right) in [(u8,u16)]
    dst = sizeof<Left>() *% 100 +% sizeof<Right>()
    base = sizeof<target>() *% 100 +% sizeof<Right>()
pub fn caller() -> dst base second other:word
  static for target in [First]
    expand Read(..)
    expand Read(second,other,target)
"""
        self.assertEqual(observe(self.export(source, [], outputs=4)), (102, 402, 102, 402))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_relay_preserves_the_selected_nominal_type(self):
        source = """domain Active = 1..=31
domain Saved = 1..=31
type Bid_Now = Active
type Bid_Then = Saved
fragment Read(place dst, syntax kind, item:kind, limit:word=word(kind.max))
  dst = limit +% word(item)
fragment Relay(place dst, place item, syntax label)
  expand Read(dst,Bid_{label},item)
pub fn caller(item:Active) -> dst:word
  static for label in [Now]
    expand Relay(..)
"""
        self.assertEqual(observe(self.export(source, [WORD]), 11)[0], 42)
        self.check_framed("sourceProgram", "sourceEvaluation")
        self.source.write_text(source.replace("caller(item:Active)", "caller(item:Saved)"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "expects Bid_Now")

    def test_a_defaulted_field_uses_its_own_price_and_place(self):
        source = """record Row cost_today:word cost_mid_day:word derive copy forget
codes Bonus = cost_today=11 cost_mid_day=27
fragment Set(place row, syntax cell, price:word=word(Bonus::{cell}))
  row.{cell} = price
fragment Relay(place row, syntax cell)
  expand Set(..)
fragment Make(place row, syntax name=today)
  expand Relay(row,cost_{name})
pub fn caller():word
  row := Row(6,5)
  hold := &row.cost_mid_day
  static for name in [mid_day]
    expand Make(..)
  return word(hold) +% row.cost_today *% 100 +% row.cost_mid_day
"""
        self.assertEqual(observe(self.export(source, []))[0], 1110)
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("&row.cost_mid_day", "&row.cost_today"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_a_literal_prefix_keeps_the_order_of_supplied_labels(self):
        source = """codes Tag = Head_Left=2 Fresh=5
codes Book_Head_Left_Fresh = Price=11
codes Book_Fresh_Head_Left = Price=7
fragment Read(place dst, syntax book, price:word=word(book::Price))
  dst = price
fragment Make(place first, place second, syntax prior, syntax current=Fresh)
  expand Read(first,Book_{prior}_{current})
  first = first *% 100 +% word(Book_{prior}_{current}::Price)
  expand Read(second,Book_{current}_{prior})
  second = second *% 10 +% word(Tag::{current})
pub fn caller() -> a b:word
  static for head side in [Head Left]
    expand Make(a,b,{head}_{side})
"""
        self.assertEqual(observe(self.export(source, [], outputs=2)), (1111, 75))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_whole_selected_layout_keeps_its_width(self):
        fn = self.export("""type First = bytes<u64be>
type First_Tag = bytes<u32be>
type Chosen = bytes<u16le>
fragment Write(place dst, syntax earlier, syntax current=Chosen)
  dst.{earlier}[@4] = 513
  dst.{current}[@0] = 513
fragment Ask(place dst, syntax book)
  expand Write(dst,{book}_Tag)
pub fn caller(edit dst:mutbytes):word
  expand Ask(dst,First)
  return 7
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 8)(*range(8))
        self.assertEqual(observe(fn, data, len(data)), (7,))
        self.assertEqual(list(data), [1, 2, 2, 3, 0, 0, 2, 1])

    def test_nested_static_rows(self):
        fn = self.export("""static codes Level
  static for n in [3]
    static for item in ..n
      Item{item}=item
    Count=n
family Reads score
  static for member in Level
    fn score_{member}():word => score
instantiate Reads 7
pub fn caller() -> item count score:word
  return Level::Item2, Level::Count, score_Count()
""", [])
        assert observe(fn) == (2, 3, 7)

    def test_a_supplied_type_and_nested_columns_remain_distinct(self):
        source = """fragment Widths(place dst, place fixed, syntax T=u32)
  static for Outer in [u8]
    static for Inner in [u16]
      dst = sizeof<Outer>() *% 100 +% sizeof<Inner>()
      fixed = sizeof<T>()
    dst +%= sizeof<Outer>() *% 1000
pub fn caller() -> result first:word
  expand Widths(result,first)
"""
        for argument, width in (("", 4), (",u16", 2)):
            program = source.replace("Widths(result,first)", f"Widths(result,first{argument})")
            self.assertEqual(observe(self.export(program, [], outputs=2)), (1102, width))
            self.check_framed("sourceProgram", "sourceEvaluation")

    def test_nested_argument_selection_shadows_the_outer_column(self):
        source = """fn pair(x y:word):word => x *% 10 +% y
fn next(item:word):word => item +% 1
fragment Read(place dst, place first, place last)
  dst = pair(static for item in [first last] =>
    pair(static for item in [item last] => next(..)))
pub fn caller():word
  `true` := 4
  high := 7
  let dst:word
  expand Read(dst, `true`, high)
  return dst +% next(static for item in [`true`] => next(..))
"""
        self.assertEqual(observe(self.export(source, []))[0], 674)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_inner_static_binders(self):
        fn = self.export("""fn pair(x y:word):word => x *% 10 +% y
pub fn caller(i:word) -> total arguments saved:word
  acc := 0
  static for n in [i]
    static for n in ..2
      acc +%= i +% n
  static prior := 9
  static n := 3
  static for n in ..n
    acc +%= (
  n)
  value := pair(static for n in 1..n =>
    n) +% n
  return acc, value, prior
""", [WORD])
        assert observe(fn, 10) == (24, 15, 9)

    def test_table_cells_in_nested_scopes(self):
        (self.work / "rows.vive").write_text("pub static table Entries\n  First value, Second 4\n")
        source = """import rows (Entries)
codes Key = value=8 Other=1
fn plus(edit dst:word, n:word)
  dst +%= n
fn pass(n:word):word => n
fn pair(x y:word) -> out:word => x *% 10 +% y
pub fn caller(value:word) -> total nested outside:word
  sum := 0
  inner := 0
  static if true
    static value := 3
    static for _ amount in Entries
      static value := 5
      plus(edit sum, amount)
    static for value in [6]
      inner +%= pair(static for _ amount in Entries => pass(static for value in [7] => amount))
    static for label in Key
      sum +%= Key::{label}
  return sum, inner, pair(static for _ amount in Entries => amount)
"""
        assert observe(self.export(source, [WORD]), 9) == (22, 94, 94)
        inline = source.replace("in Entries", "in [First value, Second 4]")
        assert observe(self.export(inline, [WORD]), 9) == (16, 64, 94)

    def test_helper_defaults_keep_their_scope_in_a_callers_loop(self):
        (self.work / "provider.vive").write_text("""pub codes Left = Width=1
type Window = word[Left::Width]
fn pick(slot:word):word => slot
fragment ReadAt(place dst, place items, syntax book, n:u8=book::Width, place slot=items[book::Width])
  dst +%= word(n) +% pick(..)
pub fragment Read(place dst, place items, syntax book)
  expand ReadAt(dst,items,book)
pub fragment Count(place dst, xs:Window)
  dst +%= Left::Width +% xs[0]
pub fragment Head(place dst, syntax book, n:u8=book::Width)
  dst +%= word(n)
pub fragment Plain(place dst, place slot)
  dst +%= pick(..)
""")
        fn = self.export("""import provider (Read, Count, Head, Plain, Left as Issued)
codes Right = Width=2
fragment Select(place dst, place other, place values)
  static for key in [Right]
    expand Read(dst, values, Issued)
    expand Read(other, values, key)
    expand Count(dst, [4])
    expand Head(dst, Issued)
    expand Head(other, key)
  static for key in [values[0]]
    expand Plain(other, key)
  expand Read(dst, values, Issued)
family Worker name
  fn name():word
    xs := [2,5,9]
    acc := 0
    static for Left in [Right]
      expand Read(acc, xs, Issued)
      expand Read(acc, xs, Left)
    return acc
instantiate Worker test
pub fn caller() -> lexical selected worker:word
  values := [3,7,11]
  a := 0
  b := 0
  expand Select(a, b, values)
  static for n in [7]
    a +%= n
  return a, b, test()
""", [])
        self.assertEqual(observe(fn), (29, 18, 17))
        self.check_framed("sourceProgram")

    def test_imported_defaults_do_not_capture_same_named_columns(self):
        (self.work / "provider.vive").write_text("""codes Rates = A_One=13 A_Two=19
fragment Pick(place dst,syntax key,n:word=word(Rates::{key}))
  dst = n
fragment Pair(place dst,syntax x,syntax T=Two)
  expand Pick(dst,{x}_{T})
pub fragment Read(place dst,syntax x)
  expand Pair(dst,x)
pub fragment ReadAs(place dst,syntax x,syntax T)
  expand Pair(dst,x,T)
""")
        source = """import provider (Read, ReadAs)
pub fn caller() -> dst:word
  static for (x,T) in [(A,One)]
    expand Read(..)
"""
        for call, price in (("Read(..)", 19), ("Read(dst,x)", 19), ("ReadAs(dst,x,T)", 13)):
            program = source.replace("Read(..)", call)
            self.assertEqual(observe(self.export(program, [], outputs=1)), (price,))

    def test_forwarded_role_follows_the_lexical_column(self):
        fn = self.export("""fn pass(x0:word):word => x0
pub fn caller() -> plain via quoted:word
  left := 7
  right := 11
  static for x0 in [left]
    plain = pass(x0)
    via = pass(..)
    static for `x0` in [right]
      quoted = pass(..)
  return plain, via, quoted
""", [])
        self.assertEqual(observe(fn), (7, 7, 11))
        self.check_framed("sourceProgram")

    def test_joined_default_contributes_its_suffix_once(self):
        fn = self.export("""codes Price = BookLeftPrice=7 BookLiftPrice=11 BookLeftPftPrice=13
fragment Add(place dst, syntax mid=e, syntax side=L{mid}ft)
  dst +%= Price::Book{side}Price
pub fn caller() -> plain repeated supplied:word
  plain = 0
  repeated = 0
  supplied = 0
  expand Add(plain)
  static for k in 0..2
    expand Add(repeated)
    expand Add(supplied, i)
""", [])
        self.assertEqual(observe(fn), (7, 14, 22))
        self.check_framed("sourceProgram")

    def test_a_type_list_keeps_its_supplier_across_nested_scopes(self):
        source = """type Local = u32
fragment Visit(place dst,syntax rows)
  static for Local in [u64]
    static for ty in rows
      dst = ty.bit_width
fragment Work(place dst,syntax T=Local,syntax rows=[T])
  expand Visit(..)
pub fn caller() -> a b c d literal selected:word
  expand Work(a)
  static for Local in [u8]
    expand Work(b,Local)
    expand Work(d,Local,[Local])
  expand Work(c,Local,[Local])
  static for Pick in [u8]
    expand Work(literal,Local)
    expand Work(selected,Pick)
"""
        for args in ("dst,rows", ".."):
            with self.subTest(args=args):
                fn = self.export(source.replace("Visit(..)", f"Visit({args})"), [], outputs=6)
                self.assertEqual(observe(fn), (32, 8, 32, 8, 32, 8))
                self.check_framed("sourceProgram")

    def test_a_forwarded_list_keeps_the_supplied_suffix(self):
        source = """record Row A_left_end:word[2] A_right_end:word[2] derive copy forget
fragment Relay(place row, syntax keys)
  static for side in [right]
    static for pick in keys
      row.{pick}[0] = 7
fragment Give(place row, syntax stem=A, syntax side=left, syntax keys=[{stem}_{side}_end])
  expand Relay(..)
pub fn caller():word
  row := Row([1,3],[2,4])
  held := row.A_right_end[..]
  expand Give(row)
  return row.A_left_end[0] *% 10 +% held[0]
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (72,))
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("held := row.A_right_end", "held := row.A_left_end"))
        self.assert_rejected([VIVE, "check", self.source], "live read")

    def test_a_relay_keeps_priced_operands_and_list_defaults(self):
        fn = self.export("""codes Fees = left=41 right=42 Xleft=11 Xright=13
fragment Add(place dst,price:word)
  dst = dst +% price
fragment Write(place dst,syntax side,price:word,y:word,syntax rows=[y],extra:word=Fees::X{side})
  static for value in rows
    dst = price +% value
    expand Add(..)
    expand Add(dst,extra)
fragment Wrap(place dst,syntax path)
  expand Write(dst,path,Fees::{path},9)
pub fn caller() -> dst:word
  expand Wrap(dst,right)
""", [], outputs=1)
        self.assertEqual(observe(fn), (106,))
        self.check_framed("sourceProgram")

    def test_a_selected_label_keeps_its_byte_layout_and_width(self):
        source = """codes Width = Small=2 Medium=4 Wide=8
type Cell_Small = bytes<u16le>
type Cell_Medium = bytes<u32be>
type Cell_Wide = bytes<u64be>
fragment Store(place data,place dst,syntax key)
  data.Cell_{key}[0] = 513
  dst = word(Width::{key})
pub fn caller(edit data:mutbytes) -> dst:word
  static for key in [SIZE]
    expand Store(..)
"""
        for size, written in (("Small", [1, 2]), ("Medium", [0, 0, 2, 1]), ("Wide", [0] * 6 + [2, 1])):
            fn = self.export(source.replace("SIZE", size), [BYTE, c.c_size_t], outputs=1)
            data = (c.c_uint8 * 8)(*range(8))
            self.assertEqual(observe(fn, data, len(data)), (len(written),))
            self.assertEqual(list(data), written + list(range(len(written), 8)))

    def test_a_literal_and_a_forwarded_layout_keep_distinct_offsets(self):
        fn = self.export("""type Cell = bytes<u32be>
type Narrow = bytes<u16le>
type Other = bytes<u32le>
fragment Write(place data,syntax layout,i:word)
  static for Cell in [Other]
    data.{layout}[@i] = 513
fragment Choose(place data,syntax selected)
  expand Write(data,Cell,0)
  expand Write(data,selected,4)
pub fn caller(edit src:mutbytes):word
  expand Choose(src,Narrow)
  return 7
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 8)(*range(8))
        self.assertEqual(observe(fn, data, len(data)), (7,))
        self.assertEqual(list(data), [0, 0, 2, 1, 1, 2, 6, 7])

    def test_direct_and_relayed_bytefields_keep_their_offsets(self):
        source = """bytefields Left 3 tag:u8@0
bytefields Middle 3 tag:u8@1
bytefields Right 3 tag:u8@2
fragment Write(place data,syntax layout)
  static for column in [Middle]
    bytes.write data layout.tag 77 ?
    bytes.write data column.tag 33 ?
fragment Relay(place data,syntax layout)
  expand Write(..)
pub fn caller(edit src:mutbytes):word
  static for column in [Right]
    expand CALL(src,column)
  return 7
"""
        for call in ("Write", "Relay"):
            fn = self.export(source.replace("CALL", call), [BYTE, c.c_size_t], outputs=1)
            data = (c.c_uint8 * 3)(5, 11, 17)
            self.assertEqual(observe(fn, data, len(data)), (7,))
            self.assertEqual(list(data), [5, 33, 77])
            self.check_framed("sourceProgram")

    def test_forwarding_a_byte_view_keeps_the_supplied_layout(self):
        fn = self.export("""type Short_BE = bytes<u16be>
type Wide_BE = bytes<u24be>
type Short_LE = bytes<u16le>
type Wide_LE = bytes<u24le>
fragment Set(place dst,place saved)
  static for Order in [BE]
    saved[@0] = 42
    dst = saved.stride
fragment Relay(place dst,place saved)
  static for Width in [Wide]
    expand Set(..)
pub fn caller(edit src:mutbytes) -> out:word
  static for Width Order in [Short LE]
    expand Relay(out,src.{Width}_{Order})
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 3)(1, 2, 3)
        self.assertEqual(observe(fn, data, len(data)), (2,))
        self.assertEqual(list(data), [42, 0, 3])
        self.check_framed("sourceProgram")

    def test_refusing_a_second_view_preserves_the_first_edit(self):
        fn = self.export("""type Small = bytes<u16le>
type Wide = bytes<u24be>
fragment Set(place first,place next,place dst)
  first[@0] = 42
  next[@2] = 43
  dst = next.stride
fragment Relay(place data,syntax first,place dst,syntax next=Wide)
  expand Set(data.{first},data.{next},dst)
pub fn caller(edit src:mutbytes) -> out:word
  static for layout in [Small]
    expand Relay(src,layout,out)
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
        self.assertFalse(fn(data, 4, c.byref(WORD())))
        self.assertEqual(list(data), [42, 0, 3, 4, 5])
        self.assertEqual(observe(fn, data, 5), (3,))
        self.assertEqual(list(data), [42, 0, 0, 0, 43])
        self.check_framed("sourceProgram")

    def test_a_default_list_cannot_change_the_declared_lender(self):
        self.source.write_text("""signature Pair first:&owner second:&owner
fragment Borrow(syntax F=first,syntax rows=[F])
  static for source in rows
    readOne := fn(..g:Pair):&owner@g.second
      return &g.{source}
pub fn caller():word
  expand Borrow()
  return 0
""")
        self.assert_rejected([VIVE, "check", self.source], "must derive")

    def test_nested_catalog_defaults_change_only_with_explicit_arguments(self):
        source = """codes First = Fee=3
codes Second = Fee=7
codes Third = Fee=11
fragment Read(place dst,syntax book,n:word=book::Fee)
  dst = n
fragment Select(place a,place b,place c,syntax left=First,syntax right=First)
  expand Read(a,left)
  expand Read(b,right)
  expand Read(c,Third)
  c +%= First::Fee
pub fn caller() -> a b c:word
  static for left in [Second]
    static for right in [Third]
      expand Select(..)
"""
        for args, expected in (("..", (3, 3, 14)), ("..,left,right", (7, 11, 14))):
            program = source.replace("Select(..)", f"Select({args})")
            self.assertEqual(observe(self.export(program, [])), expected)
            self.check_framed("sourceProgram")

    def test_qualified_members_keep_their_row_through_calls(self):
        fn = self.export("""codes K = x=3 y=7 z=11
fragment Read(place dst,n:word)
  dst = n
fragment Add(place dst,syntax key,n:word=K::{key})
  dst +%= n
fragment Choose(place dst,syntax key=z)
  expand Read(dst,K::{key})
family Make name key=y
  fn name():word
    dst := 0
    expand Read(dst,K::{key})
    expand Add(..)
    return dst
instantiate Make chosen
static table Names
  selected y
static for name key in Names
  fn name():word
    dst := 0
    expand Read(dst,K::{key})
    return dst
pub fn caller() -> fromWorker fromFragment fromTable:word
  fromWorker = chosen()
  expand Choose(fromFragment)
  fromTable = selected()
""", [])
        self.assertEqual(observe(fn), (14, 11, 7))
        self.check_framed("sourceProgram")

    def test_a_forwarded_index_keeps_the_selected_place(self):
        fn = self.export("""fn fetch(src:word):word => src
fragment Read(place dst, place src)
  dst +%= fetch(..)
fragment Select(place a, place b, place c, place one, place two, place data)
  static for low in [one]
    static for high in [two]
      a = low
      expand Read(b,high)
      expand Read(c,data[high])
    expand Read(b,low)
pub fn caller() -> first second picked:word
  values:word[3] := [3 7 11]
  low := 1
  high := 2
  x := 0
  y := 0
  z := 0
  expand Select(x,y,z,low,high,values)
  return x,y,z
""", [])
        self.assertEqual(observe(fn), (1, 3, 11))
        self.check_framed("sourceProgram")

    def test_nested_copies_keep_local_names_and_generated_calls(self):
        fn = self.export("""fn f_3_7_5():word => 375
fragment Store(place dst, n:word)
  dst +%= n
fragment Pass(place dst, static chosen, static outer)
  saved := 4
  static n := 5
  expand Store(dst, f_{outer}_{chosen}_{n}())
  dst +%= saved
fragment Pick(place dst, static outer)
  static expand n in [7]
    static for m in [2]
      expand Pass(dst,n,outer)
      dst +%= n +% m
pub fn caller():word
  x := 0
  saved := 2
  static for n in [3]
    static expand copy in ..2
      expand Pick(x,n)
  return x *% 10 +% saved
""", [])
        self.assertEqual(observe(fn)[0], 7762)
        self.check_framed("sourceProgram")

    def test_a_private_constant_can_initialize_a_shared_place(self):
        fn = self.export("""fragment Set(place dst)
  static n := 7
  static m := n+1
  dst = m
fragment Wrap(place dst)
  let copy:word
  expand Set(copy)
  dst = copy
pub fn caller() -> shared nested:word
  static n := 2
  let result:word
  expand Set(result)
  shared = result +% n
  expand Wrap(nested)
""", [])
        self.assertEqual(observe(fn)[:2], (10, 8))
        self.check_framed("sourceProgram")

    def test_private_constant_keeps_a_callers_static_else(self):
        fn = self.export("""fragment Add(place dst, syntax value)
  dst +%= value
fragment Choose(place dst, syntax value)
  static item := value
  static if item == 7
    expand Add(dst,item)
pub fn caller():word
  static item := 3
  x := 0
  expand Choose(x,7)
  static else
    x +%= item
  expand Choose(x,1)
  static else
    x +%= item
  return x
""", [])
        self.assertEqual(observe(fn)[0], 10)
        self.check_framed("sourceProgram")

    def test_runtime_loop_places_stay_private_in_a_relay(self):
        fn = self.export("""fragment Add(place dst, outer:word, inner:word)
  dst +%= outer *% 10 +% inner
fragment Pick(place dst)
  for outer in 3..5
    for inner in 1..3
      expand Add(..)
  outer := 4
  inner := 6
  dst = dst *% 100 +% outer *% 10 +% inner
pub fn caller():word
  x := 0
  expand Pick(x)
  return x
""", [])
        self.assertEqual(observe(fn)[0], 14646)
        self.check_framed("sourceProgram")

    def test_numbered_tuple_rows_keep_private_columns(self):
        fn = self.export("""fragment Pick(place dst)
  bias := 3
  static for index, first i in [4 6, 7 8]
    dst +%= index +% first *% 10 +% i
  dst +%= bias
pub fn caller():word
  i := 9
  x := 0
  expand Pick(x)
  return x *% 10 +% i
""", [])
        self.assertEqual(observe(fn)[0], 1289)
        self.check_framed("sourceProgram")

    def test_a_private_loop_column_does_not_capture_a_value_input(self):
        fn = self.export("""fragment Sum(place dst, operand:word)
  static for k in [7]
    dst +%= k +% operand
pub fn caller():word
  k := 9
  x := 0
  expand Sum(x,k)
  return x *% 10 +% k
""", [])
        self.assertEqual(observe(fn)[0], 169)
        self.check_framed("sourceProgram")

    def test_filtered_ranges_keep_lexical_locals_in_each_copy(self):
        fn = self.export("""fn f_5_1():word => 1
fn f_5_2():word => 2
fragment Add(place dst, value:word, index:word)
  dst +%= value +% index
fragment Walk(place dst, static group)
  static for i in 1..3
    saved := f_{group}_{i}()
    for j in ..4 where j > 1
      expand Add(dst,saved,j)
pub fn caller():word
  saved := 8
  j := 3
  x := 0
  static expand round in ..2
    expand Walk(x,5)
  return x *% 100 +% saved *% 10 +% j
""", [])
        self.assertEqual(observe(fn)[0], 3283)
        self.check_framed("sourceProgram")

    def test_a_private_catalog_default_survives_a_same_named_column(self):
        fn = self.export("""codes Left = Width=1
codes Base = Width=45
fragment Read(place dst, syntax book=Base)
  dst = book::Width
pub fn caller() -> direct unrelated selected:word
  expand Read(direct)
  static for Base in [Left]
    expand Read(unrelated)
    expand Read(selected,Base)
""", [])
        self.assertEqual(observe(fn), (45, 45, 1))
        self.check_framed("sourceProgram")

    def test_imported_type_defaults_and_composed_names_keep_their_suppliers(self):
        (self.work / "provider.vive").write_text("""type T = u32
type Wide = u16
type Other_Other = u8
fragment Assign(place out,syntax key,value:word=word(key.max))
  out = value
pub fragment Outer(place dst)
  expand Assign(dst,Wide)
pub fragment Inner(place dst)
  expand Assign(dst,T)
pub fragment Pick(place dst,static value=5)
  dst +%= value
pub fragment Suffix(place dst,syntax S)
  expand Assign(dst,{S}_{S})
""")
        fn = self.export("""import provider (Outer, Inner, Pick, Suffix)
type T = u8
type Wide = u8
type Other_Other = u32
pub fn caller() -> outer inner picked:word
  expand Outer(outer)
  expand Inner(inner)
  picked = 0
  static for value in [7]
    expand Pick(picked)
    expand Pick(picked,5)
  extra := 0
  static for label in [Other]
    expand Suffix(extra,label)
  picked +%= outer +% extra
""", [])
        self.assertEqual(observe(fn), (65535, 4294967295, 10 + 65535 + 4294967295))
        self.check_framed("sourceProgram")

    def test_relays_keep_given_defaulted_and_private_types_distinct(self):
        fn = self.export("""type Key = u32
fragment Give(place dst, syntax item, x:word=word(item.max))
  dst = x
fragment Read(place given,place inner,syntax supplied)
  static for selected in [u8]
    expand Give(given,supplied)
    expand Give(inner,selected)
fragment Narrow(place dst,place literal,syntax item=u8)
  literal = word(Key.max)
  expand Give(..)
pub fn caller() -> given inner narrow literal near:word
  static for item in [u16]
    expand Read(given,inner,item)
    expand Narrow(narrow,literal)
    static for item in [u8]
      expand Give(near,item)
""", [], outputs=5)
        self.assertEqual(observe(fn), (65535, 255, 255, 4294967295, 255))
        self.check_framed("sourceProgram")

    def test_selected_names_keep_literal_members_and_suffixes(self):
        fn = self.export("""codes Rates = kX=13 XX=29
fn f_X():word => 2
fn f_Xk():word => 5
fn f_XX():word => 3
fragment Pick(place code,place call)
  static for k in [X]
    code = word(Rates::k{k})
    call = f_{k}k() +% f_{k}()
pub fn caller() -> a b:word
  expand Pick(a,b)
""", [], outputs=2)
        self.assertEqual(observe(fn), (13, 7))
        self.check_framed("sourceProgram")

    def test_table_cells_in_templates(self):
        fn = self.export("""fn pair(x y:word) -> out:word => x *% 10 +% y
family Maker item
  fn generated() -> out:word => pair(static for amount in [item, 4] => amount)
instantiate Maker 5
fragment Visit syntax item syntax total
  static for amount in [item, 4]
    total +%= amount
fragment Outer(index:word, syntax dest)
  items:word[2] := [7 9]
  expand Visit(items[index], dest)
pub fn caller(i:word) -> first second third:word
  sum := 0
  expand Outer(i, sum)
  prior := sum
  static n := 3
  expand Visit(n, sum)
  return prior, sum, generated()
""", [WORD])
        assert observe(fn, 0) == (11, 18, 54)
        assert observe(fn, 1) == (13, 20, 54)

    def test_a_generated_signature_and_supplied_worker(self):
        (self.work / "family.vive").write_text("""pub family Named name fields
  arithmetic wrapping
  signature {name}Inputs(..fields)
  fn name(..{name}Inputs):word

pub fragment Apply(syntax worker, base:word, delta:u8)
  return worker(base,delta)
""")
        source = """import family (Named, Apply)
places: word

signature Pair(base:word, delta:u8)
instantiate Named(offset,Pair)
  return base + word(delta)

fn shifted(base):word
  expand Apply(offset,base,u8(7))

pub fn caller x -> low high original
  first := shifted(x)
  next := offset(first, u8(1))
  return first next x
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 12) == (19, 20, 12)
        last = 2**64 - 1
        assert observe(fn, last) == (6, 7, last)
        self.check_framed("sourceProgram")
        site = self.work / "invalid.vive"
        for original, broken, location in [
            ("(base:word, delta:u8)", "(base:word,, delta:u8)", "4:26"),
            ("Named(offset,Pair)", "Named(offset,Pair,)", "5:30"),
            ("base,u8(7))", "base,u8(7])", "9:28"),
        ]:
            site.write_text(source.replace(original, broken))
            self.assert_rejected([NATIVE, "export", site, "caller", "vive_caller"], f"{site}:{location}:")

    def test_family_with_supplied_core_body(self):
        fn = self.export("""family Steps name
  places: word
  pub fn name x -> a b c = core
instantiate Steps caller
  add a x 1
  add b x 2
  add c x 3
  return ok
end
""", [WORD])
        assert observe(fn, 13) == (14, 15, 16)

    def test_template_forwarding(self):
        source = """places: word
fragment Combine(place score, scale, saved, left, right)
  ..body
  score = saved * scale + left * 10 + right + left
fragment Apply(syntax worker, place score, scale, saved, left, place n)
  expand worker(score, .., step(..))
    ..body
fn step(edit n:word) -> value:word
  n += 1
  guard n != 3
  return n

family Invoker(name, scale, worker)
  pub fn name(val n:word) -> state result good:word
    let sum:word
    on fail goto failed
    expand Apply(worker, sum, .., n, step(edit n), n)
      n += 1
    return n, sum, 1
    failed:
    return n, 0, 0

static for name scale in [(caller,100)]
  instantiate Invoker .. Combine
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (6, 349, 1)
        assert observe(fn, 1) == (3, 0, 0)
        assert observe(fn, 2) == (3, 0, 0)

        site = self.work / "broken.vive"
        site.write_text(source.replace("score, .., step", "score, .., .., step"))
        self.assert_rejected([NATIVE, "export", site, "caller", "vive_caller"], f"{site}:6:")

    def test_explicit_fragment(self):
        (self.work / "rules.vive").write_text("""fragment bump place dst
  dst +%= 7
pub fragment twice place dst
  expand bump dst
  expand bump dst
""")
        source = """import rules (twice)
fn bump(edit dst:word)
  dst +%= 1
pub fn caller(n:word) -> before after last:word
  out := n
  bump(edit out)
  first := out
  expand twice out
  return n, first, out
"""
        assert observe(self.export(source, [WORD]), 2) == (2, 3, 17)
        self.source.write_text(source.replace("expand twice out", "twice(out)"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "twice")

    def test_static_masks(self):
        (self.work / "flags.vive").write_text("pub codes Role = Busy=3 Ready=9 Last=63\n")
        fn = self.export("""import flags (Role)
static codes Summary
  static Busy := true
  static bits := maskof(Role)
  static low := maskof(Role, Busy: Busy)
  All=bits
  Low=low
pub fn caller() -> whole selected total:word
  static Ready := false
  static bits := maskof(Role Busy Ready: Ready, Busy: maskof(Role Last) != 0, Last: false && maskof(Missing) != 0)
  sum := 0
  static for i in ..(maskof(Role Busy))
    sum +%= i
  return Summary::All, bits, sum + Summary::Low
""", [])
        assert observe(fn) == (2**63 + 520, 8, 36)
        self.source.write_text("""codes Role = Wide=64
pub fn caller():word
  static bits := maskof(Role, Wide: false)
  return bits
""")
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "Role::Wide")

    def test_conditional_masks(self):
        source = """codes Signal = Read=2 Write=8 Last=63
fn exchange(edit data:mutbytes, x:word):word
  before := data[0]
  data[0] = x
  return before
fragment Latch(place dst, input, place data) local Last
  Last:word := input
  dst = maskof(Signal, Read, Last: Last != 0, # )
    Read: exchange(edit data, input +% 1) != 0)
pub fn caller(edit data:mutbytes, Read:word) -> selected latched seen:word
  mask := maskof(Signal, Read: exchange(edit data, Read) != 0, /* ( */
    Write: data[0] != 0, Last: data[1] != 0)
  again := 0
  expand Latch(again, Read, data)
  return mask, again, data[0]
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 2)(0, 0)
        assert observe(fn, data, len(data), 7) == (256, 2**63 + 4, 8)
        data[1] = 2
        assert observe(fn, data, len(data), 0) == (2**63 + 4, 4, 1)
        # The first condition mutates data before the third refuses.
        result = [WORD(77), WORD(88), WORD(99)]
        assert not fn(data, 1, 9, *(c.byref(x) for x in result))
        assert [x.value for x in result] == [77, 88, 99]
        assert data[0] == 9
        file = self.source
        for text, reason in [
            (source.replace("Last=63", "Last=64").replace("Last: data[1] != 0", "Last: false"), "Signal::Last"),
            (source.replace("Write: data[0]", "Missing: data[0]"), "caller.vive:12:5:"),
        ]:
            file.write_text(text)
            self.assert_rejected([NATIVE, "export", file, "caller", "vive_caller"], reason)

    def test_static_offsets(self):
        fn = self.export("""static for i, name in [start, end]
  fn offset_{name}(x:word):word => x +% i
pub fn caller(x:word) -> lo hi sum:word
  lo = offset_start(x)
  hi = offset_end(x)
  total := 0
  static expand i, field factor in [hi 2, lo 4]
    total +%= field *% (factor +% i)
  return lo, hi, total
""", [WORD])
        assert observe(fn, 7) == (7, 8, 51)

    def test_static_rows(self):
        fn = self.export("""pub fn caller(x:word) -> first second total:word
  static expand dst cell bias in [
    a x 1,
    b a 2,
  ]
    dst := cell +% bias
  return a, b, a +% b
""", [WORD])
        for x in (0, 5, 2**64-1):
            assert observe(fn, x) == tuple(n % 2**64 for n in (x+1, x+3, 2*x+4))

    def test_instruction_names(self):
        fn = self.export("""places: word
signature update edit acc, x
fn fold: update
  acc +%= x
fn touch(x:word) -> y ! y
  y = 19
  guard x != 0
  y = x
fn select(x):word => x != 0
pub fn caller(x) -> packed acc accepted
  select := select(x)
  lo high:word := 0
  acc = 1
  static for (dst, factor) in [(lo, 2), (high, 3)]
    select.nz dst select factor 1
  pack:
  packed = lo *% 10 +% high
  invoke fold(edit acc, packed) ?
  invoke touch x y else refusal
  accepted = y
  return
  refusal:
  accepted = y
""", [WORD])
        assert observe(fn, 0) == (11, 12, 19)
        assert observe(fn, 5) == (23, 24, 5)

    def test_imported_family(self):
        (self.work / "family.vive").write_text("""pub family Offset(name, delta, enabled)
  static if delta > 0
    places: word
    pub fn {name}_offset(val x) -> value
      value = x
      static for active target step in [true absent 0, enabled value delta]
        static if step > 0
          static if active
            target +%= step
          static else
            target -%= step
""")
        (self.work / "offsets.vive").write_text("""import "family.vive" (Offset)
instantiate Offset(first, 2, false)
instantiate Offset(second, 5, true)
""")
        fn = self.export("""import "offsets.vive" (first_offset, second_offset)
places: word
pub fn caller(x) -> low high original
  low = first_offset(x)
  high = second_offset(x)
  original = x
""", [WORD])
        assert observe(fn, 7) == (5, 12, 7)

    def test_static_relations(self):
        fn = self.export("""codes Op = compare_lt compare_le
codes Relation = LessEqual Less
fn relation_lt():word => Relation::Less
fn relation_le():word => Relation::LessEqual
fragment Match(tag, code, syntax fetch, expected, check) local value
  if tag == code
    value := fetch()
    guard value == expected
    return tag, value, tag == check
pub fn caller(tag:word) -> op relation strict:word
  static for (suffix, kind, first) in [(lt, Less, Op::compare_lt), (le, LessEqual, Op::compare_lt)]
    static for (check, group) in [(first, Relation)]
      expand Match(tag, Op::compare_{suffix}, relation_{suffix}, {group}::{kind}, check)
  fail
""", [WORD])
        assert observe(fn, 0) == (0, 1, 1)
        assert observe(fn, 1) == (1, 0, 0)

    def test_static_match_calls(self):
        fn = self.export("""codes Op = cheap costly
static for name in [cheap, costly]
  fn score_{name}(x:word):word => x + Op::{name}
pub fn caller(code:word) -> tag value okbit:word
  static for name in [
    cheap, costly
  ]
    if Op::{name} == code
      v := score_{name}(42)
      return code, v, 1
  fail
""", [WORD])
        assert observe(fn, 0) == (0, 42, 1)
        assert observe(fn, 1) == (1, 43, 1)

    def test_family_role_defaults(self):
        firm = self.work / "firm.vive"
        firm.write_text("""codes Lane = A B C
places data:u8[Lane::*.len]
pub record Box item:u8
signature: y:Box
places: u8
signature edit: x:u8
pub family Make name
  pub signature Edit x
  pub fn name y => y.item
  pub fn bump(..Edit)
    let data
    data = ..0
    x +%= u8(data.len)
""")
        fn = self.export("""import firm (Make, Box as Cell)
codes Lane = A
type Local = u8[Lane::*.len]
record Box item:word
places: word
instantiate Make narrow
pub fn caller(seed) -> small edited wide
  x := u8(seed)
  cell := Cell(x)
  n := narrow(cell)
  drop cell
  bump(edit x)
  return word(n), word(x), seed +% 256
""", [WORD])
        self.assertEqual(observe(fn, 255), (255, 2, 511))
        self.check_framed("sourceProgram")
        firm.write_text(firm.read_text().removeprefix("codes Lane = A B C\n"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "firm.vive:1:16: S_SYNTAX: unknown code family 'Lane'")

    def test_shared_type_parameter(self):
        (self.work / "firm.vive").write_text("""fn initial<X:integer>():X => 7
places<T> temp extra:T
pub signature Args<T>(value:T)
pub signature Echo<T:integer>(value:T):T
pub family Pick
  pub fn pick<T:integer>(..Args):T
    let temp
    temp = value
    extra := initial()
    return temp +% extra
  pub fn offset():word => 9
""")
        fn = self.export("""import firm (Echo, Pick)
type T = u16
instantiate Pick
pub fn own:Echo => value
pub fn caller(x:word) -> copied direct offset:word
  return pick<word>(x), own<word>(x +% 1), offset()
""", [WORD])
        self.assertEqual(observe(fn, 70000), (70007, 70001, 9))
        self.check_framed("sourceProgram")
        for decl in ("caller(..Args):word => word(value)", "caller(..item:Args):word => word(item.value)"):
            self.source.write_text(f"import firm (Args)\ntype T = u16\npub fn {decl}\n")
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                                 "Declare 'T' as a type parameter")

    def test_template_signature_names(self):
        (self.work / "items.vive").write_text("""pub signature Item(n:word=3)
pub fragment Probe(place dst, syntax a, syntax b)
  pick := fn(..left:a, ..right:b):word => left.n *% 10 +% right.n
  dst = pick()
""")
        (self.work / "firm.vive").write_text("""import items (Item as Base, Probe)
namespace
  signature Args ..Base
  signature Whole(n:word=4) -> result:word
signature Inside(n:word=1)
pub family Build supplied
  pub signature Pair(..left:Args, ..right:supplied)
  pub fn both(..Pair):word => left.n *% 10 +% right.n
  pub fn picked:Whole => n
  signature Inside(n:word=5)
  pub fn inner(..Inside):word => n
pub fragment Verify(place dst, syntax name)
  expand Probe(dst, Args, name)
""")
        fn = self.export("""import firm (Build, Verify)
signature Args(n:word=7)
signature Whole(n:word=9) -> result:word
instantiate Build Args
pub fn caller() -> pair chosen sibling:word
  let nested:word
  expand Verify(nested, Args)
  return both() *% 100 +% nested, picked(), inner()
""", [])
        self.assertEqual(observe(fn), (3737, 4, 5))
        self.check_framed("sourceProgram")

    def test_lexical_arithmetic(self):
        (self.work / "family.vive").write_text("""static for tag in [wrapping]
  arithmetic wrapping
  pub fn dec_{tag}(x:word):word => x - 1
pub fn dec_checked(x:word):word => x - 1
pub family Check(name)
  fn name(x:word) -> y:word
    expand Dec(y, x)
arithmetic wrapping
fragment Dec(place dst, input)
  dst = input - 1
pub family Wrap(name)
  static if true
    arithmetic checked
    fn selected(x:word):word => x - 1
  fn name(x:word) -> y:word
    expand Dec(y, x)
pub family Switch(name)
  arithmetic checked
  fn name(x:word) -> y:word
    expand Dec(y, x)
""")
        fn = self.export("""import "family.vive" (Check, Wrap, Switch, dec_wrapping, dec_checked)
instantiate Wrap(wrap_dec)
arithmetic wrapping
instantiate Check(check_dec)
instantiate Switch(switched)
places: word
pub fn caller(x select_check) -> low high rest
  a := wrap_dec(x)
  guard dec_wrapping(x) == a
  b := 42
  if select_check == 1
    b = check_dec(x)
  if select_check == 2
    b = switched(x)
  if select_check == 3
    b = dec_checked(x)
  if select_check == 4
    b = selected(x)
  return a, b, x - 1
""", [WORD, WORD])
        assert observe(fn, 0, 0) == (2**64 - 1, 42, 2**64 - 1)
        assert observe(fn, 1, 1) == (0, 0, 0)
        for checked in (1, 2, 3, 4):
            assert not fn(0, checked, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed("sourceProgram")

    def test_column_tables(self):
        fn = self.export("""places: word
table wrapped u64
  18446744073709551612 18446744073709551615 2 5 8 11 14 17
table varying u8
  3 5 7 9 11 14 15 17
fn reverse(i:word): word
  if i == 0 return 8
  if i == 1 return 7
  if i == 2 return 6
  if i == 3 return 5
  if i == 4 return 4
  if i == 5 return 3
  if i == 6 return 2
  fail
pub fn caller(i:word) -> first second third:word
  x := wrapped[i]
  y := varying[i]
  z := reverse(i)
  return x y z
""", [WORD])
        for i, value in enumerate((3, 5, 7, 9, 11, 14, 15)):
            assert observe(fn, i) == ((3 * i - 4) % 2**64, value, 8 - i)
        for i in (7, 8, 2**64 - 1):
            assert not fn(i, *(c.byref(WORD()) for _ in range(3)))

    def test_a_layout_default_ignores_an_unrelated_quoted_column(self):
        fn = self.export("""codes Fee = tag=8 first=16 left=32
type Lane_tag = bytes<u32le>
type Lane_first = bytes<u16be>
type Lane_left = bytes<u8>
fragment Store(place data,syntax peer=tag,v:word=word(Fee::{peer}))
  static for `tag` in [left]
    data.Lane_{peer}[0] = word(Fee::{peer}) +% v
pub fn caller(edit src:mutbytes):word
  static for peer in [first]
    expand Store(src)
  return word(src[0])
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 4)(17, 18, 19, 20)
        self.assertFalse(fn(data, 2, c.byref(WORD())))
        self.assertEqual(list(data), [17, 18, 19, 20])
        self.assertEqual(observe(fn, data, len(data)), (16,))
        self.assertEqual(list(data), [16, 0, 0, 0])

    def test_a_layout_name_can_join_both_supplied_columns(self):
        fn = self.export("""codes Fee = First=64 Left=8
type Lane_Top_First = bytes<u16be>
type Lane_Top_Left = bytes<u32le>
type Left = bytes<u32be>
type Left_Tail = bytes<u16be>
type Left_Top = bytes<u8>
type LeftTop = bytes<u8>
fragment Store(place data,syntax pick,syntax tag,v:word=word(Fee::{pick}))
  data.Lane_{tag}_{pick}[0] = v
  data.{pick}_Tail[@4] = v
  data.{pick}_{tag}[@6] = v
  data.{pick}{tag}[@7] = v +% 1
fragment Choose(place data,syntax pick,syntax tag=Top)
  expand Store(..)
pub fn caller(edit src:mutbytes):word
  static for label in [Left]
    expand Choose(src,label)
  return word(src[0])
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 9)(*range(11, 20))
        self.assertFalse(fn(data, 2, c.byref(WORD())))
        self.assertEqual(observe(fn, data, len(data)), (8,))
        self.assertEqual(bytes(data), b"\x08\0\0\0\0\x08\x08\x09\x13")

    def test_a_narrow_edit_keeps_the_supplied_wide_layout(self):
        fn = self.export("""type Lane_Left = bytes<u16le>
type Lane_Spare = bytes<u64be>
fragment Write(place buf, syntax key)
  buf.Lane_{key}[0] = 513
fragment Read(place buf, place dst, syntax old)
  static for key in [Left]
    expand Write(..)
    dst = buf.Lane_{old}[0]
pub fn caller(edit src:mutbytes) -> out:word
  static for key in [Spare]
    expand Read(src,out,key)
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 8)(*b"abcdefgh")
        expected = b"\x01\x02cdefgh"
        self.assertEqual(observe(fn, data, len(data)), (int.from_bytes(expected, "big"),))
        self.assertEqual(bytes(data), expected)


if __name__ == "__main__":
    unittest.main()
