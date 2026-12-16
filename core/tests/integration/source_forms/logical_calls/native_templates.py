"""Native template substitution and table lookup."""
import ctypes as c
from itertools import product
from textwrap import indent
import subprocess
import unittest

from caller import BYTE, Caller, NATIVE, VIVE, WORD, observe


class NativeTemplates(Caller):
    def test_static_integer_in_bare_operands(self):
        fn = self.export("""fn next(width:word):word => width +% 1
static for label T in [byte u8, half u16]
  static bits := T.bit_width
  static for cell in [bits]
    fn {label}_width(n:word) -> answer:word
      let raised:word
      invoke next cell raised ?
      select.eq answer n bits raised bits
pub fn caller(n:word) -> first second high:word
  first = byte_width(n)?
  second = half_width(n)?
  static piece := i8.min.bits[4,4]
  static for item in [piece]
    high = item
""", [WORD])
        self.assertEqual(observe(fn, 8), (9, 16, 8))
        self.assertEqual(observe(fn, 16), (8, 17, 8))
        self.check_framed("sourceProgram")

    def test_selected_worker_keyword_preserves_both_fragment_scopes(self):
        (self.work / "provider.vive").write_text("""type T = u8
record Info repr C bit_width:word derive copy forget
fragment Width(place dst)
  dst = T.bit_width
pub fragment Make(place dst, syntax keyword, syntax operand)
  f := keyword(T:Info):word => T.bit_width +% operand
  g := keyword(T:Info) -> n:word
    expand Width(n)
  dst = f(Info(23))? +% g(Info(99))?
""")
        fn = self.export("""import provider (Make)
type T = u16
fragment Supply(place dst)
  static for wordKey in [fn]
    expand Make(dst,wordKey,T.bit_width)
pub fn caller() -> out:word
  expand Supply(out)
""", [])
        self.assertEqual(observe(fn)[0], 54)
        self.check_framed("sourceProgram")

    def test_selected_keyword_inherits_the_stored_workers_lender(self):
        source = """interface Read
  fn get(self:&Self, item other:&owner):&owner@other
fragment Compute(place dst, syntax item)
  static for item in [other]
    static for head in [fn]
      using f:Read := head
        return &{item}
      using a := owner.from(11)?
      using b := owner.from(19)?
      using loan := f.get(&a,&b)?
      dst = loan[0]?
pub fn caller() -> dst:word
  expand Compute(dst,`n`)
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (19,))
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("return &{item}", "return &item"))
        self.assert_rejected([VIVE, "check", self.source], "must derive")

    def test_adjacent_worker_groups_keep_type_inputs_and_bind_roles(self):
        fn = self.export("""fragment Compute(place dst, syntax Ty, syntax y)
  f := fn(x:{Ty} y:{Ty}) -> a:Ty b:Ty
    a = x +% y
    b = 7
  first second := f(4,9)?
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
  read := fn():word => add(n[Slot::Pick])?
  return read()?, n[0], n[1]
""", [])
        self.assertEqual(observe(fn), (27, 3, 17))
        self.check_framed("sourceProgram")

    def test_protected_sender_supplies_the_inner_result_lender(self):
        source = """record Job value:word derive copy forget
fragment Select(place dst,syntax `col`,place a,place b)
  static for {col} in [a]
    static for `col` in [a]
      static for {`col`} in [b]
        f := fn(x:word) -> r:&word@{b}
          return &{peer}.value
        q := f(0)?
        ref.word(dst,q)
        drop(q)
pub fn caller() -> answer:word
  x := Job(11)
  y := Job(23)
  i:&Job := &x
  j:&Job := &y
  static for {choice} in [peer]
    expand Select(answer,{choice},i,j)
"""
        for sender in ("choice", "peer"):
            with self.subTest(sender=sender):
                caller = source.replace("choice", sender)
                self.assertEqual(observe(self.export(caller, [], outputs=1)), (23,))
                self.source.write_text(caller.replace("@{b}", "@{a}"))
                self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive from")

    def test_default_relay_keeps_the_quoted_result_lender(self):
        source = """record Job value:word derive copy forget
fragment Read(place out,syntax `slot`,place a,place b)
  static for {slot} in [a]
    f := fn(x:word) -> r:&word@{`slot`}
      return &{b}.value
    q := f(0)?
    ref.word(out,q)
    drop(q)
fragment Issue(place out,place a,place b,syntax key,syntax next={key})
  expand Read(out,{next},a,b)
pub fn caller() -> answer:word
  x := Job(11)
  y := Job(17)
  i:&Job := &x
  j:&Job := &y
  static for label in [j]
    expand Issue(answer,i,j,{label})
"""
        for lender, accepted, denied, value in (("{`slot`}", "{b}", "{a}", 17), ("{slot}", "{a}", "{b}", 11)):
            with self.subTest(lender=lender):
                program = source.replace("{`slot`}", lender)
                caller = program.replace("{b}.value", accepted + ".value")
                self.assertEqual(observe(self.export(caller, [], outputs=1)), (value,))
                self.check_framed("sourceProgram")
                self.source.write_text(program.replace("{b}.value", denied + ".value"))
                self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive from")

    def test_forwarded_braced_role_keeps_its_lender_beside_a_bare_local(self):
        source = """record Job value:word derive copy forget
fragment Read(place dst,syntax {key},place a,place b)
  f := fn(x:word) -> r:&word@{a}
    return &{key}.value
  q := f(0)?
  ref.word(dst,q)
  drop(q)
fragment Select(place dst,syntax `col`,place a,place b)
  static for {col} in [a]
    static for col in [b]
      static for {`col`} in [b]
        expand Read(dst,{col},a,b)
pub fn caller() -> answer:word
  x := Job(11)
  y := Job(23)
  i:&Job := &x
  j:&Job := &y
  static for {choice} in [peer]
    expand Select(answer,{choice},i,j)
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (11,))
        self.source.write_text(source.replace("@{a}", "@{b}"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive from")

    def test_a_literal_input_keeps_its_field_beside_another_column(self):
        source = """record Pair Cost_One:u8[1] Cost_Three:u8[1] derive copy forget
fragment Wrap(place dst, syntax f, syntax prior)
  static for f in [Fresh]
    dst.Cost_{prior}[0] = 71
fragment Relay(place dst, syntax tag, syntax prior={tag})
  expand Wrap(dst,tag,prior)
fragment Choose(place pair)
  static for key in [One]
    static for {key} in [Three]
      expand CALL
pub fn caller() -> first second kept:word
  pair := Pair([11],[9])
  held:bytes := pair.Cost_HELD[..]
  expand Choose(pair)
  x := word(pair.Cost_One[0])
  y := word(pair.Cost_Three[0])
  kept = word(held[0])
  first = x
  second = y
"""
        for call, held, edited, expected in [
            ("Wrap(pair,key,One)", "Three", "One", (71, 9, 9)),
            ("Relay(pair,{key})", "One", "Three", (11, 71, 11)),
        ]:
            with self.subTest(call=call):
                caller = source.replace("CALL", call)
                self.assertEqual(observe(self.export(caller.replace("HELD", held), [], outputs=3)), expected)
                self.source.write_text(caller.replace("HELD", edited))
                self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read")

    def test_repeated_braced_index_keeps_the_inner_place(self):
        fn = self.export("""fragment Edit(place dst, place left, place right)
  static for {slot} in [left]
    static for {slot} in [right]
      dst[{slot}] = 65
pub fn caller(edit dst:mutbytes, i j:word):word
  expand Edit(dst,i,j)
  return dst[j]
""", [BYTE, c.c_size_t, WORD, WORD], outputs=1)
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
        self.assertEqual(observe(fn, data, len(data), 1, 3), (65,))
        self.assertEqual(list(data), [1, 2, 3, 65, 5])

    def test_rebinding_two_aliased_inputs_preserves_each_layout(self):
        for first, second in (("k in [Left]", "peer in [Middle]"),
                              ("peer in [Middle]", "k in [Left]")):
            fn = self.export(f"""codes Fee = Left=7 Middle=13
type Lane_Left = bytes<u8>
type Lane_Middle = bytes<u32le>
fragment Write(place dst,syntax k,syntax peer=k)
  static for {first}
    static for {second}
      dst.Lane_{{peer}}[0] = word(Fee::{{peer}})
pub fn caller(edit dst:mutbytes):word
  expand Write(dst,Right)
  return word(dst[0])
""", [BYTE, c.c_size_t], outputs=1)
            data = (c.c_uint8 * 4)(17, 34, 51, 68)
            self.assertFalse(fn(data, 1, c.byref(WORD())))
            self.assertEqual(list(data), [17, 34, 51, 68])
            self.assertEqual(observe(fn, data, 4), (13,))
            self.assertEqual(list(data), [13, 0, 0, 0])
            self.check_framed("sourceProgram")

    def test_a_private_column_can_read_its_local_and_lexical_name(self):
        fn = self.export("""record Row first alternate:word derive copy forget
codes Fee = first=3 alternate=7
type Lane_first = bytes<u32le>
type Lane_alternate = bytes<u8>
fragment Read(place dst,syntax T)
  static for {T} in [alternate]
    expand Put(dst,T)
fragment Put(place dst,syntax k,rate:word=word(Fee::{k}))
  row := Row(0,0)
  held := &row.alternate
  row.{k} = word(k)
  dst.Lane_{k}[0] = rate +% row.first +% word(held)
fragment Work(place dst)
  first := 13
  static for first in [first]
    expand Read(dst,first)
pub fn caller(edit dst:mutbytes):word
  expand Work(dst)
  return word(dst[0])
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 4)(17, 34, 51, 68)
        self.assertFalse(fn(data, 1, c.byref(WORD())))
        self.assertEqual(list(data), [17, 34, 51, 68])
        self.assertEqual(observe(fn, data, 4), (16,))
        self.assertEqual(list(data), [16, 0, 0, 0])
        self.check_framed("sourceProgram")

    def test_an_independent_hole_keeps_the_callers_layout_and_bounds(self):
        fn = self.export("""type Lane_Left = bytes<u8>
type Lane_Right = bytes<u32le>
fragment Put(place dst,syntax {key})
  dst.Lane_{key}[0] = 7
fragment Write(place dst,syntax a,syntax c)
  static for a in [Left]
    expand Put(dst,c)
pub fn caller(edit dst:mutbytes):word
  static for T in [Right]
    expand Write(dst,{T},{T})
  return word(dst[0])
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 4)(17, 34, 51, 68)
        self.assertFalse(fn(data, 1, c.byref(WORD())))
        self.assertEqual(list(data), [17, 34, 51, 68])
        self.assertEqual(observe(fn, data, 4), (7,))
        self.assertEqual(list(data), [7, 0, 0, 0])
        self.check_framed("sourceProgram")

    def test_relayed_width_preserves_the_other_bytes(self):
        fn = self.export("""type Wide = bytes<u64be>
type Narrow = bytes<u16le>
fragment Edit(place data, syntax item)
  static for item in [Narrow]
    static for {Wide} in [unused]
      data.{item}[0] = 513
fragment Send(place data, syntax input)
  expand Edit(data,{input})
pub fn caller(edit data:mutbytes):word
  expand Send(data,Wide)
  return 0
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 8)(*b"ABCDEFGH")
        self.assertEqual(observe(fn, data, len(data)), (0,))
        self.assertEqual(bytes(data), b"\x01\x02CDEFGH")

    def test_relayed_inputs_select_their_own_columns(self):
        fn = self.export("""type Part = u8
fragment Add(place dst, syntax {key})
  dst +%= {key}
fragment Pick(place dst, syntax first, syntax second)
  static for (first,{second}) in [(3,4)]
    dst = first *% 10 +% {second}
    expand Add(dst,{first})
fragment Width(place dst, syntax kind)
  static for {kind} in [u16]
    dst = word(kind.bit_width)
fragment Relay(place value, place size, syntax a, syntax b, syntax T)
  expand Pick(value,{a},{b})
  expand Width(size,{T})
pub fn caller(Alpha Beta:word) -> value size:word
  expand Relay(value,size,Alpha,Beta,Part)
""", [WORD, WORD], outputs=2)
        self.assertEqual(observe(fn, 91, 23), (37, 8))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_private_tuple_checks_resolved_column_names(self):
        source = """fragment Pair(place dst, syntax {x}, syntax {y})
  dst = {x} *% 100 +% {y}
fragment Make(place dst, syntax {n})
  static for n in [1]
    static for {n} in [2]
      static for (`n`,{`m`}) in [(3,4)]
        expand Pair(dst,`n`,{`m`})
fragment Join(place dst, syntax key)
  static for (Lane_i,Lane_{key}) in [(2,3)]
    dst = Lane_i *% 10 +% Lane_{key}
pub fn caller() -> result joined:word
  expand Make(result,`n`)
  expand Join(joined,j)
"""
        fn = self.export(source, [], outputs=2)
        self.assertEqual(observe(fn), (304, 23))
        self.check_framed("sourceProgram", "sourceEvaluation")
        for old, new in [("{`m`}", "{`n`}"), ("Join(joined,j)", "Join(joined,i)")]:
            self.source.write_text(source.replace(old, new))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "duplicate family parameter")

    def test_nested_declaration_keeps_both_column_names(self):
        source = """fragment Put(place dst, syntax `col`)
  static for col in [old]
    static for (col,`col`) in [(2,3)]
      dst = col *% 10 +% `col`
pub fn caller() -> answer:word
  expand Put(answer,other)
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (23,))
        self.source.write_text(source.replace("answer,other", "answer,col"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "duplicate family parameter")

    def test_redeclaring_an_input_uses_the_supplied_column_name(self):
        source = """fragment Choose(place dst,syntax T,syntax U)
  static for {T} in [u64]
    static for ({T},{U}) in [(u16,u32)]
      dst = word({T}.bit_width) *% 100 +% word({U}.bit_width)
pub fn caller() -> answer:word
  static for ({a},{b}) in [(u8,u64)]
    expand Choose(answer,{a},{b})
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (1632,))
        self.source.write_text(source.replace("(u8,u64)", "(u8,u8)"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "duplicate family parameter")

    def test_nested_columns_compare_their_names_after_two_selections(self):
        source = """fragment Pair(place dst,syntax T)
  static for `T` in [u8]
    static for T in [u16]
      static for ({T},{`T`}) in [(u32,u64)]
        dst = word({T}.bit_width) *% 100 +% word({`T`}.bit_width)
pub fn caller() -> answer:word
  expand Pair(answer,Other)
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (3264,))
        self.source.write_text(source.replace("Other", "T"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "duplicate family parameter")

    def test_supplied_name_and_explicit_quoted_column(self):
        source = """fragment Pair(place dst, syntax T)
  static for (T,`T`) in [(u32,u16)]
    dst = word(T.bit_width) *% 100 +% word(`T`.bit_width)
pub fn caller() -> answer:word
  static for `T` in [u8]
    expand Pair(answer,`T`)
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (3216,))
        self.source.write_text(source.replace("(T,`T`)", "(T,{T})"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "duplicate family parameter")

    def test_a_forwarded_name_keeps_its_quoted_column_and_separate_input(self):
        source = """bytefields Pair_Outer_Peer 12 tag:u8@0
fragment Give(place dst,syntax left,syntax right,n:word=Pair_{left}_{right}.extent)
  dst = n
fragment Select(place a,place b,syntax T,syntax prior)
  static for (T,`T`) in [(Inner,Peer)]
    expand Give(a,prior,`T`)
    expand Give(b,prior,{`T`})
pub fn caller() -> x y:word
  static for {`T`} in [Outer]
    expand Select(x,y,{`T`},{`T`})
"""
        self.assertEqual(observe(self.export(source, [], outputs=2)), (12, 12))

    def test_selected_loop_keeps_bare_and_braced_columns_distinct(self):
        fn = self.export("""fragment Pick(place dst, syntax {left}, syntax {right})
  dst = {left} *% 100 +% {right}
fragment Select(place dst)
  static for op tail sep in [static or in]
    op f{tail} {col} sep [11]
      static for col in [17]
        expand Pick(dst,{col},col)
pub fn caller() -> result:word
  expand Select(result)
""", [], outputs=1)
        self.assertEqual(observe(fn), (1117,))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_supplied_loop_keywords_preserve_binder_scope(self):
        source = """fragment Pick(syntax step=for, syntax lead=i, syntax cell={n})
  static step n {lead}n [7]
    Row cell
static codes Rows columns rank:word
  expand Pick(.., 3)
pub fn caller():word
  total := 0
  static for name value in Rows
    total +%= value
  return total
"""
        self.assertEqual(observe(self.export(source, []))[0], 3)
        omitted = source.replace("Pick(.., 3)", "Pick()")
        self.source.write_text(omitted)
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "column 'rank': expected")
        keyword_cell = omitted.replace("step n", "for n").replace("[7]", "[in]")
        self.source.write_text(keyword_cell.replace("Row cell", "row_{cell} 7"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "row_{n}")
        exposed = omitted.replace("step n", "step {n}")
        self.assertEqual(observe(self.export(exposed, []))[0], 7)
        self.check_framed("sourceProgram")

    def test_syntax_default_can_name_a_captured_constant(self):
        fn = self.export("""fragment Read(place dst,syntax value)
  dst = {value}
fragment Take(place dst,static n,syntax key={n},syntax saved=key)
  static for {key} in [3]
    expand Read(dst,saved)
pub fn caller() -> result:word
  expand Take(result,9)
""", [], outputs=1)
        self.assertEqual(observe(fn), (9,))
        self.check_framed("sourceProgram")

    def test_a_bare_alias_can_bind_a_hole_filled_by_the_caller(self):
        write = """codes Fee = left=8 right=16 middle=42
record Pair left right middle:word derive copy forget
fragment Write(place row, syntax field, n:word=word(Fee::{field}))
  row.{field} = n
"""
        source = write + """fragment Select(place row, syntax key, syntax via=key)
  static for via in [left]
    static for {`R`} in [middle]
      expand Write(row,{via})
pub fn caller():word
  pair := Pair(3,5,7)
  hold := &pair.right
  static for `R` in [right]
    expand Select(pair,{`R`})
  return word(hold) +% pair.left
"""
        forwarded = write + """fragment Select(place row, syntax via)
  static for via in [left]
    expand Write(row,via)
fragment Pass(place row)
  static for R in [`right`]
    expand Select(row,R)
pub fn caller():word
  pair := Pair(3,5,7)
  hold := &pair.right
  expand Pass(pair)
  return word(hold) +% pair.left
"""
        plain = source.replace("`R`", "R")
        middle = source.replace("&pair.right", "&pair.left").replace("+% pair.left", "+% pair.middle")
        same = middle.replace("via", "R")
        protected = middle.replace("for `R`", "for R").replace("for via", "for {via}")
        wrapped = middle.replace("syntax key, syntax via=key", "syntax {via}, syntax {`R`}={via}")
        wrapped = wrapped.replace("for via", "for {via}")
        wrapped = wrapped.replace("Select(pair,{`R`})", "Select(pair,R)").replace("Write(row,{via})", "Write(row,{R})")
        for program, held, edited, expected in (
                (source, "right", "left", 13),
                (plain, "right", "left", 13),
                (plain.replace("syntax key, syntax via=key", "syntax via"), "right", "left", 13),
                (forwarded, "right", "left", 13),
                (forwarded.replace("Select(row,R)", "Select(row,{R})"), "right", "left", 13),
                (same, "left", "middle", 45),
                (wrapped, "left", "middle", 45),
                (same.replace("Write(row,{R})", "Write(row,R)"), "left", "middle", 45),
                (protected.replace("Write(row,{via})", "Write(row,via)"), "left", "middle", 45)):
            self.assertEqual(observe(self.export(program, []))[0], expected)
            self.check_framed("sourceProgram", "sourceOwnership")
            self.source.write_text(program.replace(f"&pair.{held}", f"&pair.{edited}"))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_a_bound_alias_selects_the_same_layout_in_joined_defaults(self):
        fn = self.export("""type middle_Lane = bytes<u32le>
type right_Lane = bytes<u16be>
codes Cost_middle = Fee=513
codes Cost_right = Fee=769
fragment Write(place dst,syntax field,syntax lane={field}_Lane,n:word=word(Cost_{field}::Fee))
  dst.{lane}[0] = n
fragment Select(place dst,syntax alt,syntax R=alt)
  static for R in [left]
    static for {`R`} in [middle]
      expand Write(dst,R)
pub fn caller(edit dst:mutbytes):word
  static for `R` in [right]
    expand Select(dst,{`R`})
  return word(dst[0])
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 4)(17, 34, 51, 68)
        self.assertFalse(fn(data, 2, c.byref(WORD())))
        self.assertEqual(list(data), [17, 34, 51, 68])
        self.assertEqual(observe(fn, data, 4), (1,))
        self.assertEqual(list(data), [1, 2, 0, 0])
        self.check_framed("sourceProgram")

    def test_a_selection_through_a_bare_alias_keeps_its_type_and_loan(self):
        source = """type Bits_left = u8
type Bits_right = u16
record Pair left:word right:word derive copy forget
fragment Put(place row, syntax field, width:word=Bits_{field}.bit_width)
  row.{field} = width
fragment Pick(place row, place live, syntax T, syntax choice={T}, syntax via=choice, syntax saved={via})
  static for choice in [left]
    live = Bits_{via}.bit_width
    expand Put(row,saved)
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

    def test_a_bare_column_cannot_redirect_an_independent_peer(self):
        source = """record Pair left:word right:word derive copy forget
codes Bonus = left=1 right=5
fragment Read(place dst,syntax pick,n:word=word(Bonus::{pick}))
  dst = dst *% 10 +% n
fragment Store(place row,syntax key,syntax peer)
  static expand key in [left]
    bonus := 0
    expand Read(bonus,key)
    expand Read(bonus,peer)
    row.{peer} = bonus
pub fn caller(n:word):word
  row := Pair(n,3)
  hold := &row.left
  expand Store(row,right,right)
  return word(hold) *% 10 +% row.right
"""
        selected = source.replace("expand Store(row,right,right)",
                                  "static for `T` in [right]\n    expand Store(row,{`T`},{`T`})")
        catalog = source.replace("codes Bonus = left=1 right=5",
                                 "codes left = Bonus=1\ncodes right = Bonus=5")
        catalog = catalog.replace("word(Bonus::{pick})", "{pick}::Bonus")
        for program in (source, selected, catalog):
            self.assertEqual(observe(self.export(program, [WORD]), 7)[0], 85)
            self.check_framed("sourceProgram", "sourceOwnership")
            self.source.write_text(program.replace("&row.left", "&row.right"))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_open_defaults_keep_their_own_result_lenders(self):
        source = """record Job value:word derive copy forget
fragment Read(place dst,place a,place b,syntax first={peer},syntax second={peer})
  static for first in [a]
    static for second in [b]
      f := fn(x:word) -> r:&word@{a}
        return &{first}.value
      q := f(0)?
      ref.word(dst,q)
      drop(q)
pub fn caller() -> answer:word
  x := Job(11)
  y := Job(23)
  i:&Job := &x
  j:&Job := &y
  expand Read(answer,i,j)
"""
        for default in ("{peer}", "{`peer`}"):
            with self.subTest(default=default):
                caller = source.replace("{peer}", default)
                self.assertEqual(observe(self.export(caller, [], outputs=1)), (11,))
                self.source.write_text(caller.replace("@{a}", "@{b}"))
                self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive from")

        for column in ("`first`", "{`first`}"):
            with self.subTest(column=column):
                selected = source.replace(
                    "  expand Read(answer,i,j)",
                    f"  static for {column} in [Same]\n    expand Read(answer,i,j,`first`,{column})",
                )
                self.assertEqual(observe(self.export(selected, [], outputs=1)), (11,))
                self.source.write_text(selected.replace("&{first}.value", "&second.value"))
                self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive from")

    def test_forwarding_the_selected_name_keeps_its_result_lender(self):
        source = """record Job value:word derive copy forget
fragment Read(place dst,place lender,syntax item)
  f := fn(x:word) -> result:&word@{lender}
    return &{item}.value
  q := f(0)?
  ref.word(dst,q)
  drop(q)
fragment Choose(place dst,place a,place b,syntax first,syntax key)
  static for first in [a]
    static for key in [b]
      expand Read(dst,b,{key})
pub fn caller() -> answer:word
  x := Job(11)
  y := Job(23)
  i:&Job := &x
  j:&Job := &y
  static for {`key`} in [key]
    expand Choose(answer,i,j,{`key`},{`key`})
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (23,))
        self.source.write_text(source.replace("Read(dst,b,{key})", "Read(dst,a,{key})"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive from")

    def test_equal_defaults_keep_independent_edits_and_loans(self):
        source = """record Row left right third:word derive copy forget
fragment Store(place row,syntax outer=right,syntax inner=right)
  static for {outer} in [left]
    static for inner in [third]
      row.{inner} = 7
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

    def test_bare_column_alias_keeps_list_and_braced_defaults_distinct(self):
        source = """record Pair left:word right:word derive copy forget
fragment Pick(place row, syntax column, syntax alias=column, syntax now=alias, syntax saved=[column], syntax old={column})
  static for column in [left]
    static for {entry} in saved
      static for {right} in [left]
        row.{now} = row.{entry} +% row.{old}
pub fn caller(value:word):word
  row := Pair(3,value)
  expand Pick(row,right)
  return row.left *% 10 +% row.right
"""
        for name, result in (("column", 147), ("{column}", 44)):
            fn = self.export(source.replace("for column in", f"for {name} in"), [WORD])
            self.assertEqual(observe(fn, 7)[0], result)
            self.check_framed("sourceProgram")

    def test_competing_columns_do_not_capture_the_other_input(self):
        source = """codes Fee = left=5 middle=6 right=7
record Row left middle right:word derive copy forget
fragment Put(place row, syntax pick, n:word=word(Fee::{pick}))
  row.{pick} = n
fragment Select(place row, syntax key, syntax peer)
  static for key in [left]
    static for {key} in [middle]
      expand Put(row,key)
      expand Put(row,{key})
      expand Put(row,{peer})
pub fn caller():word
  row := Row(1,2,3)
  expand Select(row,right,right)
  return row.left *% 100 +% row.middle *% 10 +% row.right
"""
        self.assertEqual(observe(self.export(source, []))[0], 567)
        self.check_framed("sourceProgram", "sourceOwnership")
        held = source.replace("  expand Select", "  held := &row.right\n  expand Select")
        self.source.write_text(held.replace("+% row.right", "+% word(held)"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_default_naming_a_column_selects_its_new_binding(self):
        source = """record Pair left:word right:word derive copy forget
fragment Add(place row, syntax target, syntax source)
  row.{target} += row.{source}
fragment Store(place row, syntax key, syntax via={key}, syntax saved={via})
  static expand {via} in [left]
    row.{via} = 5
    expand Add(row,{via},{saved})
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

    def test_a_rebound_input_cannot_redirect_a_forwarded_field(self):
        program = """record Pair left right key:word derive copy forget
fn change(edit ref:word)
  ref +%= 1
fragment Put(syntax row,syntax name,syntax ref=row.{name})
  change(..)?
fragment Each(syntax row,syntax key)
  static for key in [left,right]
    expand Put(row,`key`)
fragment Both(syntax row,syntax key)
  static for key in [left]
    expand Each(row,`key`)
pub fn caller():word
  cell := Pair(1,2,3)
  held := &cell.key
  static for {`key`} in [right]
    expand Both(cell,{`key`})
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
  change(..)?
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
  change(..)?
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
fn change(edit ref:word):word
  ref = 99
  return 8
fragment Write(place dst,syntax ref)
  dst = change(..)?
fragment Act(place dst,syntax row,syntax key,syntax ref=row.{key})
  expand Write(..)
fragment Choose(place dst,syntax role,syntax other,syntax col,syntax saved={role},syntax member=col)
  static for (role,col) in [(other,second)]
    expand Act(dst,saved,member)
pub fn caller() -> done seen held:word
  left := Box(11,22)
  right := Box(33,44)
  borrowed := &right.second
  static for (r,k) in [(left,fi)]
    expand Choose(done,{r},right,{k}rst)
  seen = left.second
  held = word(borrowed)
"""
        for arg in ("..", "edit ref"):
            fn = self.export(source.replace("change(..)", f"change({arg})"), [], outputs=3)
            self.assertEqual(observe(fn), (8, 99, 44))
            self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("saved={role}", "saved=role"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_forwarded_indexed_edit_keeps_each_selected_quote(self):
        fn = self.export("""record Box one two:word derive copy forget
fn change(edit item:word)
  item = 99
fragment Act(syntax row,syntax pos,syntax key,syntax item=row[{pos}].{key})
  change(..)?
fragment Choose(syntax role,syntax index,syntax col,syntax other,syntax next,syntax saved={role},syntax at={index},syntax field={col})
  static for (role,index,col) in [(other,next,two)]
    expand Act(saved,at,field)
pub fn caller():word
  let left:Box[2], right:Box[2]
  array.fill(left,Box(1,2))
  array.fill(right,Box(3,4))
  first := 0
  last := 1
  static for (`r`,`index`,`k`) in [(left,first,one)]
    expand Choose({r},`index`,`k`,right,last)
  return left[0].one
""", [])
        self.assertEqual(observe(fn)[0], 99)
        self.check_framed("sourceProgram", "sourceOwnership")

    def test_a_closed_edit_ignores_a_protected_caller_column(self):
        program = """record Data i j U:word derive copy forget
fn change(edit ref:word)
  ref +%= 1
fragment Apply(place row,syntax key,syntax ref=row.{key})
  change(..)?
fragment Visit(place row,syntax U=i)
  static for U in [i,j]
    expand Apply(row,`U`)
fragment Both(place row)
  expand Visit(row,`U`)
pub fn caller():word
  row := Data(1,1,1)
  held := &row.U
  static for {`U`} in [i]
    expand Both(row)
  return row.i *% 100 +% row.j *% 10 +% word(held)
"""
        self.assertEqual(observe(self.export(program, []))[0], 221)
        self.source.write_text(program.replace("held := &row.U", "held := &row.i"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_projected_defaults_follow_the_declared_input_order(self):
        source = """fragment Emit(syntax {n}, static {width}=7, syntax cell={n}, syntax tag={width})
  static n := 11
  row_{tag} cell
static codes Rows columns amount:word
  expand Emit(3)
pub fn caller():word
  total := word(Rows::row_7)
  static for name value in Rows
    total +%= value
  return total
"""
        fn = self.export(source, [])
        self.assertEqual(observe(fn)[0], 3)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("syntax cell={n}", "syntax cell={later}, static later=2"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "column 'amount': expected")

    def test_forwarded_index_keeps_its_input_after_the_receiver_is_selected(self):
        fn = self.export("""fn change(edit item:word)
  item = 99
fragment Act(syntax data,syntax index,syntax item=data[{index}])
  change(..)?
fragment Choose(syntax role,syntax other,syntax key,syntax next,syntax saved={role},syntax at=key)
  static for (role,key) in [(other,next)]
    expand Act(saved,at)
pub fn caller():word
  left:word[2] := [11,22]
  right:word[2] := [33,44]
  first := 0
  second := 1
  static for i in [first]
    expand Choose(left,right,{i},second)
  return left[1]
""", [])
        self.assertEqual(observe(fn)[0], 99)
        self.check_framed("sourceProgram", "sourceOwnership")

    def test_forwarded_code_indices_keep_their_sources(self):
        (self.work / "provider.vive").write_text("""codes Slot columns rank:word
  Skip 1
  Pick 1
fn bump(edit item:word)
  item +%= 10
fragment Run(syntax operation)
  operation
pub fragment Update(syntax data, syntax index=(Slot::*.len - 1), syntax item=data[index][Slot::Pick])
  expand Run(bump(..)?)
fn chosen(i:word):word => i
pub fragment Select(syntax data)
  bits:word[2] := [0,1]
  static for i in [bits[Slot::Pick]]
    expand Update(data, 0, data[i][chosen(..)? -% i])
""")
        fn = self.export("""import provider (Update, Select)
codes Slot columns rank:word
  Pick 0
fn position(i:word, offset:bytes):word => i +% (offset.len -% 1)
fn nth(key:word):word => key
fragment Wrap(place first, place second, place third, syntax i)
  data:word[2][2] := [[3,17],[41,83]]
  expand Update(data, Slot::Pick)
  expand Update(data, 0, data[ Slot::rank[position(.. offset: b"[")?] ][Slot::*.len -% 1])
  expand Update(data)
  expand Select(data)
  first = data[0][1]
  second = data[0][0]
  third = data[1][1] *% 100 +% data[1][0]
signature Index(values:word[2], key:word)
fn exercise(..ids:Index) -> a b c:word
  Slot:word[1] := [91]
  let bulk local fallback:word
  static for key in [ids.key]
    expand Wrap(bulk, local, fallback, ids.values[nth(..)?])
  return bulk, local, fallback
pub fn caller() -> a b c:word
  values:word[2] := [1,0]
  return exercise(values,1)?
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

    def test_generated_declarations_forward_places(self):
        fn = self.export("""fn pass(item:word):word => item
fragment Apply(place dst, syntax term)
  hidden := 17
  static for item in [hidden]
    dst = term
family Make({item}, first=pass(..)?)
  fn from_family(n:word):word
    let before after:word
    expand Apply(before, first)
    next := n +% 1
    static for item in [next]
      expand Apply(after, pass(..)?)
    return before +% after
  fn shadow(item n:word):word => pass(..)?
instantiate Make(n)
signature Pair(a b:word)
fn sum(..item:Pair):word => item.a +% item.b
static for item in [`x`]
  fn from_loop(..x:Pair):word
    let result:word
    expand Apply(
      result,
      sum(..)?
    )
    return result
pub fn caller() -> generated local selected:word
  return from_family(3)?, shadow(5,7)?, from_loop(5,6)?
""", [])
        self.assertEqual(observe(fn), (7, 5, 11))
        self.check_framed("sourceProgram")
        self.source.write_text("""fn pass(item:word):word => item
family Make(term, {item})
  pub fn caller(n:word):word => term
instantiate Make(pass(..)?, n)
""")
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "no visible place 'item' to forward")

    def test_generated_local_function(self):
        (self.work / "firm.vive").write_text("""fn inner(x:word):word => x +% 10
fragment Apply(place dst, value:word)
  dst = inner(value)?
pub family Read
  namespace wire
    pub fn outer(value:word) -> direct shared:word
      inner := fn(x:word):word => x
      expand Apply(shared, value)
      return inner(value)?, shared
""")
        fn = self.export("""import firm (Read)
fn inner(x:word):word => x +% 20
instantiate Read
pub fn caller(x:word) -> local helper client:word
  a b := wire_outer(x)?
  return a, b, inner(x)?
""", [WORD])
        self.assertEqual(observe(fn, 3), (3, 13, 23))
        self.check_framed("sourceProgram")

    def test_fragment_forwarding_scope(self):
        source = """fn update(edit n:word):word
  n +%= 1
  return n
fragment Deferred(place dst, syntax run)
  dst = run
fragment Add(place n, place dst)
  expand Deferred(dst, update(..)?)
pub fn caller(val n:word) -> changed original result:word
  changed = 0
  expand Add changed result
  expand Deferred(original, update(..)?)
  return changed, n, result
"""
        fn = self.export(source, [WORD])
        self.assertEqual(observe(fn, 14), (1, 15, 1))
        self.check_framed("sourceProgram")
        for body in ("dst = n", "n += 1"):
            self.source.write_text(source.replace("dst = run", body))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                                 "needs an input for 'n'")

    def test_composed_using_owns_one_record(self):
        fn = self.export("""record Pair item:u8 tag:word
fragment Build(syntax tail, syntax part, syntax item, syntax dst)
  l:u8 := 17
  l{tail} item:u8
  item = l
  u{part}ing dst:Pair := Pair(item:item, tag:29)
pub fn caller():word
  expand Build(et, s, small, row)
  return word(row.item) +% row.tag
""", [])
        self.assertEqual(observe(fn)[0], 46)
        self.check_framed("sourceProgram")

    def test_forwarded_keyword_follows_the_private_and_selected_places(self):
        fn = self.export("""fn pick(`read` `true`:word):word => `read` +% `true`
fragment Take(place dst, syntax item)
  read := 17
  `true` := 5
  static for read in [item]
    dst = pick(..)?
    dst +%= read
  dst +%= pick(..)?
pub fn caller(`read`:word) -> result:word
  expand Take(result, read)
""", [WORD])
        self.assertEqual(observe(fn, 7)[0], 41)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_supplied_tuple_keeps_an_independent_field_edit(self):
        source = """record Row left middle right:word derive copy forget
fragment Write(place row,syntax prior,syntax names)
  static for {names} in [(left,middle)]
    row.{prior} = 71
    row.{right} = 83
pub fn caller() -> first second last:word
  row := Row(3,5,7)
  hold := &row.middle
  expand Write(row,right,(right,tail))
  first = row.left
  second = row.right
  last = word(hold)
"""
        for program in (source, source.replace("right,(right", "`right`,(`right`")):
            self.assertEqual(observe(self.export(program, [], outputs=3)), (83, 71, 5))
            self.check_framed("sourceProgram", "sourceOwnership")
            self.source.write_text(program.replace("&row.middle", "&row.right"))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_selected_quote_survives_a_competing_protected_name(self):
        source = """record Pair x fresh:word derive copy forget
fragment Write(place row,syntax field)
  static for field in [fresh]
    row.{field} = 9
pub fn caller():word
  row := Pair(1,2)
  hold := &row.x
  static for key in [`x`]
    static for {`x`} in [x]
      expand Write(row,key)
  return word(hold) *% 10 +% row.fresh
"""
        for program in (source, source.replace("key", "`x`")):
            self.assertEqual(observe(self.export(program, [], outputs=1)), (19,))
            self.check_framed("sourceProgram", "sourceOwnership")
            self.source.write_text(program.replace("&row.x", "&row.fresh"))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_rebound_name_and_its_alias_edit_the_same_field(self):
        source = """record Row left right:word derive copy forget
fragment Apply(place row,syntax key,syntax held=key)
  static for key in [right]
    row.{key} = 4
    row.{held} +%= 5
fragment Own(place row)
  static for column in [left]
    expand Apply(row,column)
pub fn caller():word
  row := Row(1,2)
  expand Own(row)
  return row.left *% 10 +% row.right
"""
        for name, key in [("read", "key"), ("{`T`}", "key"), ("T", "`key`")]:
            with self.subTest(name=name, key=key):
                fn = self.export(source.replace("column", name).replace("key", key), [], outputs=1)
                self.assertEqual(observe(fn), (19,))
                self.check_framed("sourceProgram")

    def test_selected_word_can_declare_and_read_a_private_place(self):
        fn = self.export("""fn pick(x:word):word => x
fragment Read(syntax x, place dst)
  dst = pick(..)?
fragment Take(place dst) local spare picked
  `let`:word := 17
  static for head key in [let picked]
    head spare key:u8
    key = 5
    x{head}:word := word(key)
    expand Read(x{head},dst)
    dst +%= head
pub fn caller() -> result:word
  expand Take(result)
""", [])
        self.assertEqual(observe(fn)[0], 22)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_quoted_template_roles_forward_the_current_selection(self):
        (self.work / "provider.vive").write_text("""fn `min`(a b:word):word => a *% 100 +% b
fn next(item:word):word => item
fragment Apply(place total, syntax {item}, syntax op)
  total +%= op(next(..)?, 4)?
pub fragment Bind(place total, syntax `item`, syntax `min`)
  expand Apply(total, `item`, `min`)
""")
        source = """import provider (Bind)
fn `min`(a b:word):word => a *% 10 +% b
pub fn caller():word
  total := 0
  item := 19
  source := 3
  static for item in [source]
    expand Bind(..)
    expand Bind(total, item, `min`)
    expand Bind(total, `item`, `min`)
  return total
"""
        self.assertEqual(observe(self.export(source, []))[0], 231)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_range_forwards_a_braced_quoted_input(self):
        source = """fn amount(price:word):word => price
fragment Read(place dst, syntax {`price`})
  dst +%= amount(..)?
fragment Send(place dst, syntax {`price`}, syntax dot=.)
  expand Read(..)
  expand Read({dot}{dot})
pub fn caller():word
  dst := word(0)
  price := word(3)
  billed := word(17)
  expand Send(dst,billed)
  return price +% dst
"""
        self.assertEqual(observe(self.export(source, []))[0], 37)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_range_selects_a_column_beside_a_quoted_namesake(self):
        source = """codes c = Base=3
codes First = Base=5
codes Second = Base=7
fragment Add(place dst, syntax c, n:word=word({c}::Base))
  dst = dst *% 10 +% n
fragment Choose(place dst)
  static for {c} in [First]
    static for `c` in [Second]
      expand Add(..)
      expand Add(dst,c)
      expand Add(dst,`c`)
pub fn caller():word
  dst := word(0)
  expand Choose(dst)
  return dst
"""
        self.assertEqual(observe(self.export(source, []))[0], 537)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_protected_declaration_binds_the_supplied_destination(self):
        source = """fn add(left right:word):word => left *% 10 +% right
fragment Put(place dst, syntax `left`, syntax right, syntax {middle})
  left := 7
  `left` := 2
  `right` := 19
  right := 3
  middle := 11
  {middle} := 13
  dst = add(..)? +% `right` +% middle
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
fragment Compute(place dst, place item)
  twice := fn(item alt:word):word => next(static for item in [alt] => next(..)?)?
  dst = twice(7, 12)? +% item
pub fn caller():word
  n := 10
  let score:word
  expand Compute(score, n)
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
family Start({slot})
  pub fn caller():word
    rec := Input(4)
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
  read:word[2] := [3,17]
  let first:word
  invoke bump(edit read[0], first)?
  dst = first
  static for item in [read[Slot::Last]]
    let output:word
    invoke bump(..)?
    dst +%= output +% item
pub fn caller():word
  read:word[2] := [93,99]
  let score:word
  expand Bind(score)
  return score
"""
        self.assertEqual(observe(self.export(source, []))[0], 40)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_static_forwarding_keeps_caller_syntax_in_its_scope(self):
        source = """fn bump(edit item:word):word
  item +%= 1
  return item
fragment Later(place dst, syntax action)
  temp := 8
  static for item in [temp]
    dst = action
pub fn caller():word
  item := 64
  data:word[2] := [3,17]
  score := 0
  static for item in [data[0] data[1]]
    score +%= bump(..)?
  let extra:word
  expand Later(extra, bump(..)?)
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
  using read := Row(17)
  data:word[2] := [3,5]
  dst = 0
  static for item in [read.value data[Slot::Last] data[false]]
    dst +%= bump(..)?
  dst +%= read.value +% data[1]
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

    def test_generated_column_reports_the_selected_name(self):
        self.source.write_text("""fragment Count(place dst)
  static for name in [a]
    static for count_{name} in [missing]
      dst +%= count_{name}
pub fn caller():word
  total := 0
  expand Count(total)
  return total
""")
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "caller.vive:3:33:", "unknown place 'missing'")

    def test_inner_constant_binds_the_completed_private_name(self):
        fn = self.export("""fragment Count(place dst)
  static for tail in [a]
    size_{tail}:word := 17
    static size_{tail} := 3
    dst = size_{tail}
pub fn caller():word
  static size_a := 7
  let n:word
  expand Count(n)
  return size_a +% n
""", [])
        self.assertEqual(observe(fn)[0], 10)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_fragment_row_distinguishes_literal_and_private_prefixes(self):
        fn = self.export("""fragment Build(place dst) local spare picked u
  static for tail suffix key in [et sing picked]
    u{suffix} other:u8 := 17
    l{tail} spare key:u8
    key = u{suffix}
    dst = word(key)
pub fn caller() -> result:word
  expand Build(result)
""", [])
        self.assertEqual(observe(fn)[0], 17)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_static_rows_select_declarations_and_keep_operand_spans(self):
        fn = self.export("""record Row small:i16 derive copy forget
fn plus(edit dst:i16, value:i16)
  dst +%= value
pub fn caller():word
  row := Row(15)
  `else`:i16 := 3
  static expand op dst step sep value in [let amount for in 99]
    op spare dst:i16
    dst = 0
    static step i, in value sep [
      Low row.small,
      Adjust -1,
      High else,
    ]
      plus edit dst value ?
  slots:array<i16,1> := [amount]
  static expand tail key in [dit picked]
    e{tail} slots[0] as n -> key:word?
      yield word(n)
  return picked
""", [])
        self.assertEqual(observe(fn)[0], 17)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_typed_destinations_keep_call_labels(self):
        source = """fn read(item:u8):word => word(item) +% 1
family Build(declare, item)
  fn next(n:u8):word
    declare unused item:u8
    item = n
    return read(item # literal call label
      :item)?
instantiate Build(let, stored)
fragment Save(syntax item, n:u8)
  item:word := read(item
    :n)?
pub fn caller(item:u8) -> first second third:word
  after := next(item)?
  expand Save(total, item)
  buffer:array<u8,2> := [17, 9]
  static expand key in [chosen]
    edit buffer[0] as entry -> key:word?
      yield read(item:entry)?
  return after, total, chosen
"""
        split = source.replace("declare unused", "{declare}et unused").replace("Build(let,", "Build(l,")
        for code in (source, split):
            fn = self.export(code, [c.c_uint8])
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
fragment Price(place dst, place row, syntax {key})
  place cost = row.{key}
  add dst row.{key} cost
  dst += row.{key} + (row).{key}
fragment Quote(place dst, place row)
  expand Price(dst, row, dst)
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
        fn = self.export("""fragment Widths(place dst, syntax {key})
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
  dst = width(..bounds)?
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

    def test_quoted_syntax_input_keeps_the_selected_catalog(self):
        fn = self.export("""codes Keys = One=1
codes Alt = One=2
fragment Read(place dst, syntax `Keys`, cost:word=`Keys`::One, syntax total=(cost *% 10), price:word=total)
  dst = price +% Keys::One
fragment Visit(place dst, syntax color=Alt)
  static for book in [color]
    expand Read(dst,book)
pub fn caller():word
  n := 0
  expand Visit(n)
  return n
""", [])
        self.assertEqual(observe(fn)[0], 21)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_protected_parameter_supplies_a_label_and_default(self):
        fn = self.export("""fn join(`else`:word=0, right:word=0):word => `else` *% 100 +% right
fragment Sum(place dst, syntax `else`, syntax first={else})
  dst = join(`else`: first, {else}: 7)?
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

    def test_protected_hole_selects_a_distinct_input(self):
        fn = self.export("""fragment Add(place value, syntax `item`, syntax `first-name`)
  item := 3
  value = {item} *% 100 +% {`item`} *% 10 +% {`first-name`}
pub fn caller(n:word) -> result:word
  expand Add(result,n,7)
""", [WORD])
        self.assertEqual(observe(fn, 2)[0], 327)
        self.check_framed("sourceProgram")

    def test_static_fragment_headers_keep_protected_declarations(self):
        (self.work / "provider.vive").write_text("""signature Params(n:word=3)
signature Blue(n:word=5)
type Lane = u16
type Narrow = u8
type Second<A,T> = T
fn asword<T:integer>(v:T):word => word(v)
pub fragment Read(place literal, place cell)
  static for (Params,Lane,size) in [(Blue,Narrow,4)]
    f := fn(..`Params`):word => n
    g := fn(..Params):word => n
    v:Second<u8[(2+3)],`Lane`> := 257
    h := fn(x:`Lane`):word => asword<Second<u8[(2+3)],`Lane`>>(x)?
    xs:array<u8,`size`> := [1,2,3,4]
    literal = f()? +% h(v)?
    cell = g()? +% xs.len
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
    dst = f(7,12)? +% selected
pub fn caller(n:word) -> out:word
  expand Get(out,n)
""", [WORD])
        self.assertEqual(observe(fn, 3)[0], 17)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_worker_input_can_default_to_a_captured_place_name(self):
        fn = self.export("""fn digits(a b value:word):word => a *% 100 +% b *% 10 +% value
fragment Pair(place dst, place value, syntax key=value)
  g := fn({key}:word):word => digits({value},{key},..)?
  dst = g(9)?
pub fn caller(src:word) -> omitted supplied:word
  expand Pair(omitted,src)
  expand Pair(supplied,src,value)
""", [WORD])
        self.assertEqual(observe(fn, 5)[:2], (599, 595))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_protected_inputs_leave_worker_keyword_and_type_literal(self):
        fn = self.export("""fragment Work(place dst,static `fn`,place `word`)
  selected := 3
  static for `word` in [selected]
    f := fn(x:word):word => x + `word` + `fn`
    dst = f(7)?
  dst +%= `word`
pub fn caller(inp:word) -> dst:word
  expand Work(dst,5,inp)
""", [WORD])
        self.assertEqual(observe(fn, 91)[0], 106)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_supplied_initializer_selects_a_whole_worker_signature(self):
        fn = self.export("""signature Whole(item:word) -> out:word
fragment Pick(place dst, syntax item, syntax Op=:=, syntax Prefix=move, syntax Head=fn) local f
  f {Op} Prefix Head:Whole => item +% {item}
  dst = f(7)?
pub fn caller(n:word) -> result:word
  value := n
  expand Pick(result,value)
""", [WORD])
        self.assertEqual(observe(fn, 13)[0], 20)
        self.check_framed("sourceEvaluation")

    def test_supplied_arrow_closes_nested_worker_result(self):
        fn = self.export("""record Box<T> value:T
fragment Choose(place dst,syntax arg,syntax arrow)
  work := fn(arg:word):Box<Box<word>> arrow Box(Box(arg +% arg))
  using pair := work(7)?
  dst = pair.value.value
pub fn caller() -> out:word
  expand Choose(out,3,=>)
""", [])
        self.assertEqual(observe(fn)[0], 14)
        self.check_framed("sourceProgram")

    def test_worker_value_follows_the_column_default_but_keeps_the_input_type(self):
        (self.work / "provider.vive").write_text("""type left = u8
type right = u32
record Pair left right:word derive copy forget
signature Fields(row(left right):Pair)
pub fragment Read(place dst, syntax left, syntax first={left}, syntax column={first})
  static for column in [right]
    worker := fn(..Fields):word => left * 100 + {left} * 10 + sizeof<{left}>()
    dst = worker(Pair(7,5))?
""")
        fn = self.export("""import provider (Read)
type left = u16
fragment Relay(place selected,place separate,syntax target,syntax other)
  expand Read(selected,{target})
  expand Read(separate,{target},other)
pub fn caller() -> inherited independent selected separate:word
  left := 6
  a := 0
  b := 0
  c := 0
  expand Read(a,left)
  expand Read(b,left,left)
  static for T in [left]
    expand Relay(c,separate,{T},left)
  inherited = a
  independent = b
  selected = c
""", [], outputs=4)
        self.assertEqual(observe(fn), (752, 762, 752, 762))
        self.check_framed("sourceProgram")

    def test_worker_column_leaves_the_byte_layout_selector_in_its_own_scope(self):
        fn = self.export("""type left = bytes<u16le>
type right = bytes<u32be>
fragment Read(place dst, syntax left, syntax column={left})
  static for column in [right]
    worker := fn(left right:word):word => "abcd".{left}[@0] + {left}
    dst = worker(7,5)?
pub fn caller() -> dst:word
  left := 6
  expand Read(dst,left)
""", [])
        self.assertEqual(observe(fn)[0], 0x6261 + 5)
        self.check_framed("sourceProgram")

    def test_worker_roles_shadow_bare_template_inputs(self):
        fn = self.export("""signature Data src:bytes
fn fn(k:word):word => k
fn pick(key n:word):word => key +% n
fragment Work(place dst, syntax key, static n, syntax Head)
  static for Maker in [Head]
    f := Maker(key n:word):word => pick(..)? +% key +% n +% {key} +% {n}
    tail := Head(key)?
    dst = f(7,5)? +% tail
fragment Count(place dst,syntax key,syntax max=1)
  f := fn(..key:key, ceiling:u8=u8.max) -> view:bytes@key.src
    return key.src[max..]
  data := "abc"
  suffix:bytes@data := f(data)?
  dst = suffix.len
pub fn caller(input:word) -> value size:word
  subtotal := 0
  expand Work(subtotal,input,3,fn)
  expand Count(size,Data)
  value = subtotal
""", [WORD])
        self.assertEqual(observe(fn, 91)[:2], (209, 2))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_worker_role_shadows_its_enclosing_static_column(self):
        program = """fn next(item:word):word => item +% 1
fragment Compute(place dst,ROLE item,place `else`)
  selected := 3
  static for OUTER in [selected]
    static for head in [fn]
      twice := head(item `else`:word) -> result:word
        static for item in [4]
          guard item == 4 && {item} == CELL
          static for {item} in [6]
            guard item == 4 && {item} == 6
            static for item in [8]
              guard item == 8 && {item} == 6
        return next(next(..)?)? +% {item} +% `else`
      dst = twice(7,12)? +% OUTER
pub fn caller(n:word) -> value original:word
  expand Compute(value,ARG,n)
  original = n
"""
        heading = "(item `else`:word) -> result:word"
        for role, key, arg, cell in [("place", "item", "n", "4"), ("place", "{item}", "n", "3"),
                                     ("syntax", "item", "`n`", "4"), ("syntax", "{item}", "n", "3"),
                                     ("syntax", "{item}", "{n}", "3")]:
            source = program.replace("ROLE", role).replace("OUTER", key).replace("CELL", cell).replace("ARG", arg)
            inherited = "signature Step" + heading + "\n" + source.replace("head" + heading, "head:Step")
            for body in (source, inherited):
                with self.subTest(role=role, key=key, arg=arg, inherited=body == inherited):
                    fn = self.export(body, [WORD])
                    self.assertEqual(observe(fn, 91)[:2], (27, 91))
                    self.check_framed("sourceProgram", "sourceEvaluation")

    def test_worker_roles_leave_value_matches_and_cleanup_operands_visible(self):
        fn = self.export("""record Box k:word derive copy forget
interface Check
  fn test(self:ref<Self>,first:word)
fragment Probe(place dst,syntax item,syntax Head,syntax Prefix=move,syntax move=fn,syntax rows=[2],syntax `init`=:=,syntax Body= =>) local first
  values:word[1] := [static for x in rows => x]
  first `init` move(item:word):word Body item
  using p:Check := Prefix Head(item:word)
    guard item == 7
  p.test(first(7)?)?
  using row:Box := Box(item)
    x := match item
      0 => values[0]
      _ => row.k
    dst = x
pub fn caller(n:word) -> dst:word
  expand Probe(dst,n,fn)
""", [WORD])
        self.assertEqual(observe(fn, 0)[0], 2)
        self.assertEqual(observe(fn, 91)[0], 91)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_family_and_static_keys_share_protected_names(self):
        fn = self.export("""fn `min`(a b:word):word => a *% 10 +% b
family Make(name, `min`, `if`=2)
  fn name(a:word):word
    if a == 3
      return `min`(a, `if`)?
    return min(a, 6)?
instantiate Make(first, min)
instantiate Make(second, `min`, 9)
pub fn caller() -> total:word
  n := first(3)? +% second(3)? +% second(4)?
  static for `slot-index`, `else` in [3,4]
    if {`slot-index`} == 0
      n +%= `else`
    else
      n +%= {else}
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
          dst = f(7,255)?
pub fn caller() -> out:word
  expand Work(out)
""", [])
        self.assertEqual(observe(fn)[0], 268)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_quoted_column_distinguishes_type_properties_from_record_fields(self):
        fn = self.export("""type T = u16
type Cell = u8
type Tag<U> = U
codes Flags = Keep Drop
codes Mode = Bit=3
record Entry bit_width:word derive copy forget
record Box item:Entry derive copy forget
fn get(x:Entry):word => x.bit_width
methods get
fragment Pick(place width,place lane,place value,syntax box)
  static for (T,Tag,key) in [(Cell,Cell,bit_width)]
    static for (A,B) in [(`T`,`Tag`)]
      width = A.{key}
      lane = B<u32>.bit_width
  static for T in [box.item]
    value = `T`.bit_width +% `T`.get()?
  static for (Flags,length,flag) in [(Mode::Bit,len,mask)]
    static for U in [`Flags`]
      value +%= U::*.{length} +% U.{flag} +% U.bits
pub fn caller() -> width lane value:word
  `source-box` := Box(Entry(23))
  expand Pick(width,lane,value,`source-box`)
""", [])
        self.assertEqual(observe(fn), (16, 32, 59))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_quoted_column_distinguishes_declared_calls_from_local_workers(self):
        (self.work / "provider.vive").write_text("pub fn get():word => 11\n")
        fn = self.export("""import "provider.vive" as Peer
fn Name():word => 11
fn Other():word => 17
fn Pick<X>(n:X):word => 31
fragment Run(place declared,place worker,place typed,syntax f)
  static for (Name,Pick,Peer,end) in [(Other,f,f,d)]
    static for (G,H,P) in [(`Name`,`Pick`,`Peer`)]
      invoke P.get(declared)?
      declared +%= G()?
      invoke H(3,worker)?
      worker = H(worker)?
      typed = H<wor{end}>(5)?
pub fn caller() -> declared worker typed:word
  f := fn(n:word):word => n +% 2
  expand Run(declared,worker,typed,f)
""", [])
        self.assertEqual(observe(fn), (22, 7, 31))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_braced_column_supplies_a_type_and_a_computed_count(self):
        fn = self.export("""type T = u8
type Next = u64
fragment Read(place literal,place current,place bytes)
  static for T in [Next]
    static for {U} in [`T`]
      literal = sizeof<{U}>()
    static for {U} in [T]
      current = sizeof<{U}>()
  static for T in [2]
    static for {U} in [`T`]
      bytes = sizeof<array<{U},{U} + 1>>()
pub fn caller() -> a b c:word
  expand Read(a,b,c)
""", [])
        self.assertEqual(observe(fn), (1, 8, 3))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_nested_quote_retains_the_catalog_and_indexed_place(self):
        (self.work / "provider.vive").write_text("""codes T = Item=5 Ix=0
codes Next = Item=7
fragment Work(place dst, syntax book, v:word=book::Item)
  dst = v
pub fragment Via(place dst, syntax key)
  expand Work(dst,key)
pub fragment Pick(place dst,syntax data)
  static for Item in [data[T::Ix]]
    static for Alias in [`Item`]
      static for X in [`Alias`]
        dst = X
""")
        fn = self.export("""import provider (Via, Pick)
codes T = Item=11 Ix=1
codes Next = Item=17
fragment Literal(place dst)
  static for T in [Next]
    static for U in [`T`]
      expand Via(dst,U)
      static for k in U
        dst +%= 1
fragment Selected(place dst)
  static for `T` in [Next]
    expand Via(dst,`T`)
pub fn caller() -> a b c:word
  data := [23,31]
  expand Pick(c,data)
  expand Literal(a)
  expand Selected(b)
""", [])
        self.assertEqual(observe(fn), (13, 17, 23))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_protected_family_catalog_keeps_its_suppliers_site(self):
        (self.work / "provider.vive").write_text("""codes Slot = Pick=1
static table Rows
  Slot::Pick
pub family Build(name, `source-key`=Rows)
  static for x in `source-key`
    static for y in {`source-key`}
      pub fn {name}():word => x *% 10 +% y
""")
        fn = self.export("""import provider (Build)
codes Slot = Pick=7
static table Rows
  Slot::Pick
instantiate Build(first)
instantiate Build(second, Rows)
pub fn caller():word => first()? +% second()?
""", [])
        self.assertEqual(observe(fn)[0], 88)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_forward_protected_column_inside_a_worker(self):
        source = """fn read(item:word):word => item
fragment First(place dst,place item)
  f := fn(`item` alt:word):word
    static for `item` in [alt]
      return read(..)?
  dst = f(7,12)?
fragment Second(place dst,place `item`)
  f := fn(item alt:word):word
    return read(static for `item` in [alt] => read(..)?)?
  dst = f(3,4)?
pub fn caller(n:word) -> x y:word
  expand First(x,n)
  expand Second(y,n)
"""
        inherited = "signature Both(item alt:word)\n" + source.replace(
            "fn(`item` alt:word)", "fn(..Both)").replace("fn(item alt:word)", "fn(..Both)")
        for program in (source, inherited):
            fn = self.export(program, [WORD])
            self.assertEqual(observe(fn, 91)[:2], (12, 4))
            self.check_framed("sourceProgram", "sourceEvaluation")

    def test_generated_declarations_keep_written_worker_roles(self):
        fn = self.export("""family Make(name, `else`)
  fn name(n:word):word
    worker := fn(`else`:word):word => `else` +% {else}
    return worker(7)?
instantiate Make(first,n)
static for item in [3]
  static for mode in [move]
    static for head in [fn]
      fn second():word
        worker := mode head(item:word):word => item +% {item}
        return worker(7)?
fn id(x:word):word => x
family Nested(bind,arrow,v,Ty)
  static for item in [3]
    static for head in [fn]
      fn third():word
        worker bind head(item Ty:word):word
          add {bind} head(v:Ty):word {arrow} item +% Ty +% {item} +% id(static for n in [v] => n)?
          return add(2)?
        return worker(7,5)?
instantiate Nested(:=,=>,19,word)
pub fn caller(n:word):word => first(n)? +% second()? +% third()?
""", [WORD])
        self.assertEqual(observe(fn, 91)[0], 125)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_bare_family_input_can_supply_the_worker_arrow(self):
        fn = self.export("""family Make(item,arrow)
  static for name in [base]
    fn name():word => item
  fn target():word
    f := fn(item:word):word arrow item
    return f(7)? +% base()?
instantiate Make(3,=>)
pub fn caller():word => target()?
""", [])
        self.assertEqual(observe(fn)[0], 10)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_static_move_and_compact_opening_keep_distinct_roles(self):
        fn = self.export("""record Cell repr C value:word derive copy forget
fragment Work(place out,syntax head)
  static for mode in [move]
    one := mode head(mode:word):word => mode
    out = one(3)?
  static for mode in [fn]
    two := mode head(value):Cell => value
    cell := Cell(5)
    out +%= two(head:cell)?
pub fn caller() -> n:word
  expand Work(n,fn)
""", [])
        self.assertEqual(observe(fn)[0], 8)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_keyword_columns_can_name_worker_inputs(self):
        fn = self.export("""fragment Get()
  static for head in [fn]
    static for mode in [move]
      f := mode head(mode head:word):word => mode +% head
      return f(2,3)?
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
  match:word := item.`Tag`
  `true` := `match`
  Tag := 11
  `fn` := `Tag`
  value := fn(x:word):word => x
  `expand` := value(`fn`)?
  `scope` := expand
  scope
    guard true
    expand Add(dst, `true`, scope)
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
  static for phase in [0]
    again_{phase}:
    dst = step(..)?
    if n < 2 goto again_{phase}
pub fn caller(x:word) -> a b last:word
  a = x
  b = 11
  static expand item in [a b]
    expand Visit(item, last)
  return a, b, last
"""
        for text in (source, source.replace("static expand item", "static for item"),
                     source.replace("Visit(place n", "Visit(syntax n")):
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

    def test_bare_parameters_bind_in_typed_headers(self):
        source = """type Tag = u8
fn pair(x:word, Sig:word):word => x +% Sig
signature Step(value:u8)
family Make(Head, Name, Shape, Sig)
  Head Name<Shape:integer>:Sig:word
    f := fn:Sig:word => word(value +% 1)
    n := f(value)?
    return pair(n, Sig: sizeof<Shape>())?
instantiate Make(fn, read, Tag, Step)
pub fn caller() -> direct wide selected:word
  direct = read<u16>(255)?
  wide = read<u32>(254)?
  static for Head Sig in [fn Step]
    f := {Head}:Sig:word => word(value +% 1)
    selected = pair(f(255)?, Sig: 0)?
"""
        bare = source.replace("f := fn:", "f := move Head:").replace("f := {Head}:", "f := Head:")
        split = source.replace("Head Name<", "f{Head} Name<").replace("Make(fn,", "Make(n,")
        for code in (bare, split):
            fn = self.export(code, [])
            self.assertEqual(observe(fn), (2, 259, 0))
            self.check_framed("sourceProgram", "sourceEvaluation")

    def test_numeric_parameter_keeps_its_lexical_scope(self):
        provider = self.work / "provider.vive"
        fragment = """pub fragment Mix(place dst,place n,syntax Shape)
  dst = T(n)? +% Shape(n)?.bits
"""
        provider.write_text("fn T(n:word):word => n +% 1\n" + fragment)
        fn = self.export("""import provider (Mix)
namespace bits
  fn convert<T:integer>(n:word):word
    let dst:word
    expand Mix(dst,n,T)
    invoke T(n,total)?
    return dst +% total
  fn encode<T:float>(n:word):word => `T`(n)?.bits
  fn T(n:word):word => n +% 7
pub fn caller(n:word) -> sum bits:word
  return bits_convert<u8>(n)?, bits_encode<f32>(n)?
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
  dst = bump<Tag>(n)? +% bump<Shape>(n)? +% sizeof<Size>()
pub family Make(Name, Shape, Bound)
  pub fn {Name}<Tag:integer,{Bound}:integer>(n:Shape):word
    return bump<Tag>(word(n))? +% word(n +% 1) +% Bound.bit_width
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
  return outer<u16,u32>(255)?, read<u16,u32>(255)?, word(row.value +% 1)
""", [])
        self.assertEqual(observe(fn), (260, 288, 0))
        self.check_framed("sourceProgram")

    def test_supplied_call_keeps_its_own_declaration(self):
        (self.work / "provider.vive").write_text("""pub family Make(Name,Shape)
  fn {Name}<T:integer>(n:word):word => Shape(n)?.bits
""")
        source = """import provider (Make)
instantiate Make(read,T)
pub fn caller(n:word):word => read<u8>(n)?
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
  pub type Narrow<Index> = Width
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
  return read<u16>(&row)?, sizeof<Narrow<u16>>(), word(row.value)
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
type Lane<T> = u16
pub fn caller() -> a b c:word
  expand Read(a, b, c, Tag)
""", [])
        self.assertEqual(observe(fn), (4294967295, 8, 256))
        self.check_framed("sourceProgram")

    def test_private_quoted_column_preserves_the_supplied_type_scope(self):
        (self.work / "lib.vive").write_text("""type x = u8
type y = u32
type z = u16
fragment Charge(place dst, n:word)
  dst = n
pub fragment Choose(place dst, place same, syntax T=x)
  static for `T` in [y]
    expand Charge(dst,sizeof<{T}>())
  static for `T` in [z]
    same = {T}.bit_width
""")
        fn = self.export("""import lib (Choose)
type z = word
pub fn caller() -> dst same:word
  expand Choose(dst,same,z)
""", [])
        self.assertEqual(observe(fn)[:2], (8, 64))
        self.check_framed("sourceProgram")

    def test_supplied_segments_follow_their_columns_after_a_private_prefix(self):
        (self.work / "lib.vive").write_text("""fn get_A_C():word => 5
fn A_C():word => 73
fn B_D():word => 15
fragment Read(place dst, syntax input)
  dst = input
pub fragment Choose(place code, place cost, syntax lane, syntax {kind}, syntax extra)
  static for first next unit in [A B C]
    pre_{first}_{unit}:word := 11
    pre_{next}_{unit}:word := 19
    static for {lane} {kind} in [A C]
      code = {lane}_{kind}()?
      expand Read(cost,pre_{lane}_{kind})
      cost +%= get_{first}_{extra}()?
""")
        fn = self.export("""import lib (Choose)
fn A_C():word => 22
fn B_D():word => 44
pub fn caller() -> code cost:word
  static for last in [C]
    expand Choose(code,cost,B,D,{last})
""", [])
        self.assertEqual(observe(fn)[:2], (73, 16))
        self.check_framed("sourceProgram")

    def test_omitted_segment_keeps_the_helper_default(self):
        fn = self.export("""codes Left = Width=1
codes Last = Width=2
fragment Read(place dst, syntax key=eft, n:u8=L{key}::Width)
  dst = word(n)
fragment Work(place dst, place other, syntax a=eft)
  static for a in [ast]
    expand Read(dst)
    expand Read(other,a)
pub fn caller() -> out other:word
  expand Work(out,other)
""", [])
        self.assertEqual(observe(fn)[:2], (1, 2))
        self.check_framed("sourceProgram")

    def test_interpolated_calls_keep_each_forwarded_column(self):
        (self.work / "provider.vive").write_text("""fn get_AC_C_A():word => 7
fn get_BD_D_B():word => 13
fn CA_get():word => 17
fn CB_get():word => 23
pub fragment Make(place o, place p, syntax key, syntax item)
  static for {key} {item} in [A C]
    o = get_{key}{item}_{item}_{key}()?
    p = {item}{key}_get()?
""")
        fn = self.export("""import provider (Make)
fn get_AC_C_A():word => 17
fn get_BD_D_B():word => 113
fn CA_get():word => 117
fn CB_get():word => 123
pub fn caller() -> o p:word
  static for value alt in [B D]
    expand Make(o,p,{value},{alt})
""", [])
        self.assertEqual(observe(fn)[:2], (7, 17))
        self.check_framed("sourceProgram")

    def test_braced_worker_arguments_keep_distinct_column_scopes(self):
        (self.work / "provider.vive").write_text("""type A = u8
type B = u32
pub fragment Make(place before, place inner, place bare, syntax key, syntax head, syntax seed)
  f := {head}(n:word):word => n +% {key}.bit_width
  before = f(word({seed} +% 2))?
  static for {key} in [A]
    inner = {key}.bit_width
    bare = key.bit_width
""")
        fn = self.export("""import provider (Make)
type A = u16
type B = u64
pub fn caller() -> a b c:word
  static for cmd {x} start in [fn B u8(255)]
    expand Make(a,b,c,{x},{cmd},{start})
""", [])
        self.assertEqual(observe(fn), (65, 8, 64))
        self.check_framed("sourceProgram")

    def test_compact_fragment_arguments_use_the_enclosing_roles(self):
        fn = self.export("""type T = u8
fragment Make(place dst, syntax bind, syntax head, syntax T, syntax arrow, syntax value) local f
  f bind head(n:word):word arrow sizeof<T>() +% n
  dst = f(value)?
fragment Forward(place a, place b, place c, syntax cmd, syntax bind, syntax head, syntax T, syntax arrow, syntax value)
  expand Make a bind head T arrow value
  cmd Make b bind head T arrow 3
  expand:= fn(value:word) -> x:word
    expand Make x bind head T arrow value
  c = expand(9)?
pub fn caller() -> a b c:word
  expand Forward(a,b,c,expand,:=,fn,word,=>,21)
""", [])
        self.assertEqual(observe(fn), (29, 11, 17))
        self.check_framed("sourceProgram")

    def test_opened_worker_formal_shadows_a_catalog(self):
        fn = self.export("""codes Tag = A B
record Row repr C Tag:word[3] derive copy forget
signature Whole(x(..):Row) -> result:word
fragment Run(syntax head, syntax extra, place dst)
  f := head => Tag.len *% 10 +% extra
  dst = f(Row([1 2 3]))?
fragment Read(place dst)
  expand Run(fn:Whole, Tag.len, dst)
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
  fn := fn(pair:&word[Tag::*.len], x:word):word => pair.len +% x
  pair:word[2] := ..0
  values := [0 0 0 1]
  dst = fn(&pair, x: values[Tag.len + Tag::A])?
pub fragment Count(place dst)
  guard Size.max.bits == 255
  dst = Tag::*.len
pub fragment CheckAlias()
  item := Box([1 2 3])
  place Tag = item.values
  guard Tag.len == 3 && Tag[1] == 2
pub fragment Worker(place dst)
  length := fn(Tag:word[3]) => Tag.len
  dst = length([1 2 3])?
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
  static expand key in [a b]
    edit rows[0] as n -> Tag_{key}:Tag_{key}?
      Tag_{key} = Tag_{key}(255)
    step_{key}:word := step_{key}(word(Tag_{key} +% 1))?
    dst +%= step_{key}.bump()?
pub fragment Pair syntax item_
  static expand key in [a b]
    item_{key}:word := 123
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
  expand Pair selected_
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
  combine(..)?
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
        self.source.write_text(source.replace("combine(..)?", "place arg(..)"))
        self.assert_rejected(command, "caller.vive:6:13:", "duplicate local 'x'")
        self.source.write_text(source.replace("place arg(..)\n  combine(..)?", "sum = x"))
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
fn length ..read:Bounds -> n:word => read.len
fn scale(len:word):word => len *% 10
fn tail(src:bytes) -> view:bytes@src => src[1..]
pub fragment Measure(place dst)
  edit := "abc"
  read := Row(edit.len)
  pick := fn(..read:Data) -> view:bytes@read.src
    guard read.src.len > 0
    return tail(..read)?
  suffix:bytes@edit := pick(edit)?
  dst = scale(..read)? +% read.len +% length(..)? +% suffix.len
""")
        fn = self.export("""import provider (Measure)
signature Meta len:word
pub fn caller ..read:Meta -> size other:word
  expand Measure(size)
  other = read.len
""", [WORD])
        self.assertEqual(observe(fn, 91)[:2], (38, 91))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_fragment_qualifiers_follow_their_source(self):
        provider = self.work / "provider.vive"
        source = """type Small = u8
fn value(bits:word):word => bits
pub fragment Count(place dst, syntax source)
"""
        provider.write_text(source + "  dst = word(Small.max) +% source.max +% source.inner.bits.bits[0] +% value(..source.inner)?\n")
        fn = self.export("""import provider (Count)
type Small = u16
signature Entry bits:word
signature Meta max:word ..inner:Entry
pub fn caller ..Small:Meta -> result other:word
  own:Small := Small(Small.max)
  get := fn(..Small:Meta) -> n:word
    expand Count(n,Small)
  result = get(11, Small.inner.bits)?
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
  adjust:word := adjust(255)?
  y = Next(255)?
  x = word(Lane +% 1)
  z = adjust
""")
        fn = self.export("""import provider (Compute)
type Lane<T> = u16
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
  p := chosen(..)?
  q := saved(..)?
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
fragment Bind(place loan, place other, syntax g, syntax outer, syntax name=loan) local q missed
  g := fn({outer}:bytes, sub:word):word
    task := fn({name}:bytes) -> current:Pair@{name}&{outer} ! missed:Pair@{outer}&{loan}
      if sub == 1
        bad := pair({outer}, {loan})?
        fail move bad
      return pair({name}, {outer})?
    if try invoke task(loan: {other}, current: q, missed: missed)
      return observe({other}, {outer}, move q)?
    return observe({outer}, {loan}, move missed)?
pub fn caller(pick:word):word
  held := "A"
  loan := "B"
  extra := "C"
  expand Bind(held, extra, saved, loan)
  return saved(loan, pick)?
"""
        fn = self.export(source, [WORD], outputs=1)
        self.assertEqual([observe(fn, i) for i in range(2)], [(6766,), (6665,)])
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("observe({outer}, {loan}", "observe({loan}, {outer}"))
        self.assert_rejected([VIVE, "check", self.source], "different ordered pair")

    def test_defaulted_worker_lenders(self):
        source = """record Job value:word derive copy forget
fragment Bind(place loan, place other, syntax g, syntax outer, syntax name=loan) local q missed
  g := fn({outer}:&Job, pick:word):word
    nested := fn({name}:&Job) -> current:&word@{name}|{loan} ! missed:&word@{outer}
      if pick == 1
        fail &{outer}.value
      if pick == 2
        return &{name}.value
      return &{loan}.value
    let value:word
    if try invoke nested({other}, q, missed)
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
  expand Bind(held, extra, saved, loan)
  return saved(loan, pick)?
"""
        keyword = source.replace("loan", "read")
        shadow = keyword.replace("outer,", "outer=read,").replace("saved, read)", "saved)")
        for program, refusal in ((source, 17), (keyword, 17), (shadow, 23)):
            fn = self.export(program, [WORD], outputs=1)
            self.assertEqual([observe(fn, i) for i in range(3)], [(11,), (refusal,), (23,)])
            self.check_framed("sourceProgram")
            self.source.write_text(program.replace("@{name}|", "@"))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive")

    def test_nested_worker_lenders_follow_their_supplier(self):
        source = """record Job value:word derive copy forget
signature Data(job:&Job)
fragment Bind(place loan, syntax g, syntax mk, syntax inner, syntax via, syntax outer=loan)
  g := fn(..{outer}:Data):word
    middle := mk(..{via}:Data):word
      read := fn(..{inner}:Data) -> cell:&word@loan.job
        return &{outer}.job.value
      last := Job(7)
      q := read(&last)?
      let v:word
      ref.word(v,q)
      drop(q)
      return {loan}.value *% 100 +% v *% 10 +% {via}.job.value
    next := Job(5)
    return middle(&next)?
fragment Relay(place held, syntax g, syntax inner, syntax via=loan)
  expand Bind(held,g,fn,inner,via)
pub fn caller():word
  first := Job(1)
  row := Job(3)
  expand Relay(first,saved,loan)
  return saved(&row)?
"""
        fn = self.export(source, [], outputs=1)
        self.assertEqual(observe(fn), (135,))
        self.check_framed("sourceProgram", "sourceEvaluation")
        self.source.write_text(source.replace("return &{outer}", "return &{inner}"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "must derive")
        capture = source.replace("@loan.job", "@{loan}").replace("&{outer}.job.value", "&{loan}.value")
        self.assertEqual(observe(self.export(capture, [], outputs=1)), (115,))
        self.source.write_text(capture.replace("@{loan}", "@first"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "unknown borrow source")

    def test_supplied_worker_header_binds_opened_fields(self):
        source = """record Job value:word derive copy forget
signature edit: item.value:Job
fragment Make(place dst, syntax apply, syntax key)
  static for slot in [{key}]
    expand apply(dst,fn({slot}):word)
fragment Start(place dst, syntax apply)
  expand Make(dst,apply,item)
fragment Take(place dst, syntax head)
  item := Job(3)
  value := word(2)
  worker := {head}
    value = value +% 1
    return value
  sample := Job(7)
  n := worker(edit sample)?
  dst = n *% 10 +% sample.value
pub fn caller() -> result:word
  expand Start(result,Take)
"""
        fn = self.export(source, [], outputs=1)
        self.assertEqual(observe(fn), (88,))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_quoted_worker_input_keeps_its_field_and_edit_mode(self):
        def check(column, key, call, suffix, role, result, relay=True):
            apply = f"Relay(dst,apply,{key})" if relay else f"apply(dst,fn({key}):word)"
            selection = f"  static for {column} in [decoy]\n    expand {apply}"
            if suffix:
                selection = "  static for {target} in [decoy]\n" + indent(selection, "  ")
            source = f"""record Item value:word derive copy forget
record Pair left:Item right:Item derive copy forget
signature edit: decoy{suffix}.left.value:Pair
signature edit: target{suffix}.right.value:Pair
fragment Relay(place dst,syntax apply,syntax key)
  expand apply(dst,fn({{key}}{suffix}):word)
fragment Select(place dst,syntax apply,syntax `col`)
{selection}
fragment Forward(place dst,syntax name)
  expand Select(dst,Change,{{name}})
fragment Change(place dst,syntax head)
  worker := {{head}}
    value = 9
    return word(0)
  pair := Pair(Item(1),Item(2))
  done := worker(edit pair)?
  dst = pair.left.value *% 10 +% pair.right.value +% done
pub fn caller() -> result:word
  {call}
"""
            self.assertEqual(observe(self.export(source, [], outputs=1)), (result,))
            self.check_framed("sourceProgram")
            self.source.write_text(source.replace(f"signature edit: {role}", f"signature: {role}"))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                                 "assignment requires an edit parameter")

        spellings = (("{col}", "{`col`}"), ("{`col`}", "{col}"),
                     ("{col}", "`col`"), ("{`col`}", "`col`"))
        calls = ("expand Select(result,Change,target)",
                 "expand Select(result,Change,`target`)",
                 "expand Forward(result,`target`)",
                 "static for T in [target]\n    expand Select(result,Change,{T})")
        for (column, key), call, relay in product(spellings, calls, (False, True)):
            check(column, key, call, "", "target", 19, relay)
        for column, key in spellings[:2]:
            call = "static for {T} in [target]\n    expand Select(result,Change,{T})"
            check(column, column, call, "_Tag", "decoy_Tag", 92)
            check(column, key, call, "_Tag", "target_Tag", 19)

    def test_relayed_worker_input_selects_the_original_column(self):
        source = """record Item value:word derive copy forget
record Pair left:Item right:Item derive copy forget
signature: sample.left.value:Pair choice.right.value:Pair
fragment Relay(place dst, syntax apply, syntax key, syntax keyword)
  expand apply(dst,keyword(key):word)
fragment Select(place dst, syntax apply)
  static for choice in [sample]
    expand Relay(dst,apply,choice,fn)
fragment Take(place dst, syntax head)
  worker := {head} => value
  pair := Pair(Item(6),Item(8))
  dst = worker(pair)?
pub fn caller() -> result:word
  expand Select(result,Take)
"""
        fn = self.export(source, [], outputs=1)
        self.assertEqual(observe(fn), (6,))

    def test_worker_lender_needs_its_own_group_member(self):
        source = """signature Data slot:&owner
fragment Bind(syntax g, syntax group, syntax key=loan)
  g := fn(..{group}:Data):word
    inner := fn({key}:word) -> r:&owner@{group}.slot
      return &{group}.slot
    r := inner(3)?
    return r[0]?
pub fn caller():word
  using a := owner.from(5)?
  expand Bind(saved,loan)
  return saved(&a)?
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
  g := fn({name}:Job):word
    inner := fn(..{name}:Data):word
      return {loan}.value.n *% 10000 +% loan.value.n *% 100 +% {name}.value.n
    return inner(Item(23))?
pub fn caller() -> own supplied:word
  held := Job(Item(11))
  next := Job(Item(17))
  expand Bind(held, first)
  expand Bind(held, second, loan)
  return first(next)?, second(next)?
"""
        fn = self.export(source, [], outputs=2)
        self.assertEqual(observe(fn), (112323, 111123))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_selected_worker_labels_keep_list_cells_separate_from_captures(self):
        source = """record Job value:word derive copy forget
signature Data(value:word)
fragment Bind(place dst, place read, place tail, syntax names=[read tail])
  static for a b in names
    worker := fn({a}:Job, ..{b}:Data):word
      return {read}.value *% 1000 +% {tail}.value *% 100 +% {a}.value *% 10 +% {b}.value
    dst = worker(Job(3), 4)?
pub fn caller() -> result:word
  first := Job(1)
  last := Job(2)
  expand Bind(result, first, last)
"""
        for rows in ("names", "[{read} {tail}]"):
            fn = self.export(source.replace("in names", f"in {rows}"), [], outputs=1)
            self.assertEqual(observe(fn), (1234,))
            self.check_framed("sourceProgram", "sourceEvaluation")

    def test_fragment_workers_forward_their_bound_input_groups(self):
        fn = self.export("""record Row value:word derive copy forget
signature S value:word
fn fetch ..`true`:S ..other:S -> total:word => `true`.value +% other.value
fragment Grab(place dst, syntax `true`, syntax `other`)
  guard true
  dst = fetch(..)? +% `other`.value
fragment Plain(place dst, syntax `true`)
  dst = `true`.value
fragment Work(place dst)
  `true` := Row(19)
  f := fn(..`true`:S, ..read:S) -> value:word
    expand Grab(value, `true`, read)
  both := f(7,5)?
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
fragment Sum(place key, syntax label=key)
  f := fn(..{label}:Args):word
    let n:word
    add n key.x {key}
    return n
  return f(3)?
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
fragment Sum(place edit, place move, syntax a=edit, syntax b=move)
  f := fn(..{a}:Args, ..{b}:Args):word
    dst := edit.x
    amount := move.x
    let out:word
    invoke Bump edit dst move amount out ?
    return dst +% out
  return f({edit},{move})?
pub fn caller(seed:word):word
  n := word(3)
  expand Sum(seed,n)
"""
        self.assertEqual(observe(self.export(source, [WORD]), 4)[0], 14)
        self.check_framed("sourceProgram", "sourceEvaluation")
        for first in ("..edit", "edit.x"):
            ranged = source.replace("return dst +% out", f"return Score({first} move.x)?")
            self.assertEqual(observe(self.export(ranged, [WORD]), 4)[0], 7)
            self.check_framed("sourceProgram", "sourceEvaluation")
        self.source.write_text(source.replace("Bump edit dst move amount out ?",
                                              "Bump(edit dst,`move` amount,out)?"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"])

    def test_forwarded_selector_edits_the_rebound_field(self):
        source = """record Row i j k:word derive copy forget
fragment Write(place row, syntax key)
  row.{key} = 9
fragment Pick(place row, syntax item)
  static for item in [j]
    static for {i} in [k]
      expand Write(row,item)
fragment Relay(place row, syntax input)
  expand Pick(row,{input})
pub fn caller() -> first second third:word
  dst := Row(1,2,3)
  expand Relay(dst,i)
  first = dst.i
  second = dst.j
  third = dst.k
"""
        direct = source.replace("expand Write(row,item)", "row.{item} = 9")
        for program in (source, direct):
            self.assertEqual(observe(self.export(program, [])), (1, 9, 3))
            self.check_framed("sourceProgram", "sourceEvaluation")

    def test_only_rebinding_the_default_changes_the_worker_lender(self):
        source = """record Cell value:word derive copy forget
signature Pair lane_i:&Cell lane_j:&Cell
fragment Borrow(place dst, syntax label)
  f := fn(..g:Pair) -> result:&word@g.lane_{label}
    return &g.lane_j.value
  a := Cell(1)
  b := Cell(2)
  r := f(&a,&b)?
  ref.word(dst,r)
  drop(r)
fragment Choose(place dst, syntax key, syntax lender={key})
  static for lender in [j]
    expand Borrow(dst,lender)
pub fn caller() -> value:word
  static for T in [i]
    expand Choose(value,{T})
"""
        for program in (source, source.replace("lane_", "")):
            self.assertEqual(observe(self.export(program, [], outputs=1)), (2,))
            self.check_framed("sourceProgram", "sourceEvaluation")
            self.source.write_text(program.replace("for lender in", "for {key} in"))
            self.assert_rejected([VIVE, "check", self.source], "must derive")

    def test_forwarded_move_label_names_the_inner_worker_input(self):
        fn = self.export("""fragment Digits(place a, place `move`)
  return a *% 10 +% `move`
fragment Pick(place dst, place `move`, syntax key)
  outer := fn({key}:word):word
    inner := fn(`move`:word):word
      expand Digits({`move`},..)
    return inner(9)?
  dst = outer(2)?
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
    dst +%= f(7)?
fragment Wrap(place dst, syntax i) local w d
  w := fn(..First):word
    d := 0
    expand Inside(d,..)
    return d
  dst = w(13)?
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
fragment Relay(syntax i)
  bump(..)?
fragment Apply(place x, place y, place answer)
  f := fn(..Both):word
    static for i in [alt]
      bump(..)?
      expand Relay(i)
    return i
  answer = f(edit x,edit y)?
pub fn caller() -> a b c:word
  a = 7
  b = 5
  expand Apply(a,b,c)
"""
        for inputs in ("place answer", "place answer, syntax i=11"):
            with self.subTest(inputs=inputs):
                fn = self.export(source.replace("place answer", inputs), [])
                self.assertEqual(observe(fn)[:3], (7, 25, 7))
                self.check_framed("sourceEvaluation")


    def test_fragment_worker_forwards_its_authored_names(self):
        source = """fragment Bind(place x, syntax f)
  f := fn(edit x y:word) -> result:word
    x +%= y
    result = x
  y := 2
  inner := f(..)?
pub fn caller() -> a b c:word
  base := 11
  x := 3
  y := 4
  expand Bind(base, g)
  a = g(..)?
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
  out = f(edit arg)?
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
  f := fn(x:word) => next(..)?
  dst = f(7)?
pub fn caller(x:word) -> a b c:word
  expand Compute a
  return a, x, a +% x
""", [WORD])
        self.assertEqual(observe(fn, 50), (8, 50, 58))
        self.check_framed("sourceProgram")

    def test_fragment_call_keeps_its_binding(self):
        source = """fn worker(n:word):word => n +% 17
fragment Choose(place dst, syntax callback)
  left := worker(2)?
  dst = left +% callback(3)?
namespace job
  fn worker(n:word):word => n +% 43
  fn named() -> value:word
    expand Choose(value, job_worker)
pub fn caller(base:word) -> a b c:word
  worker := fn(n:word) => n +% base
  expand Choose(a, worker)
  return a, worker(4)?, job_named()?
"""
        self.assertEqual(observe(self.export(source, [WORD]), 10), (32, 14, 65))
        self.check_framed("sourceProgram")
        self.source.write_text(source.split("\n", 1)[1])
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "defining scope")

    def test_contextual_storage_names_in_indexed_edits(self):
        fn = self.export("""type move = u8
codes read = First=1
record Position max:word
fragment Measure(place dst, n:word)
  read:word[1] := ..0
  edit read[0] as entry?
    entry = n
  using move := Position(1)
  static for slot first in [move.max read::First]
    `take`:word := slot -% word(first)
    static for item in [read[take]]
      dst = item
pub fn caller(n:word) -> result untouched:word
  read:word[1] := [91]
  with:word[1] := ..0
  let value:word
  expand Measure(value,n)
  edit with[0] as entry?
    entry = value
  saved := with[0]
  untouched = read[0]
  result = saved
""", [WORD])
        self.assertEqual(observe(fn, 17)[:2], (17, 91))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_selected_array_and_index_keep_their_own_scopes(self):
        provider = self.work / "provider.vive"
        declaration = """codes Slot = Last=1
pub fragment Select(place dst, syntax other, syntax family=Slot, syntax idx=1)
  data:word[2] := [3,17]
  dst = 0
  static for item in [data[family::Last] other[family::Last] data[idx]]
    static for cell in [item]
      dst +%= cell
"""
        provider.write_text(declaration)
        fn = self.export("""import provider (Select)
codes Slot = Last=0
pub fn caller() -> defaults supplied:word
  let a b:word
  provided:word[2] := [2,7]
  choose := 0
  expand Select(a, provided)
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

    def test_arithmetic_suffix_keeps_the_assemblers_place_scope(self):
        source = """fragment Use(place dst,syntax slot)
  slot = 89
  dst = slot
fragment Relay(place dst,syntax stem,syntax tail,syntax name=stem{tail})
  expand Use(dst,name)
pub fn caller() -> value after:word
  right3 := 29
  static for x in [right]
    expand Relay(value,x,{(1+2)})
  after = right3
"""
        for name in ("stem{tail}", "stem{(1+2)}"):
            self.source.write_text(source.replace("stem{tail}", name))
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                                 "needs an input for 'right3'")
        supplied = source.replace("x,{(1+2)})", "x,{(1+2)},x{(1+2)})")
        self.assertEqual(observe(self.export(supplied, [], outputs=2)), (89, 89))
        worker = source.replace("slot = 89\n  dst = slot",
                                "read := fn({slot}:word) -> out:word\n    return slot\n  dst = read(67)?")
        self.assertEqual(observe(self.export(worker, [], outputs=2)), (67, 29))

    def test_joined_alias_cannot_read_or_assign_a_caller_local(self):
        source = """fragment Access(place dst,syntax field,syntax slot={field}_Offer)
  BODY
fragment Relay(place dst,syntax alt=First,syntax R=alt)
  static for R in [left]
    static for {`R`} in [middle]
      expand Access(dst,R)
pub fn caller() -> seen after:word
  middle_Offer := 11
  right_Offer := 23
  static for `R` in [right]
    expand Relay(seen,{`R`})
  after = right_Offer
"""
        read = "task := fn(x:word) -> result:word\n    return slot\n  dst = task(0)?"
        write = "slot = 99\n  dst = 0"
        for body, result in ((read, (23, 23)), (write, (0, 99))):
            omitted = source.replace("BODY", body)
            self.source.write_text(omitted)
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                                 "needs an input for 'middle_Offer'")
            supplied = omitted.replace("Relay(seen,{`R`})", "Access(seen,right,right_Offer)")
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
fragment Select syntax member syntax row syntax dst
  saved:word := row.{member}
  dst += saved + Signal::{member}
fragment Bits syntax dst
  static Busy := true
  static low := maskof(Role, Busy: Busy)
  dst += low
fragment Project
  static Busy := true
  static flags := maskof(Role, Busy: Busy)
  static for key in [other]
    {key} Signal::{key} flags: flags
static codes Options columns cost:u8 flags:u8=0
  expand Project
pub fn caller() -> direct forwarded bits:word
  guard Options::other.flags == 8 && Options::other.cost == 20
  saved := 42
  a := 0
  b := 0
  static for key in [other]
    p := Pair(key: 1, {key}: 5)
    a += p.key + p.{key} + Signal::key + Signal::{key}
    expand Select(key, p, b)
  expand Bits(saved)
  return a, b, saved
""", [])
        self.assertEqual(observe(fn), (37, 25, 50))
        self.check_framed("sourceProgram")

    def test_declaration_catalog_origins(self):
        (self.work / "book.vive").write_text("""static table Rows
  A 9, B 3
codes Signal = A=11 B=5
pub family Build(name, entries, Signal, defaults=Rows)
  static for i, names in [Rows entries defaults]
    static for key n in names
      static extra := `Signal`::{key} + Signal::{key}
      fn {name}_{i}_{key}():word => n + extra
codes vvlocal_7_1_0 = Stride=100
pub fragment Derive(syntax entries, syntax Signal, syntax defaults=`Rows`)
  static for i, names in [defaults entries]
    static for key n in names
      static for _ step in `vvlocal_7_1_0`
        static value := step * i + n + `Signal`::{key} + Signal::{key}
        {key}_{i}=value
pub fragment Limit(syntax cap, syntax plain)
  static next := cap +% 1
  (Full Alias) b"π(" cap next plain Signal::A
""")
        fn = self.export("""import book (Build, Derive, Limit)
static table Rows
  A 4, B 7
codes Signal = A=1 B=2 C=3
instantiate Build(weight, Rows, Signal)
static codes Derived
  expand Derive(Rows, Signal)
static codes Bounds columns mark:bytes capacity:u16 next:u16 plain:u16 signal:u8
  static top := u8(255)
  expand Limit(top, (0xff))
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

    def test_grouped_static_default(self):
        (self.work / "book.vive").write_text("""codes Sizes = W=3
pub family Measure(part, width=(part + Sizes::W))
  static count := width
  static if width > part
    fn measured():word => count
""")
        fn = self.export("""import book (Measure)
codes Sizes = W=4
instantiate Measure(Sizes::W)
pub fn caller():word => measured()?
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
  a := inside()?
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
        source = """record Pair first second:word
fragment Bump syntax fields
  static expand {field} in fields(..)
    {field} +%= 1
pub fn caller(base:word) -> a b c:word
  first := base
  second := 9
  expand Bump(Pair)
  return first, second, base
"""
        fn = self.export(source, [WORD])
        self.assertEqual(observe(fn, 3), (4, 10, 3))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("fields(..)", "fields"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "select record fields with 'Pair(..)'")
        self.source.write_text(source.replace("fields(..)", "Pair(..)"))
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
  static read := 7
  static if read == 7
    dst = read
  static else
    dst = 0
pub fn caller(n:word) -> dst other:word
  read := n
  expand Read(dst)
  other = read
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
  base := issued(i)?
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
pub fragment Measure(syntax op, place cells, syntax narrow, syntax wide, syntax Shape)
  op cells[0] as n -> {narrow}:Tag, {wide}:Shape?
    yield Tag(n), Shape(n)
""")
        fn = self.export("""import weigh (Measure)
type Tag = u16
pub fn caller() -> small big:word
  xs:array<word,1> := [255]
  expand Measure(edit, xs, left, right, Tag)
  return word(left +% 1), word(right +% 1)
""", [])
        assert observe(fn)[:2] == (0, 256)
        self.check_framed()

    def test_local_function_type_origins(self):
        (self.work / "weigh.vive").write_text("""type Tag = u8
fn bump<T:integer>(x:word):word => word(T(x) +% 1)
pub fragment Measure(place direct, place mixed, place src, syntax Shape) local calc
  calc := fn(x:word):word
    return bump<Tag>(x)? *% 3 +% bump<Shape>(x)?
  direct = bump<Tag>(src)?
  mixed = calc(src)?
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
  static {empty} := ""
  msg := Label::Greeting.message
  guard msg[..4] == "A\0\u{e9}"
  return size()?, msg[4], {empty}.len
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
  return sum_filled()?, sum_empty()?, 0
"""
        assert observe(self.export(source, [])) == (5, 0, 0)

    def test_forwarded_value_cells(self):
        fn = self.export("""family Terms first last
  static for key arg in [left first, right last]
    fn value_{key}(x:word) -> y:word => word(arg)
instantiate Terms((x +% 1), u8.max)
pub fn caller(x:word) -> a b c:word
  return value_left(x)?, value_right(x)?, x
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
    ..=(n - 1) => k)?
  return Items::Item3, result, param_2()? +% acc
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
pub fragment Inspect(syntax source, syntax expected)
  static for Color in [source]
    static tag := nameof(Color, 1)
    static count := Color::*.len
    static literal := `Color`::*.len
    guard count == expected && literal == 2
    guard maskof(Color {tag}) == 2
    static for width in [`Color`::width[1]]
      guard Color::{tag} == 1 && width == 9
pub fragment Extent(syntax sequence)
  static for Color in [items]
    guard `Color`::*.len == 2
  static for Color in [sequence]
    static for size in [`Color`.len]
      guard size == 1 && `Color`::Blue.width == 9
""")
        fn = self.export("""import palette as p
codes Order columns tag:u8<p.Color> bits:u8<p.Color.mask>
  First Blue Red
  Second Red Blue
codes Color = First Last Extra
codes root = Total=8
static for name n in `root`
  fn name():word => n
family Mirror(root, field)
  static codes Counts
    static for key n in root.{field}
      key=n
    static for key n in `root`
      key=n
instantiate Mirror(`p`, `Sizes`)
fragment Verify()
  static for p in [Color]
    guard `p`.Color::*.len == 2
  static cap := u8(5)
  rows:Pair[1] := [.(3, 5)]
  static for entry in [rows[0]]
    guard word(`entry`.large) == `cap`.bits
  totals:word[1] := [Counts::Total]
  static for root in [totals]
    static for _ n in `root`
      static for i in `n`..(n + 1)
        for value in `root`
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
  guard total == Total()?
  guard total == Counts::small + Counts::large
  static w := p.Color::Blue.width
  static blue := nameof(p.Color, 1)
  label := nameof(p.Color, i)
  bits := maskof(p.Color Blue)
  width := total + w + p.Color::width[i]
  size := label.len + p.Color::{blue} + sizeof<Pixels>() + sizeof<Pair>() + p.Color::*.len
  match i as p.Color
    Red => return width, size, bits
    Blue => return width, size, Order::tag[0] + Order::bits[1]
    _ => fail
""", [WORD])
        assert observe(fn, 0) == (21, 10, 2)
        assert observe(fn, 1) == (26, 11, 3)

    def test_family_projected_collections(self):
        (self.work / "palette.vive").write_text("""static table Rows
  Blue 19, Red 31
fragment Seed
  Start 4
pub family Paint(name, T, input=Rows, seed=Seed)
  pub static codes name lookup find_{name}
    columns width:T marker:u16=be"::"
    expand seed
    static for input in [input]
      static for key value in input
        key value
  pub static table Entries_{name} =
    static for key value in input
      (key, value)
""")
        fn = self.export("""import palette (Paint)
static table Rows
  Red 3, Blue 7
fragment Seed
  Start 11
static for name in [Small]
  instantiate Paint(name, u8, Rows, Seed)
instantiate Paint(Large, u16)
namespace
  static codes Order
    static for key value in Entries_Large
      key=value
pub fn caller() -> ours theirs ordinal:word
  guard Order::Red == 31 && Large::Start.marker == 0x3a3a
  a := Small::Start.width + Small::Blue.width
  b := Large::Start.width + Large::Blue.width
  return a, b, find_Small("Red")?
""", [])
        assert observe(fn) == (18, 23, 1)
        self.check_framed("sourceProgram")

        self.source.write_text(self.source.read_text().replace("Rows, Seed", "Rows, MissingSeed"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "palette.vive:8:12: S_SYNTAX: unknown declaration family 'MissingSeed'")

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
  return n, Mode::Fast, find_mode("Fast")?
"""
        assert observe(self.export(source, [])) == (7, 7, 7)
        self.source.write_text(source.replace("in Modes", "in Hidden"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "Hidden")

    def test_exact_input_names_a_distinct_column_before_forwarding(self):
        source = """codes Tag = First=3 i=5 j=6
fragment Use(place dst, syntax a, syntax b)
  dst = word(Tag::{a}) *% 10 +% word(Tag::{b})
fragment Pair(place dst, syntax {`T`})
  static for (T,{`T`}) in [(i,j)]
    expand Use(dst,T,{`T`})
pub fn caller() -> dst:word
  static for {T} in [First]
    expand Pair(dst,{T})
"""
        self.assertEqual(observe(self.export(source, []))[0], 56)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_nested_binder_can_take_its_name_from_the_caller(self):
        source = """type First = u32
fragment Read(place dst, place base, syntax `target`)
  static for (Left,{`target`}) in [(u8,u16)]
    dst = sizeof<Left>() *% 100 +% sizeof<{First}>()
    base = sizeof<First>() *% 100 +% sizeof<{`target`}>()
pub fn caller() -> result fixed second bare:word
  static for K in [First]
    expand Read(result,fixed,K)
  static for {K} in [First]
    expand Read(second,bare,{K})
"""
        self.assertEqual(observe(self.export(source, [], outputs=4)), (102, 402, 102, 402))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_relayed_protected_column_keeps_the_rebound_nominal_type(self):
        source = """domain Active = 1..=31
domain Saved = 1..=31
type Bid_Now = Active
type Bid_Then = Saved
fragment Read(place dst, syntax kind, item:kind, limit:word=word({kind}.max))
  dst = limit +% word(item)
fragment Relay(place dst, place item, syntax label)
  expand Read(dst,Bid_{label},item)
fragment Choose(place dst, place item, syntax {name})
  static for {name} in [Now]
    expand Relay(dst,item,{name})
pub fn caller(item:Active) -> dst:word
  static for {slot} in [Then]
    expand Choose(dst,item,{slot})
"""
        self.assertEqual(observe(self.export(source, [WORD]), 11)[0], 42)
        self.check_framed("sourceProgram", "sourceEvaluation")
        self.source.write_text(source.replace("caller(item:Active)", "caller(item:Saved)"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "expects Bid_Now")

    def test_relaying_a_rebound_name_keeps_the_live_field_and_price(self):
        source = """record Row cost_today:word cost_mid_day:word derive copy forget
codes Bonus = cost_today=11 cost_mid_day=27
fragment Set(place row, syntax cell, price:word=word(Bonus::{cell}))
  row.{cell} = price
fragment Relay(place row, syntax cell)
  expand Set(row,{cell})
fragment Make(place row, syntax name)
  static for {name} in [today]
    expand Relay(row,cost_{name})
pub fn caller():word
  row := Row(6,5)
  hold := &row.cost_mid_day
  static for time in [day]
    expand Make(row,mid_{time})
  return word(hold) +% row.cost_today *% 100 +% row.cost_mid_day
"""
        self.assertEqual(observe(self.export(source, []))[0], 1110)
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("&row.cost_mid_day", "&row.cost_today"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "live read span")

    def test_a_literal_prefix_belongs_to_the_issued_name(self):
        source = """codes Book_Head_Left_Fresh = Price=11
codes Book_Head_Left_Head_Left = Price=27
fragment Read(place dst, syntax book, price:word=word({book}::Price))
  dst = price
fragment Make(place dst, syntax name, syntax earlier={name})
  static for {name} in [Fresh]
    expand Read(dst,Book_{earlier}_{name})
    dst = dst *% 100 +% word(Book_{earlier}_{name}::Price)
fragment Middle(place dst, syntax seed)
  static for {seed} in [Left]
    expand Make(dst,Head_{seed})
fragment Start(place dst)
  static for side in [Narrow]
    expand Middle(dst,Other_{side})
pub fn caller() -> dst:word
  expand Start(dst)
"""
        self.assertEqual(observe(self.export(source, []))[0], 1111)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_joined_name_can_bind_a_column_after_an_earlier_capture(self):
        source = """codes Tag = Head_Left=2 Fresh=5
codes Book_Fresh_Head_Left = Price=7
fragment Read(place dst, syntax current, syntax prior, price:word=word(Book_{current}_{prior}::Price))
  dst = price *% 10 +% word(Tag::{current})
fragment Make(place dst, syntax name, syntax earlier={name})
  static for {name} in [Fresh]
    expand Read(dst,{name},earlier)
fragment Start(place dst)
  static for head in [Head]
    static for side in [Left]
      expand Make(dst,{head}_{side})
pub fn caller() -> dst:word
  expand Start(dst)
"""
        for program in (source, source.replace('for {name} in', 'for name in')):
            self.assertEqual(observe(self.export(program, []))[0], 75)
            self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_whole_selected_layout_keeps_its_width(self):
        fn = self.export("""type First = bytes<u64be>
type First_Tag = bytes<u32be>
type Chosen = bytes<u16le>
fragment Write(place dst, syntax key, syntax earlier)
  static for {key} in [Chosen]
    dst.{earlier}[@4] = 513
    dst.{key}[@0] = 513
fragment Ask(place dst, syntax book)
  static for {book} in [First]
    expand Write(dst, {book}_Tag, {book}_Tag)
pub fn caller(edit dst:mutbytes):word
  expand Ask(dst, First)
  return 7
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 8)(*range(8))
        self.assertEqual(observe(fn, data, len(data)), (7,))
        self.assertEqual(list(data), [1, 2, 2, 3, 0, 0, 2, 1])

    def test_supplied_column_does_not_capture_a_nested_header(self):
        source = """fragment Read(place dst, syntax K=u32)
  static for K in [u8]
    static for {K} in [u16]
      dst = sizeof<{K}>()
pub fn caller() -> implicit given:word
  expand Read(implicit)
  expand Read(given,u32)
"""
        self.assertEqual(observe(self.export(source, [], outputs=2)), (2, 2))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_nested_static_rows(self):
        fn = self.export("""static codes Level
  static for n in [3]
    static for {n} in ..{n}
      Item{n}={n}
    static for value in [n]
      Count=value
family Reads Count
  static for member in Level
    fn score_{member}():word => Count
instantiate Reads 7
pub fn caller() -> item count score:word
  return Level::Item2, Level::Count, score_Count()?
""", [])
        assert observe(fn) == (2, 3, 7)

    def test_nested_bare_column_preserves_supplied_outer_hole(self):
        source = """fragment Widths(place dst, place fixed, syntax `Lane`=u32, syntax loop=for)
  static loop {Lane} in [u8]
    static loop Lane in [u16]
      dst = sizeof<{Lane}>() *% 100 +% sizeof<Lane>()
      fixed = sizeof<u32>()
    dst +%= sizeof<{Lane}>() *% 1000
pub fn caller() -> result first:word
  expand Widths(result,first)
"""
        self.assertEqual(observe(self.export(source, [], outputs=2)), (1102, 4))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_nested_argument_selection_shadows_the_outer_column(self):
        source = """fn pair(x y:word):word => x *% 10 +% y
fn next(item:word):word => item +% 1
fragment Read(place dst, place first, place last)
  dst = pair(static for item in [first last] =>
    pair(static for item in [item last] => next(..)?)?)?
pub fn caller():word
  `true` := 4
  high := 7
  let dst:word
  expand Read(dst, `true`, high)
  return dst +% next(static for item in [`true`] => next(..)?)?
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
  static {n} := 9
  static n := 3
  static for n in ..n
    acc +%= (
  n)
  value := pair(static for n in 1..n =>
    n)? +% n
  return acc, value, {n}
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
    static for amount in [in]
      static for _ amount amount Entries
        static value := 5
        plus edit sum {amount} ?
    static for value amount in [6 in]
      inner +%= pair(static for _ amount amount Entries => pass(static for value in [7] => amount)?)?
    static for label in Key
      sum +%= Key::{label}
  return sum, inner, pair(static for _ amount in Entries => amount)?
"""
        assert observe(self.export(source, [WORD]), 9) == (22, 94, 94)
        inline = source.replace(" Entries", " [First value, Second 4]")
        assert observe(self.export(inline, [WORD]), 9) == (16, 64, 94)

    def test_helper_defaults_keep_their_scope_in_a_callers_loop(self):
        (self.work / "provider.vive").write_text("""codes Left = Width=1
fn pick(slot:word):word => slot
pub fragment Read(place dst, syntax items, syntax book=Left, n:u8={book}::Width, syntax slot=items[{book}::Width])
  dst +%= word(n) +% pick(..)?
pub fragment Count(place dst, xs:word[Left::Width])
  dst +%= Left::Width +% xs[0]
pub fragment Head(place dst, syntax root=L, n:u8={root}eft::Width)
  dst +%= word(n)
pub fragment Plain(place dst, syntax slot)
  dst +%= pick(..)?
pub fragment Steps(place dst, syntax op)
  op for n in [7]
    dst +%= n
""")
        fn = self.export("""import provider (Read, Count, Head, Plain, Steps)
codes Right = Width=2
fragment Select(place dst, place other, syntax values, syntax key=Left)
  static for key in [Right]
    expand Read(dst, values)
    expand Read(other, values, key)
    expand Count(dst, [4])
    expand Head(dst)
    expand Head(other, L)
  static for key in [values[0]]
    expand Plain(other, key)
  static for key in ..1
    expand Read(dst, values)
family Worker name
  fn name():word
    xs := [2,5,9]
    acc := 0
    static for `Left` in [Right]
      expand Read(acc, xs)
      expand Read(acc, xs, {Left})
    return acc
instantiate Worker test
pub fn caller() -> lexical selected worker:word
  values := [3,7,11]
  a := 0
  b := 0
  expand Select(a, b, values)
  static for keyword in [static]
    expand Steps(a, keyword)
  return a, b, test()?
""", [])
        self.assertEqual(observe(fn), (29, 18, 17))
        self.check_framed("sourceProgram")

    def test_fragment_holes_only_select_supplied_columns(self):
        provider = self.work / "provider.vive"
        helper = """codes Rates = One=11 A_One=13 A_Two=19
fragment Pick(place dst,syntax key,n:word=word(Rates::{key}))
  dst = n
"""
        outer = """pub fragment Read(place dst,syntax x,syntax T=Two)
  expand Pick(dst,{x}_{T})
"""
        caller = """import provider (Read)
pub fn caller() -> dst:word
  static for (X,T) in [(A,One)]
    expand Read(dst,X)
"""
        provider.write_text(helper + outer)
        self.assertEqual(observe(self.export(caller, []))[0], 19)
        self.assertEqual(observe(self.export(caller.replace("dst,X)", "dst,X,T)"), []))[0], 13)
        requested = outer.replace("syntax T=Two", "syntax other={T}")
        provider.write_text(helper + requested.replace("{x}_{T}", "{x}_{other}"))
        self.assertEqual(observe(self.export(caller, []))[0], 13)
        self.source.write_text(caller)
        unfilled = outer.replace("syntax T=Two", "syntax other=T")
        for body in (requested, unfilled, unfilled.replace("{x}_{T}", "{T}")):
            provider.write_text(helper + body)
            self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "{T}")

        provider.write_text(helper + """pub fragment Read(place dst,syntax T=First)
  static for (T,`T`) in [(One,Two)]
    expand Pick(dst,A_{`T`})
""")
        caller = """import provider (Read)
pub fn caller() -> dst:word
  static for {`T`} in [Other]
    expand Read(dst)
"""
        self.assertEqual(observe(self.export(caller, []))[0], 19)
        self.assertEqual(observe(self.export(caller.replace("Read(dst)", "Read(dst,Other)"), []))[0], 19)

        provider.write_text(helper + """pub fragment Read(place dst,syntax {`T`}=One)
  static for {`T`} in [Two]
    expand Pick(dst,A_{T})
pub fragment Local(place dst,syntax op)
  op for slot in [Two]
    dst = word(Rates::A_{slot})
""")
        caller = """import provider (Read,Local)
fragment Wrap(place dst)
  static for {T} in [One]
    expand Read(dst,T)
family Make name
  pub fn name() -> nested direct suffix:word
    expand Wrap(nested)
    static for {T} in [One]
      expand Read(direct,T)
    static for op slot in [static One]
      expand Local(suffix,op)
instantiate Make caller
"""
        self.assertEqual(observe(self.export(caller, [])), (13, 13, 19))

    def test_forwarded_role_prefers_an_exact_column(self):
        fn = self.export("""fn pass(x0:word):word => x0
pub fn caller() -> plain via quoted:word
  left := 7
  right := 11
  static for x0 in [left]
    static for `x0` in [right]
      plain = pass(x0)?
      via = pass(..)?
      quoted = pass(`x0`)?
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

    def test_a_list_keeps_its_supplier_under_a_rebound_column(self):
        source = """type Local = u32
fragment Visit(place dst,syntax rows)
  static for {Local} in [u64]
    static for ty in rows
      dst = ty.bit_width
fragment Work(place dst,syntax T=Local,syntax rows=[{T}],syntax dot=.)
  static for T in [u16]
    expand Visit(..)
pub fn caller() -> a b c d literal selected:word
  expand Work(a)
  static for Local in [u8]
    expand Work(b,Local)
    expand Work(d,{Local},[{Local}])
  expand Work(c,Local,[Local])
  static for {`Local`} in [u8]
    expand Work(literal,`Local`)
    expand Work(selected,{`Local`})
"""
        for args in ("dst,rows", "..", "{dot}{dot}"):
            with self.subTest(args=args):
                fn = self.export(source.replace("Visit(..)", f"Visit({args})"), [], outputs=6)
                self.assertEqual(observe(fn), (32, 8, 32, 8, 32, 8))
                self.check_framed("sourceProgram")

    def test_a_quoted_name_keeps_its_selected_suffix_in_a_forwarded_list(self):
        source = """record Row A_left_end:word[2] A_right_end:word[2] derive copy forget
fragment Relay(place row, syntax keys)
  static for {Side} in [right]
    static for pick in keys
      row.{pick}[0] = 7
fragment Give(place row, syntax stem=`A`, syntax keys=[{stem}_{Side}_end])
  static for {Side} in [left]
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

    def test_a_body_tuple_cannot_replace_prior_operand_components(self):
        fn = self.export("""codes Fees = left=41 right=42 Xleft=11 Xright=13
fragment Add(place dst,syntax price)
  dst = dst +% word({price})
fragment Write(place dst,syntax {Which},syntax price,y:word,syntax rows=[{y}],syntax extra=Fees::X{Which})
  static for {Which} y in [left 3]
    static for value in rows
      dst = word({price}) +% value
      expand Add(..)
      expand Add(dst,extra)
fragment Wrap(place dst,syntax path)
  expand Write(dst,path,Fees::{path},9)
pub fn caller() -> dst:word
  expand Wrap(dst,right)
""", [], outputs=1)
        self.assertEqual(observe(fn), (106,))
        self.check_framed("sourceProgram")

    def test_a_private_column_keeps_the_same_label_in_a_joined_layout(self):
        source = """codes Width = first=2 second=4 third=8
type Cell_first = bytes<u16be>
type Cell_second = bytes<u32be>
type Cell_third = bytes<u64be>
fragment Store(place data,place dst,syntax T)
  static for `T` in [second]
    static for T in [third]
      data.Cell_{`T`}[0] = 513
      dst = word(Width::{`T`})
pub fn caller(edit data:mutbytes) -> dst:word
  static for OUTER in [first]
    expand Store(data,dst,`T`)
"""
        for outer, written in (("{T}", [0, 0, 2, 1]), ("{`T`}", [2, 1])):
            fn = self.export(source.replace("OUTER", outer), [BYTE, c.c_size_t], outputs=1)
            data = (c.c_uint8 * 8)(*range(8))
            self.assertEqual(observe(fn, data, len(data)), (len(written),))
            self.assertEqual(list(data), written + list(range(len(written), 8)))

    def test_a_callers_quote_does_not_change_the_issuers_layout(self):
        pair = "(Cell,`Cell`) in [(Small,Wide)]"
        for slot, binder, operand, caller, written in (
            ("Cell", "{`Cell`} in [Wide]", "`Cell`", "`Cell`", [1, 2]),
            ("Cell", pair, "`Cell`", "{`Cell`}", [0] * 6 + [2, 1]),
            ("`Cell`", pair, "Cell", "{Cell}", [1, 2, 0, 0]),
        ):
            fn = self.export(f"""type Cell = bytes<u16le>
type Small = bytes<u32le>
type Wide = bytes<u64be>
fragment Write(place data,syntax layout)
  data.{{layout}}[0] = 513
fragment Store(place data,syntax {slot})
  static for {binder}
    expand Write(data,{operand})
pub fn caller(edit data:mutbytes):word
  static for {caller} in [Other]
    expand Store(data,{caller})
  return 0
""", [BYTE, c.c_size_t], outputs=1)
            data = (c.c_uint8 * 8)(*range(8))
            self.assertEqual(observe(fn, data, len(data)), (0,))
            self.assertEqual(list(data), written + list(range(len(written), 8)))

    def test_relay_keeps_a_literal_layout_and_its_quoted_column_distinct(self):
        fn = self.export("""type Cell = bytes<u32be>
type Narrow = bytes<u16le>
type Other = bytes<u32le>
fragment Write(place data,syntax layout,i:word)
  static for {Cell} in [Other]
    data.{layout}[@i] = 513
fragment Choose(place data,syntax {Name})
  static for {Name} in [Narrow]
    expand Write(data,Cell,0)
    expand Write(data,{Cell},4)
pub fn caller(edit src:mutbytes):word
  expand Choose(src,`Cell`)
  return 7
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 8)(*range(8))
        self.assertEqual(observe(fn, data, len(data)), (7,))
        self.assertEqual(list(data), [0, 0, 2, 1, 1, 2, 6, 7])

    def test_an_open_layout_keeps_its_first_matching_column(self):
        for first, column, layout, call in (("{Left}", "{key}", "{`key`}", "Write"),
                                            ("{Left}", "{`key`}", "{key}", "Write"),
                                            ("{Left}", "{key}", "`key`", "Relay"),
                                            ("{first}", "{key}", "{`key`}", "Write")):
            fn = self.export(f"""bytefields Left 3 tag:u8@0
bytefields Middle 3 tag:u8@1
bytefields Right 3 tag:u8@2
fragment Write(place data,syntax `key`,syntax first=Left)
  static for {first} in [Right]
    static for {column} in [Middle]
      bytes.write data {layout}.tag 77 ?
      bytes.write data {column}.tag 33 ?
fragment Relay(place data,syntax name)
  expand Write(data,{{name}})
pub fn caller(edit src:mutbytes):word
  expand {call}(src,{{Left}})
  return 7
""", [BYTE, c.c_size_t], outputs=1)
            data = (c.c_uint8 * 3)(5, 11, 17)
            self.assertEqual(observe(fn, data, len(data)), (7,))
            self.assertEqual(list(data), [5, 33, 77])
            self.check_framed("sourceProgram")

    def test_forwarding_a_byte_view_keeps_the_supplied_layout(self):
        fn = self.export("""type Short_BE = bytes<u16be>
type Wide_BE = bytes<u24be>
type Short_LE = bytes<u16le>
type Wide_LE = bytes<u24le>
fragment Set(place dst,syntax saved)
  static for {Order} in [BE]
    saved[@0] = 42
    dst = saved.stride
fragment Relay(place dst,syntax saved)
  static for ({Width},{Order}) in [(Wide,LE)]
    expand Set(..)
pub fn caller(edit src:mutbytes) -> out:word
  static for Width in [Short]
    expand Relay(out,src.{Width}_{Order})
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 3)(1, 2, 3)
        self.assertEqual(observe(fn, data, len(data)), (2,))
        self.assertEqual(list(data), [42, 0, 3])
        self.check_framed("sourceProgram")

    def test_rebinding_a_default_selects_only_its_forwarded_component(self):
        fn = self.export("""type Small = bytes<u16le>
type Wide = bytes<u24be>
fragment Set(syntax first,syntax next,place dst)
  {first}[@0] = 42
  {next}[@2] = 43
  dst = {next}.stride
fragment Relay(place x,syntax {mid},place dst,syntax {via}={mid})
  static for {via} in [Wide]
    expand Set(x.{mid},x.{via},dst)
pub fn caller(edit src:mutbytes) -> out:word
  static for {K} in [Small]
    expand Relay(src,{K},out)
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
        self.assertFalse(fn(data, 4, c.byref(WORD())))
        self.assertEqual(list(data), [42, 0, 3, 4, 5])
        self.assertEqual(observe(fn, data, 5), (3,))
        self.assertEqual(list(data), [42, 0, 0, 0, 43])
        self.check_framed("sourceProgram")

    def test_a_shadowed_column_cannot_change_a_default_lender(self):
        self.source.write_text("""signature Pair first:&owner second:&owner
fragment Borrow(syntax F=first,syntax rows=[F])
  static for F in [second]
    static for source in rows
      readOne := fn(..g:Pair):&owner@g.second
        return &g.{source}
pub fn caller():word
  expand Borrow()
  return 0
""")
        self.assert_rejected([VIVE, "check", self.source], "must derive")

    def test_forwarded_holes_in_nested_defaults(self):
        independent = """codes First = Fee=3
codes Second = Fee=7
codes Third = Fee=11
fragment Read(place dst,syntax book,n:word=book::Fee)
  dst = n
fragment Select(place a,place b,place c,syntax T=First,syntax U=First,syntax `true`=First)
  static for T in [Second]
    static for {T} in [Third]
      expand Read(a,U)
      expand Read(b,{U})
  static for P in [Second]
    static for {P} in [Third]
      expand Read(c,{P})
  static for {true} in [Second]
    c +%= `true`::Fee
pub fn caller() -> a b c:word
  expand Select(a,b,c)
"""
        bound = independent.replace("Read(a,U)", "Read(a,T)").replace("Read(b,{U})", "Read(b,{T})")
        for program, expected in ((independent, (3, 3, 14)), (bound, (7, 11, 14))):
            self.assertEqual(observe(self.export(program, [])), expected)
            self.check_framed("sourceProgram")

    def test_qualified_members_keep_their_row_through_calls(self):
        fn = self.export("""codes K = x=3 y=7 z=11
fragment Read(place dst,syntax key,n:word=key)
  dst = n
fragment Add(place dst,syntax key,n:word=K::{key})
  dst +%= n
fragment Choose(place dst,syntax {T})
  static for {T} in [z]
    expand Read(dst,K::{T})
family Make name T=x
  fn name():word
    dst := 0
    static for T in [y]
      expand Read(dst,K::{T})
      expand Add(dst,T)
    return dst
instantiate Make chosen x
static table Names
  x
static for {T} in Names
  fn selected():word
    dst := 0
    static for {T} in [y]
      expand Read(dst,K::{T})
    return dst
pub fn caller() -> fromWorker fromFragment fromTable:word
  fromWorker = chosen()?
  expand Choose(fromFragment,x)
  fromTable = selected()?
""", [])
        self.assertEqual(observe(fn), (14, 11, 7))
        self.check_framed("sourceProgram")

    def test_role_range_keeps_a_selected_hole(self):
        fn = self.export("""fn read(src:word):word => src
fragment Read(place dst, syntax src)
  dst +%= read(..)?
fragment Keep(place dst, syntax {value})
  dst = {value}
fragment Select(place a, place b, place c, place T, syntax one, syntax two, syntax data)
  static for T in [one]
    static for {T} in [two]
      expand Keep(a,T)
      expand Read(b,{T})
      expand Read(c,data[{T}])
  static for {last} in [one]
    expand Read(b,{last})
pub fn caller() -> first second picked:word
  values:word[3] := [3 7 11]
  idx := 0
  low := 1
  high := 2
  x := 0
  y := 0
  z := 0
  expand Select(x,y,z,idx,low,high,values)
  return x,y,z
""", [])
        self.assertEqual(observe(fn), (1, 3, 11))
        self.check_framed("sourceProgram")

    def test_nested_selected_commands_keep_fragment_names(self):
        fn = self.export("""fn f_3_7_5():word => 375
fragment Store(place dst, syntax call)
  dst +%= call
fragment Pass(place dst, syntax selected, syntax outer, syntax command, syntax decl)
  decl saved:word
  saved = 4
  command `n` := 5
  expand Store(dst, f_{outer}_{selected}_{n}())
  dst +%= saved
fragment Pick(place dst, syntax op, syntax step, syntax sep, syntax cell={n})
  static if false
    later step skipped sep [9]
      dst = skipped
  op step (decl,
           n) sep [(let,7)]
    op step later sep [static]
      later step m sep [2]
        expand Pass(dst, n, cell, later, decl)
        dst +%= n +% m
pub fn caller():word
  x := 0
  saved := 2
  static for n in [3]
    static expand a b c in [static expand in, static expand in]
      expand Pick(x,a,b,c)
  return x *% 10 +% saved
""", [])
        self.assertEqual(observe(fn)[0], 7762)
        self.check_framed("sourceProgram")

    def test_shared_constant_survives_an_earlier_private_binding(self):
        fn = self.export("""fragment Set(syntax m)
  static n := 7
  static m := n+1
fragment Wrap(place dst) local copy
  expand Set(copy)
  dst = copy
pub fn caller() -> shared nested:word
  static n := 2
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

    def test_selected_private_roots_can_share_a_completed_spelling(self):
        fn = self.export("""fragment Add(place dst, syntax outer, syntax inner)
  dst +%= outer *% 10 +% inner
fragment Pick(place dst, syntax loop, syntax decl, syntax sep, syntax key, syntax digit)
  loop fresh_{key} sep 3..5
    loop fresh_1 sep 1..3
      expand Add(dst,fresh_{key},fresh_1)
  decl slot_{digit}:word
  slot_{digit} = 4
  decl slot_1:word
  slot_1 = 6
  dst = dst *% 100 +% slot_{digit} *% 10 +% slot_1
pub fn caller():word
  x := 0
  static expand a b c k in [for let in 1]
    expand Pick(x,a,b,c,k,1)
  return x
""", [])
        self.assertEqual(observe(fn)[0], 14646)
        self.check_framed("sourceProgram")

    def test_loop_keywords_and_private_places_can_share_a_prefix(self):
        fn = self.export("""fragment Pick(place dst)
  static for intro step tail decl in [tatic or n let]
    decl i{tail}:word
    i{tail} = 3
    s{intro} f{step} s, f i i{tail} [4 6, 7 8]
      dst +%= s +% f *% 10 +% i
    dst +%= i{tail}
pub fn caller():word
  i := 9
  x := 0
  expand Pick(x)
  return x *% 10 +% i
""", [])
        self.assertEqual(observe(fn)[0], 1289)
        self.check_framed("sourceProgram")

    def test_selected_input_named_in_keeps_the_loop_column_private(self):
        fn = self.export("""fragment Sum(place dst, syntax {in}, syntax operand)
  {in} for k in [7]
    dst +%= k +% operand
pub fn caller():word
  k := 9
  x := 0
  static expand op in [static]
    expand Sum(x, op, k)
  return x *% 10 +% k
""", [])
        self.assertEqual(observe(fn)[0], 169)
        self.check_framed("sourceProgram")

    def test_selected_range_headers_keep_generated_locals(self):
        fn = self.export("""fn f_5_1():word => 1
fn f_5_2():word => 2
fragment Add(place dst, syntax role, syntax index)
  dst +%= role +% index
fragment Walk(place dst, syntax decl, syntax cmd, syntax head, syntax sep, syntax key, syntax idx)
  static p := 5
  cmd head i sep 1..3
    decl saved_{key}:word
    saved_{key} = f_{p}_{i}()
    head j_{idx} sep ..4 where j_{idx} > 1
      expand Add(dst, saved_{key}, j_{idx})
pub fn caller():word
  saved_4 := 8
  j_1 := 3
  x := 0
  static expand a b c d n in [let static for in 4, let static for in 5]
    expand Walk(x,a,b,c,d,n,1)
  return x *% 100 +% saved_4 *% 10 +% j_1

""", [])
        self.assertEqual(observe(fn)[0], 3283)
        self.check_framed("sourceProgram")

    def test_completed_default_name_keeps_its_suffix_in_an_unrelated_row(self):
        fn = self.export("""codes Left = Width=1
codes Lslotft = Width=45
fragment Read(place dst, syntax n={n}, syntax slot=slot, syntax k=n{slot}ft)
  dst = {k}::Width
pub fn caller() -> direct unrelated selected:word
  static for n slot in [L e]
    expand Read(direct)
    static for other in [Left]
      expand Read(unrelated)
    static for Lslotft in [Left]
      expand Read(selected)
""", [])
        self.assertEqual(observe(fn), (45, 45, 1))
        self.check_framed("sourceProgram")

    def test_helper_defaults_keep_supplied_columns_and_follow_unfilled_holes(self):
        (self.work / "provider.vive").write_text("""type T = u32
type Wide = u16
fragment Assign(place out, syntax key, value:word=word({key}.max))
  out = value
pub fragment Outer(place dst, syntax T=u8)
  static for (T,`other`) in [(Wide,u8)]
    static for {`T`} in [u8]
      expand Assign(dst,T)
pub fragment Inner(place dst, syntax {`T`}=u8)
  static for {`T`} in [u8]
    static for (`other`,{T}) in [(u8,u8)]
      expand Assign(dst,T)
pub fragment Pick(place dst, syntax op, syntax loop, syntax sep, syntax slot, syntax value={n})
  op loop n sep [7]
    op loop slot sep [5]
      dst +%= {value}
pub fragment Quoted(place dst, syntax T)
  static for (T,`other`) in [(Wide,u8)]
    static for (`T`,{other}) in [(Wide,u8)]
      expand Assign(dst,`T`)
type Other_Other = u8
type Right_Right = u16
pub fragment Suffix(place dst, syntax S)
  static for (first,`S`) in [(Left,Right)]
    expand Assign(dst,{S}_{S})
""")
        fn = self.export("""import provider (Outer, Inner, Pick, Quoted, Suffix)
type Other_Other = u32
pub fn caller() -> outer inner picked:word
  static for T in [Wide]
    expand Outer(outer,{T})
  static for T in [T]
    expand Inner(inner,`T`)
  picked = 0
  static expand a b c in [static for in]
    static for `n` in [n]
      expand Pick(picked,a,b,c,`n`)
    expand Pick(picked,a,b,c,`n`,{n})
  quoted := 0
  static for other in [1]
    expand Quoted(quoted,`T`)
  picked +%= quoted
  static for `S` in [Other]
    expand Suffix(quoted,{`S`})
  picked +%= quoted
""", [])
        self.assertEqual(observe(fn), (65535, 4294967295, 10 + 65535 + 4294967295))
        self.check_framed("sourceProgram")

    def test_nested_headers_keep_selected_roles_distinct(self):
        fn = self.export("""fragment Give(place dst, syntax key, x:word=word({key}.max))
  dst = x
fragment Ordinal(place dst, syntax T)
  static for index, T in [u16]
    expand Give(dst,T)
fragment Pair(place dst, syntax T)
  static for (T,`other`) in [(u32,u8)]
    expand Give(dst,{`T`})
fragment Nested(place dst, syntax {T})
  static for op in [static]
    op for T in [u16]
      op for {T} in [u8]
        op for (`T`,{`other`}) in [(u8,u8)]
          expand Give(dst,T)
fragment Collision(place dst, syntax `T`)
  static for op in [static]
    op for `T` in [u8]
      op for (first,{T},{`other`}) in [(u16,u32,u8)]
        expand Give(dst,{T})
pub fn caller() -> ordinal pair nested clash:word
  static for `T` in [u8]
    expand Ordinal(ordinal,T)
    expand Pair(pair,`T`)
    expand Collision(clash,T)
  expand Nested(nested,`T`)
""", [], outputs=4)
        self.assertEqual(observe(fn), (65535, 4294967295, 65535, 4294967295))
        self.check_framed("sourceProgram")

    def test_selected_loop_preserves_given_and_unfilled_roles_through_helpers(self):
        fn = self.export("""type key = u32
fragment Give(place dst, syntax item, x:word=word({item}.max))
  dst = x
fragment Relay(place dst, syntax key)
  expand Give(dst,key)
fragment Read(place given, place inner, syntax op, syntax loop, syntax sep, syntax `key`)
  op loop key sep [u8]
    expand Relay(given,`key`)
    expand Relay(inner,{key})
fragment Narrow(place dst, place literal, syntax op, syntax loop, syntax sep, syntax {`key`})
  op loop key sep [u8]
    literal = word(`key`.max)
    expand Relay(dst,{key})
fragment Wrap(place dst,place literal)
  static expand a b c in [static for in]
    expand Narrow(dst,literal,a,b,c,u16)
fragment Both(place given, place inner)
  static for key in [u16]
    static expand a b c in [static for in]
      expand Read(given,inner,a,b,c,key)
fragment Exact(place dst, syntax key)
  static for key in [u8]
    expand Give(dst,key)
pub fn caller() -> given inner narrow literal near:word
  expand Both(given,inner)
  static for key in [u16]
    expand Wrap(narrow,literal)
  static for `key` in [u16]
    expand Exact(near,key)
""", [], outputs=5)
        self.assertEqual(observe(fn), (65535, 255, 255, 4294967295, 255))
        self.check_framed("sourceProgram")

    def test_selected_names_keep_literal_members_and_suffixes(self):
        fn = self.export("""codes Rates = kX=13 XX=29
fn f_X():word => 2
fn f_Xk():word => 5
fn f_XX():word => 3
fragment Pick(place code,place call,syntax op)
  op for k in [X]
    code = word(Rates::k{k})
    call = f_{k}k()? +% f_`k`()?
pub fn caller() -> a b:word
  static for op in [static]
    expand Pick(a,b,op)
""", [], outputs=2)
        self.assertEqual(observe(fn), (13, 7))
        self.check_framed("sourceProgram")

    def test_selected_keywords_precede_binders(self):
        fn = self.export("""fn pass(n:word):word => n
pub fn caller() -> a b:word
  static for select choose in [static for]
    select choose choose in [4]
      a = choose
    b = pass(select choose select in [6] => select)?
""", [])
        assert observe(fn)[:2] == (4, 6)
        self.check_framed("sourceProgram")

    def test_table_cells_in_templates(self):
        fn = self.export("""fn pair(x y:word) -> out:word => x *% 10 +% y
family Maker item
  fn generated() -> out:word => pair(static for amount in [item, 4] => amount)?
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
  return prior, sum, generated()?
""", [WORD])
        assert observe(fn, 0) == (11, 18, 54)
        assert observe(fn, 1) == (13, 20, 54)

    def test_mixed_template_input(self):
        (self.work / "family.vive").write_text("""pub family Named name fields
  arithmetic wrapping
  signature {name}Inputs fields
  fn name(..{name}Inputs):word

pub fragment Apply syntax worker syntax inputs
  return worker inputs?
""")
        source = """import family (Named, Apply)
places: word

instantiate Named offset (base:word, delta:u8)
  return base + word(delta)

fn shifted(base):word
  expand Apply offset (base, u8(7))

pub fn caller x -> low high original
  first := shifted(x)?
  next := offset(first, u8(1))?
  return first next x
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 12) == (19, 20, 12)
        last = 2**64 - 1
        assert observe(fn, last) == (6, 7, last)
        self.check_framed("sourceProgram")
        site = self.work / "invalid.vive"
        for original, broken, location in [
            ("(base:word, delta:u8)", "(base:word,, delta:u8)", "4:37"),
            ("(base:word, delta:u8)", "(base:word, delta:u8,)", "4:47"),
            ("(base, u8(7))", "(base, u8(7])", "8:30"),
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
  expand worker(score, .., step(..)?)
    ..body
fn step(edit n:word) -> value:word
  n += 1
  guard n != 3
  return n

family Invoker(name, scale, worker, use)
  pub fn name(val n:word) -> state result good:word
    let sum:word
    on fail goto failed
    use Apply(worker, sum, .., n, step(edit n)?, n)
      n += 1
    return n, sum, 1
    failed:
    return n, 0, 0

static for name scale in [(caller,100)]
  instantiate Invoker .. Combine expand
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
  bump(edit out)?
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
    Read: exchange(edit data, input +% 1)? != 0)
pub fn caller(edit data:mutbytes, Read:word) -> selected latched seen:word
  mask := maskof(Signal, Read: exchange(edit data, Read)? != 0, /* ( */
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
  lo = offset_start(x)?
  hi = offset_end(x)?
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
  select := select(x)?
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
  low = first_offset(x)?
  high = second_offset(x)?
  original = x
""", [WORD])
        assert observe(fn, 7) == (5, 12, 7)

    def test_static_relations(self):
        fn = self.export("""codes Op = compare_lt compare_le
codes Relation = LessEqual Less
fn relation_lt():word => Relation::Less
fn relation_le():word => Relation::LessEqual
fragment Match(tag, code, syntax read, expected, check) local value
  if tag == code
    value := read()?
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
      v := score_{name}(42)?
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
  n := narrow(cell)?
  drop cell
  bump(edit x)?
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
    extra := initial()?
    return temp +% extra
  pub fn offset():word => 9
""")
        fn = self.export("""import firm (Echo, Pick)
type T = u16
instantiate Pick
pub fn own:Echo => value
pub fn caller(x:word) -> copied direct offset:word
  return pick<word>(x)?, own<word>(x +% 1)?, offset()?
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
  dst = pick()?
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
  return both()? *% 100 +% nested, picked()?, inner()?
""", [])
        self.assertEqual(observe(fn), (3737, 4, 5))
        self.check_framed("sourceProgram")

    def test_lexical_arithmetic(self):
        (self.work / "family.vive").write_text("""static for (policy, mode) in [(arithmetic,checked), (arithmetic,wrapping)]
  policy mode
  pub fn dec_{mode}(x:word):word => x - 1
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
  a := wrap_dec(x)?
  guard dec_wrapping(x)? == a
  b := 42
  if select_check == 1
    b = check_dec(x)?
  if select_check == 2
    b = switched(x)?
  if select_check == 3
    b = dec_checked(x)?
  if select_check == 4
    b = selected(x)?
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
  z := reverse(i)?
  return x y z
""", [WORD])
        for i, value in enumerate((3, 5, 7, 9, 11, 14, 15)):
            assert observe(fn, i) == ((3 * i - 4) % 2**64, value, 8 - i)
        for i in (7, 8, 2**64 - 1):
            assert not fn(i, *(c.byref(WORD()) for _ in range(3)))

    def test_quoted_default_keeps_its_layout_across_a_body_column(self):
        fn = self.export("""codes Fee = tag=8 first=16 left=32
type Lane_tag = bytes<u32le>
type Lane_first = bytes<u16be>
type Lane_left = bytes<u8>
fragment Store(place data,syntax tag,syntax peer=`tag`,v:word=word(Fee::{peer}))
  static for `tag` in [left]
    data.Lane_{peer}[0] = word(Fee::{peer}) +% v
pub fn caller(edit src:mutbytes):word
  expand Store(src,first)
  return word(src[0])
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 4)(17, 18, 19, 20)
        self.assertFalse(fn(data, 2, c.byref(WORD())))
        self.assertEqual(list(data), [17, 18, 19, 20])
        self.assertEqual(observe(fn, data, len(data)), (16,))
        self.assertEqual(list(data), [16, 0, 0, 0])

    def test_protected_input_keeps_its_column_inside_a_layout_name(self):
        fn = self.export("""codes Fee = First=64 Left=8
type Lane_Top_First = bytes<u16be>
type Lane_Top_Left = bytes<u32le>
type Left = bytes<u32be>
type Left_Tail = bytes<u16be>
type Left_Top = bytes<u8>
type LeftTop = bytes<u8>
fragment Store(place data,syntax {pick},syntax tag,v:word=word(Fee::{pick}))
  data.Lane_{tag}_{pick}[0] = v
  data.{pick}_Tail[@4] = v
  data.{pick}_{tag}[@6] = v
  data.{pick}{tag}[@7] = v +% 1
fragment Choose(place data,syntax T)
  static for T in [Left]
    static for Tag in [Top]
      expand Store(data,T,Tag)
pub fn caller(edit src:mutbytes):word
  static for {label} in [First]
    expand Choose(src,{label})
  return word(src[0])
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 9)(*range(11, 20))
        self.assertFalse(fn(data, 2, c.byref(WORD())))
        self.assertEqual(observe(fn, data, len(data)), (8,))
        self.assertEqual(bytes(data), b"\x08\0\0\0\0\x08\x08\x09\x13")

    def test_rebound_input_keeps_the_other_byte_layout(self):
        fn = self.export("""type Lane_Left = bytes<u16le>
type Lane_Spare = bytes<u64be>
fragment Write(place buf, syntax key)
  buf.Lane_{key}[0] = 513
fragment Read(place buf, place dst, syntax T, syntax old)
  static for T in [Left]
    expand Write(buf,T)
    dst = buf.Lane_{old}[0]
fragment Issue(place buf, place dst)
  static for K in [Spare]
    expand Read(buf,dst,K,K)
pub fn caller(edit src:mutbytes) -> out:word
  expand Issue(src,out)
""", [BYTE, c.c_size_t], outputs=1)
        data = (c.c_uint8 * 8)(*b"abcdefgh")
        expected = b"\x01\x02cdefgh"
        self.assertEqual(observe(fn, data, len(data)), (int.from_bytes(expected, "big"),))
        self.assertEqual(bytes(data), expected)


if __name__ == "__main__":
    unittest.main()
