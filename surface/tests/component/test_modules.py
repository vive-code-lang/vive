"""Independent visibility corpus and filesystem/dependency holdouts."""
import json
import os
from pathlib import Path
import shutil
import tempfile
import textwrap
import unittest

from surface.tests.native import Diagnostic, request
from surface.tools import context
from surface.tools.authored_source import Graph
from surface.tools.native_frontend import entry_path


HERE = Path(__file__).resolve().parents[1] / 'modules'


class Modules(unittest.TestCase):
    def test_imported_assembly_cannot_capture_a_statement_callers_output(self):
        source = """import wire (Set)
fragment Relay(syntax action)
  expand action()
pub fn run() -> dst:word
  expand Relay(Set)
  return dst
"""
        with self.assertRaisesRegex(Diagnostic, "asm fragment inside an assembly declaration"):
            request("run", path="app.vive", source=source, entry="run",
                    files={"wire.vive": "pub asm fragment Set()\n  dst = 7\n"})

    def test_reexported_assembly_caller_can_select_a_public_price(self):
        wire = """codes Fee = Live=3 Idle=9
family Select(static x=Fee::Live)
  pub codes Current = Effective=x
instantiate Select()
pub asm fragment Add(static n,static live)
  static if n == live
    |> addq $1, %[total]
"""
        source = """pub import wire (Add,Current)
asm fn leaf -> total:word
  target x86_64
  | movq $0, %[total]
  expand Add(3,Current::Effective)
  expand Add(9,Current::Effective)
end
pub fn run():word => leaf()
"""
        def offer(text):
            report = request("api", path="app.vive", source=source, files={"wire.vive": text})
            return report["templates"]["Add"], report["codes"]["Current"]

        template, current = offer(wire)
        self.assertEqual(current["members"], [{"name": "Effective", "value": 3}])
        self.assertEqual(offer(wire.replace("Idle=9", "Idle=8")), (template, current))
        revised, price = offer(wire.replace("Live=3", "Live=7"))
        self.assertEqual(revised, template)
        self.assertEqual(price["members"], [{"name": "Effective", "value": 7}])

    def test_constructor_overrides_keep_the_selected_field(self):
        provider = """record Pair left:word=3 right:word=9 derive copy forget
pub fragment Make(place dst, syntax field)
  base := Pair(19,20)
  item := Pair(..base,{field}:7)
  plain := Pair({field}:7)
  dst = item.left +% item.right +% plain.left +% plain.right
"""
        caller = """pub import wire (Make)
pub fn probe() -> dst:word
  expand Make(dst,left)
"""
        reviews = []
        for name, expected in [('left', 43), ('right', 36)]:
            case = dict(path='app.vive', source=caller.replace('left', name), files={'wire.vive': provider})
            self.assertEqual(request('run', entry='probe', **case)['observation']['result'], expected)
            api = request('api', **case)
            renamed = dict(case, files={'wire.vive': provider.replace('Pair', 'Row')})
            self.assertEqual(request('api', **renamed), api)
            reviews.append(api['templates']['Make'])
        self.assertEqual(*reviews)

    def test_target_probe_records_bound_architecture_and_joined_feature(self):
        provider = """pub asm fragment Host(arch,isa)
  target arch
  target x86_64 cpu.{isa}
  target x86_64 cpu.x86-64-v3
  target x86_64
"""
        source = """import wire (Host)
asm proc support in - ok - err -
  expand Host(aarch64,avx2)
end
pub proc run in - ok - err -
  call support ?
  return ok
end
"""
        report = request('api', path='cpu.vive', source=source, files={'wire.vive': provider}, entry='run')
        host, = report['functions'][0]['providers']
        targets = [(t['arch'], t['features']) for t in host['leaf']['assembly']]
        self.assertEqual(targets, [('aarch64', []), ('x86_64', [{'cpu': 'avx2'}]),
                                   ('x86_64', [{'cpu': 'x86-64-v3'}]), ('x86_64', [])])

    def test_imported_instructions_still_require_trust_in_the_assembly_leaf(self):
        source = """import wire (Bits)
asm fn digits -> width:word
  target x86_64
  expand Bits(010,movq)
end
pub fn run():word => digits()
"""
        wire = """asm fragment Set(op,mask)
  |> {op} ${mask}, %[width]
pub asm fragment Bits(mask,op)
  expand Set(op,mask)
"""
        case = dict(path="probe.vive", source=source, files={"wire.vive": wire})
        leaf, = request("api", entry="run", **case)["functions"][0]["providers"]
        self.assertEqual(leaf["issuer"], "probe.vive")
        with self.assertRaisesRegex(RuntimeError, "--trust-asm-module"):
            request("native-group", entries=["run"], symbols=["run"], **case)

    def test_reexported_assembly_rows_keep_the_spelling_of_immediates(self):
        wire = """asm fragment Send(op,mask)
  |> {op} ${mask}, %[width]
pub static table Steps
  dd 010
  nd 15
pub asm fragment Bits(ops)
  static for part mask in ops
    expand Send(a{part}q,mask)
"""
        source = """pub import wire (Bits,Steps)
asm fn digits -> width:word
  target x86_64
  | movq $16, %[width]
  expand Bits(Steps)
end
pub fn run():word => digits()
"""
        def rows(text):
            report = request("api", path="app.vive", source=source, files={"wire.vive": text})
            return report["tables"]["Steps"]["rows"]

        self.assertEqual(rows(wire), [["dd", "010"], ["nd", "15"]])
        self.assertEqual(rows(wire.replace("010", "10")), [["dd", "10"], ["nd", "15"]])

    def test_public_fee_distinguishes_equal_private_constructor_defaults(self):
        issuer = """pub codes Fee = Base=2
pub family Price key
  static cents := Fee::Base % 3
  record {key} amount:word=cents derive copy forget
"""
        caller = """import wire (Price)
instantiate Price(Bill)
type Invoice = Bill
pub fn probe():word
  x := Bill()
  return x.amount
"""
        reviews = []
        for amount, expected in [(2, 2), (5, 2), (4, 1)]:
            text = issuer.replace('Base=2', f'Base={amount}')
            case = dict(path='app.vive', files={'wire.vive': text}, source=caller)
            for make in ('Bill', 'Invoice'):
                via = dict(case, source=caller.replace('x := Bill()', f'x := {make}()'))
                self.assertEqual(request('run', entry='probe', **via)['observation']['result'], expected)
            public = caller.replace('import wire (Price)', 'pub import wire (Price, Fee)')
            fee = request('api', **dict(case, source=public))['codes']['Fee']
            self.assertEqual(fee['members'][0]['value'], amount)
            reviews.append(request('api', entry='probe', **case))
        self.assertEqual(reviews[0], reviews[1])
        self.assertEqual(reviews[0], reviews[2])

    def test_supplied_digits_keep_their_roles_when_the_terms_move(self):
        source = """pub record Pair a b:word derive copy forget
pub family Decimal name tens units
  pub fn name(row:Pair):word => row.{tens} *% 10 +% row.{units}
instantiate Decimal(selected,a,b)
"""
        moved = source.replace("row.{tens} *% 10 +% row.{units}", "row.{units} +% row.{tens} *% 10")
        swapped = moved.replace("selected,a,b", "selected,b,a")
        for program, expected in ((source, 39), (moved, 39), (swapped, 93)):
            result = request("run", path="app.vive", source=program, entry="selected", inputs=[dict(a=3, b=9)])
            self.assertEqual(result["observation"]["result"], expected)

    def test_a_public_schedule_keeps_its_issuer_and_partial_write_order(self):
        seller = """pub record Pair left right:word derive copy forget
pub static table Early
  left, right, left
pub static table Late
  ROWS
pub family Make(name,fields)
  pub fn name(edit row:Pair)
    static for key in fields
      row.{key} += 1
"""
        buyer = """pub import seller (ORDER as Schedule)
import seller (Make, Pair)
instantiate Make(bump,Schedule)
pub fn probe():word
  p := Pair(7,word.max)
  if try bump(edit p)
    return 0
  return p.left
"""
        def schedule(label, order, expected):
            case = dict(path="app.vive", source=buyer.replace("ORDER", label),
                        files={"seller.vive": seller.replace("ROWS", order)})
            self.assertEqual(request("run", entry="probe", **case)["observation"]["result"], expected)
            return request("api", **case)["tables"]["Schedule"]

        original = schedule("Late", "left, right, left", 8)
        self.assertNotEqual(original, schedule("Early", "left, right, left", 8))
        self.assertNotEqual(original, schedule("Late", "left, left, right", 9))
        self.assertNotEqual(original, schedule("Late", "right, left, left", 7))

    def test_reordering_pure_terms_preserves_the_public_layouts(self):
        provider = """pub type Digit = u16
pub type Grid = bytes<u16be>
codes Fee = Low=1 High=2
pub fragment Quote(place dst, place src, syntax T)
  dst = """
        caller = """pub import wire (Digit, Grid)
import wire (Quote)
pub fn probe(data:bytes):word
  price := 0
  expand Quote(price,data,Digit)
  return price
"""
        terms = ['word(src.Grid[0])', 'maskof(Fee,High)', 'T.bit_width', 'sizeof<T>()', 'word(T(13))']

        def quote(types, order, expected):
            case = dict(path='app.vive', source=caller,
                        files={'wire.vive': types + ' +% '.join(order) + '\n'})
            self.assertEqual(request('run', entry='probe', inputs=['hex:0201'], **case)['observation']['result'], expected)
            return request('api', **case)['aliases']

        approval = quote(provider, terms, 548)
        self.assertEqual(approval, quote(provider, terms[::-1], 548))
        self.assertNotEqual(approval, quote(provider.replace('Digit = u16', 'Digit = u8'), terms, 539))
        self.assertNotEqual(approval, quote(provider.replace('u16be', 'u16le'), terms, 293))

    def test_array_input_uses_the_supplied_type(self):
        files = {name + ".vive": "pub codes Sizes = Count=3" for name in ("left", "right")}

        def view(owner, alias):
            source = f"""pub import {owner} (Sizes)
import {owner} (Sizes as {alias})
type Batch = word[{alias}::Count]
pub fragment Read(place dst, x:K, syntax T, syntax K=T)
  dst = x.len
pub fn probe() -> dst:word
  expand Read(dst,[7,8,9],Batch)
"""
            case = dict(path="app.vive", source=source, files=files)
            self.assertEqual(request("run", entry="probe", **case)["observation"]["result"], 3)
            return request("api", **case)["fingerprint"]

        first = view("left", "Width")
        self.assertEqual(view("left", "Capacity"), first)
        self.assertNotEqual(view("right", "Width"), first)

    def test_published_catalogs_keep_spelling_bits_and_issuer(self):
        provider = """pub import left (Flags)
import left (Flags as Book)
pub codes Fee = At=6 Extra=2 Spare=1
fragment Quote(place dst, syntax `word`=Book, syntax suffix=ow, syntax n=(maskof(Fee,At)),
                  extra:word=(maskof(`word`,Low) | maskof(Fee,Extra:(maskof(Book,L{suffix}) == 1))),
                  tag:bytes=nameof(Fee,1))
  part:u8 := .(n +% 128)
  dst = word(part) +% extra +% tag.len
pub fragment Read(place dst)
  expand Quote(dst)
"""
        caller = """pub import wire (Read,Flags,Fee as Price)
codes Fee = At=8 Extra=9
pub fn probe() -> dst:word
  expand Read(dst)
"""
        files = {name + ".vive": "pub codes Flags = Low=0" for name in ("left", "right")}

        def view(source, expected):
            case = dict(path="app.vive", source=caller, files={**files, "wire.vive": source})
            result = request("run", entry="probe", **case)["observation"]
            self.assertEqual(result.get("result") if result["status"] == "ok" else result["status"], expected)
            return request("api", **case)["fingerprint"]

        first = view(provider, 202)
        self.assertEqual(view(provider.replace("nameof(Fee,1)", "nameof(Fee,u8(2) - 1)"), 202), first)
        self.assertEqual(view(provider.replace("Book", "Ledger"), 202), first)
        self.assertNotEqual(view(provider.replace("left", "right"), 202), first)
        self.assertNotEqual(view(provider.replace("Extra=2", "Extra=3"), 206), first)
        self.assertNotEqual(view(provider.replace("Spare", "Free"), 201), first)
        wider = view(provider.replace("At=6", "At=7"), "err")
        self.assertNotEqual(wider, first)
        self.assertNotEqual(view(provider.replace("maskof(Fee,At)", "128"), 10), wider)

    def test_a_subset_default_keeps_fixed_members_beside_an_input(self):
        source = """pub import left (Keys as Book)
fragment Read(place dst, Idle:word=42, syntax A=At, yes:bool=(5 in Book::[A,{Idle}]))
  dst = if yes then 7 else 9
pub fn probe() -> dst:word
  expand Read(dst)
"""
        def view(provider, idle=5):
            files = {name + ".vive": f"pub codes Keys = At=2 Idle={idle}" for name in ("left", "right")}
            case = dict(path="app.vive", source=provider, files=files)
            self.assertEqual(request("run", entry="probe", **case)["observation"]["result"], 7 if idle == 5 else 9)
            return request("api", **case)["fingerprint"]

        first = view(source)
        self.assertEqual(first, view(source.replace("Book::[A,{Idle}]", "[Book::{A},Book::Idle]")))
        self.assertNotEqual(first, view(source, 6))
        self.assertNotEqual(first, view(source.replace("left", "right")))

        for selection in ("Book::[At,Idle]", "Book::*"):
            body = source.replace("yes:bool=(5 in Book::[A,{Idle}])", f"syntax choices={selection}")
            body = body.replace("if yes", "if 5 in choices")
            self.assertNotEqual(view(body), view(body, 6))

    def test_catalog_name_formulas_bind_each_fixed_price(self):
        source = """pub codes Book = At=3 Tier2=2
pub type Tier2 = u8
fragment Price(place dst, xs:word[Book::Tier{(1+1)}], syntax Tier2, static base,
                  bits:word=(maskof(Book,Tier{(1+1)}) +% word(Tier{(1+1)}(255) +% 1)),
                  syntax choices=Book::[Tier{(base+1)},At])
  dst = if 3 in choices then bits +% xs[0] else 0
pub type Basket = word[Book::Tier2]
pub fragment Read(place dst, xs:Basket, static base=1)
  expand Price(dst,xs,At,base)
pub fn probe() -> dst:word
  expand Read(dst,[7,9])
"""
        def report(code, result):
            case = dict(source=code, path="app.vive")
            self.assertEqual(request("run", entry="probe", **case)["observation"]["result"], result)
            return request("api", **case)

        before = report(source, 11)
        self.assertEqual(before["aliases"]["Basket"]["resolved"]["count"], 2)
        self.assertNotEqual(before["fingerprint"], report(source.replace("At=3", "At=4"), 0)["fingerprint"])
        self.assertNotEqual(before["fingerprint"], report(source.replace("u8", "u16"), 267)["fingerprint"])

    def test_a_supplied_catalog_keeps_its_own_columns(self):
        source = """codes Data columns cost2:u8
  Tier2 8
codes Buyer columns cost2:u8
  Tier2 5
pub fragment Read(place dst,syntax Data)
  dst = Data::Tier{(1+1)}.cost{(1+1)}
pub fn probe() -> dst:word
  expand Read(dst,Buyer)
"""
        def view(code):
            case = dict(source=code, path="app.vive")
            self.assertEqual(request("run", entry="probe", **case)["observation"]["result"], 5)
            return request("api", **case)["templates"]["Read"]

        self.assertEqual(view(source), view(source.replace("codes Data", "codes Unused")))

    def test_catalog_queries_keep_a_supplied_module_or_label_open(self):
        source = """import alpha
import beta
pub fragment Read(place dst, syntax alpha, syntax Book)
  name := nameof(beta.{Book},1)
  dst = maskof(alpha.Fee,At) +% name.len
pub fn probe() -> dst:word
  expand Read(dst,beta,Fee)
pub fn mine() -> dst:word
  expand Read(dst,alpha,Book)
"""
        grants = []
        for bit, label, explicit in [(2, "Red", 7), (3, "Green", 13)]:
            files = {"alpha.vive": f"pub codes Fee = At={bit}",
                     "beta.vive": f"pub codes Fee = At=1\npub codes Book = {label}=1"}
            case = dict(path="app.vive", source=source, files=files)
            for entry, expected in [("probe", 4), ("mine", explicit)]:
                self.assertEqual(request("run", entry=entry, **case)["observation"]["result"], expected)
            grants.append(request("api", **case)["fingerprint"])
        self.assertEqual(*grants)

    def test_a_published_type_keeps_its_width_and_conversion(self):
        issuer = """pub type Digit = u8
pub fragment Read(place out, syntax T)
  out = sizeof<T>() +% T.bit_width +% word(T.from_bits(257)) +% word(T(3))
"""
        caller = """pub import wire (Read,Digit)
pub fn probe() -> dst:word
  expand Read(dst,Digit)
"""
        grants = []
        for ty, expected in [('u8', 13), ('u16', 278)]:
            files = {'wire.vive': issuer.replace('u8', ty)}
            case = dict(path='app.vive', source=caller, files=files)
            self.assertEqual(request('run', entry='probe', **case)['observation']['result'], expected)
            grants.append(request('api', **case)['fingerprint'])
        self.assertNotEqual(*grants)

    def test_contextual_array_members_select_the_private_element_type(self):
        issuer = """codes Fee = Base=2
family Choose name
  static if Fee::Base > 0
    type {name} = u8
instantiate Choose(Digit)
record Tiny xs:Digit[1] derive copy forget
pub fragment Read(place dst, place n)
  row := Tiny([Digit(n)])
  dst = word(row.xs[0])
"""
        caller = """import wire (Read)
type Digit = u32
pub fn probe(n:word) -> dst:word
  expand Read(dst,n)
"""
        frames = []
        for source in (issuer, issuer.replace('Digit(n)', '.(n)')):
            case = dict(path='app.vive', source=caller, files={'wire.vive': source}, entry='probe')
            self.assertEqual(request('run', inputs=[255], **case)['observation']['result'], 255)
            self.assertEqual(request('run', inputs=[256], **case)['observation']['status'], 'err')
            frames.append(request('api', **case)['functions'][0])
        self.assertEqual(frames[0], frames[1])
        self.assertNotIn('Fee', json.dumps(frames[1]))

    def test_private_field_conversion_hint_keeps_the_fragment_input(self):
        provider = """type Small = u8
record Tiny value:Small derive copy forget
pub fragment Read(place dst, place `if`, static at)
  row := Tiny(word(`if`))
  dst = word(row.value)
"""
        caller = """import wire (Read)
pub fn probe(raw:word) -> dst:word
  expand Read(dst,raw,0)
"""
        for arg, ty in [('word(`if`)', 'word'), ('`if`[at]', 'word[1]')]:
            files = {'wire.vive': provider.replace('word(`if`)', arg)}
            source = caller.replace('raw:word', f'raw:{ty}')
            with self.assertRaises(Diagnostic) as error:
                request('api', path='app.vive', source=source, files=files)
            self.assertIn(f'.({arg})', error.exception.message)

    def test_grouped_defaults_keep_primitive_width_when_consumed(self):
        caller = """pub import wire (Read)
pub fn probe() -> dst:word
  expand Read(dst)
pub fn mine() -> dst:word
  expand Read(dst,7)
"""
        grants = []
        for ty, total in [('u8', 0), ('u16', 256)]:
            provider = f"""pub fragment Read(place out, syntax x=({ty}(255) +% {ty}(1)))
  out = word(x)
"""
            case = dict(path='app.vive', source=caller, files={'wire.vive': provider})
            for entry, expected in [('probe', total), ('mine', 7)]:
                self.assertEqual(request('run', entry=entry, **case)['observation']['result'], expected)
            grants.append(request('api', **case)['fingerprint'])
        self.assertNotEqual(*grants)

    def test_fragment_endpoints_distinguish_an_alias_from_a_type_parameter(self):
        source = """codes Rate = Base=2
family Make key
  static if Rate::Base % 3 == 2
    pub type {key} = u16
instantiate Make(Digit)
type Selected = Digit
pub fragment Read(place dst, syntax T, x:T=3)
  dst = T.bit_width +% word(T.from_bits(word(x)))
fn measure<Digit:integer>(value:Digit):word
  dst := 0
  expand Read(dst,Selected)
  return dst
pub fn probe():word => measure(7)
"""
        grants = []
        for ty, expected in [('u16', 19), ('u32', 35)]:
            case = dict(path='app.vive', source=source.replace('u16', ty))
            self.assertEqual(request('run', entry='probe', **case)['observation']['result'], expected)
            grants.append(request('api', **case)['fingerprint'])
            case['source'] = case['source'].replace('Read(dst,Selected)', 'Read(dst,Digit)')
            self.assertEqual(request('run', entry='probe', **case)['observation']['result'], 67)
        self.assertNotEqual(*grants)

    def test_repeated_properties_use_the_supplied_types_and_layouts(self):
        provider = """pub type Digit = u16
pub bytefields Header 3 item:u8@0
pub fragment Quote(place out, syntax T, syntax H)
  out = T.bit_width +% H.extent +% T.bit_width +% word(T.from_bits(T.max.bits))
"""
        caller = """pub import seller (Quote,Digit as Other,Header as Wire)
pub type Digit = u8
pub bytefields Header 5 item:u8@0
pub fn probe():word
  a := 0
  b := 0
  expand Quote(a,Other,Wire)
  expand Quote(b,Digit,Header)
  return a +% b
"""
        def grant(seller, buyer):
            case = dict(path='app.vive', files={'seller.vive': seller}, source=buyer)
            self.assertEqual(request('run', entry='probe', **case)['observation']['result'], 65846)
            return request('api', **case)['fingerprint']

        base = grant(provider, caller)
        once = provider.replace('T.bit_width +% H.extent +% T.bit_width', 'T.bit_width *% 2 +% H.extent')
        self.assertEqual(grant(once, caller), base)
        self.assertNotEqual(grant(provider.replace('u16', 'u8'), caller.replace('Digit = u8', 'Digit = u16')), base)
        self.assertNotEqual(grant(provider.replace('Header', 'Packet'),
                                  caller.replace('Header as Wire', 'Packet as Wire')), base)

    def test_a_fragment_local_type_keeps_its_declaration_inside_a_generic(self):
        source = """pub family Alias Name
  pub type Name = u8
instantiate Alias T
fragment Supply(place dst)
  v:T := 255
  dst = word(v +% 1)
fn count<T:integer>():word
  result := 0
  expand Supply(result)
  return result
pub fn probe():word => count<u16>()
"""
        for ty, result in [('u8', 0), ('u16', 256)]:
            args = dict(path='app.vive', source=source.replace('= u8', '= ' + ty))
            self.assertEqual(request('run', entry='probe', **args)['observation']['result'], result)
            api = request('api', **args)
            self.assertEqual(api['aliases']['T']['resolved']['kind'], ty)

    def test_a_worker_type_parameter_does_not_select_a_shadowed_alias(self):
        source = """family Alias Name
  type Name = u8
instantiate Alias T
record Box<X> item:X derive copy forget
family Make Name
  fn Name<T:integer>(row:&Box<T>):word
    draw := fn(v:T):word => word(v)
    return draw(row.item)
instantiate Make count
pub fn probe():word
  box:Box<u16> := Box(3)
  return count<u16>(&box)
"""
        args = dict(path='app.vive', entry='probe')
        self.assertEqual(request('run', source=source, **args)['observation']['result'], 3)
        self.assertEqual(request('api', source=source, **args),
                         request('api', source=source.replace('= u8', '= u32'), **args))

    def test_reexported_interfaces_keep_distinct_member_widths(self):
        provider = """family Make Name
  pub interface Name
    fn apply(edit self:Self,item:u8):word
instantiate Make Step
"""
        source = """pub import first (Step as Low)
pub import second (Step as High)
pub fragment Read(place value,syntax op)
  work:op := fn => word(item +% 1)
  on fail drop(work)
  value = op.apply(edit work,255)
  drop work
pub fn left() -> value:word
  expand Read(value,Low)
pub fn right() -> value:word
  expand Read(value,High)
"""
        files = {'first.vive': provider, 'second.vive': provider.replace('item:u8', 'item:u16')}
        args = dict(path='app.vive', source=source, files=files)
        for entry, result, name, lane in [('left', 0, 'Low', 'u8'), ('right', 256, 'High', 'u16')]:
            self.assertEqual(request('run', entry=entry, **args)['observation']['result'], result)
            member, = request('api', entry=name + '_apply', **args)['functions']
            self.assertIn('item:' + lane, member['frame'])

    def test_stored_protocol_calls_follow_the_body_of_a_fragment(self):
        header = """pub interface Small
  fn get(self:&Self,x:u8):word
pub interface Large
  fn get(self:&Self,x:u16):word
pub fragment Use(place dst,syntax A,syntax B) local f g
  using f:A := fn => word(x +% 1) >> 8
  using g:B := fn => word(x +% 1) >> 8
  dst = f.get(255) *% 10 +% g.get(255)
"""
        reversed_calls = header.replace("f.get(255) *% 10 +% g.get(255)", "g.get(255) *% 10 +% f.get(255)")

        for body, args, result in [(header, 'Small,Large', 1), (reversed_calls, 'Small,Large', 10),
                                   (reversed_calls, 'Large,Small', 1)]:
            source = body + f"pub fn run() -> dst:word\n  expand Use(dst,{args})\n"
            got = request('run', path='app.vive', source=source, entry='run')
            self.assertEqual(got['observation']['result'], result)

    def test_method_slots_keep_public_types_through_a_signature_group(self):
        source = """family Mark Name
  pub codes Name = N=2
instantiate Mark Fee
instantiate Mark Cost
pub type Quote = u8[Fee::N]
pub type Duty = u8[Cost::N]
signature Head(left:Quote)
pub interface Step
  fn apply(edit self:Self,..Head,right:Duty):word
record Cell n:word derive copy forget
fn read(edit self:Cell,left:u8[2],right:u8[2]):word => self.n +% word(left[1]) +% word(right[0])
impl Step for Cell
  apply = read
pub fragment Charge(place value,syntax op)
  cell := Cell(4)
  value = op.apply(edit cell,[1,2],[3,4])
pub fn run() -> value:word
  expand Charge(value,Step)
"""
        swapped = source.replace("left:Quote", "left:Duty").replace("right:Duty", "right:Quote")
        for body, left, right in [(source, 'Quote', 'Duty'), (swapped, 'Duty', 'Quote')]:
            args = dict(path='fees.vive', source=body)
            self.assertEqual(request('run', entry='run', **args)['observation']['result'], 9)
            method, = request('api', entry='Step_apply', **args)['functions']
            self.assertIn('left:' + left, method['frame'])
            self.assertIn('right:' + right, method['frame'])

    def test_a_family_caller_borrows_from_the_published_root(self):
        source = """pub record Box value:word derive copy forget
pub fn borrow(left:&Box,right:&Box) -> out:&word@{owner}
  out = &{owner}.value
family Invoice name op
  pub fn name() -> total:word
    left := Box(4)
    right := Box(9)
    item := op(&left,&right)
    total = item
instantiate Invoice amount borrow
"""
        for owner, expected in [('left', 4), ('right', 9)]:
            args = dict(path='fees.vive', source=source.format(owner=owner))
            self.assertEqual(request('run', entry='amount', **args)['observation']['result'], expected)
            borrow, = request('api', entry='borrow', **args)['functions']
            self.assertIn('out?:ref<word>@' + owner, borrow['frame'])

    def test_stored_members_keep_their_selected_type_roles(self):
        source = """family Make Name
  pub type Name<T> = T[5]
instantiate Make Row
{}
pub fn quote(row:&{}):word => word(row.left[0])
"""
        issued = "family Issue Name\n  pub record Name<T> {} derive copy forget\ninstantiate Issue Payload"
        for declaration, ty, other in (("pub record Payload {} derive copy forget", "Payload", "u8[5]"),
                                       (issued, "Payload<u8[5]>", "T")):
            for layout, fields in ((f"left right:Row<u8> last:{other}", ["left", "right"]),
                                   (f"left:{other} right last:Row<u8>", ["right", "last"])):
                app = source.format(declaration.format(layout), ty)
                concrete = app.replace("Name<T> = T[5]", "Name = u8[5]").replace("Row<u8>", "Row")
                for text, supplier in ((app, "Row<u8>"), (concrete, "Row")):
                    relay = f"type Forward = {supplier}\n" + text.replace(":" + supplier, ":Forward")
                    for source_text in (text, relay):
                        record, = request("api", path="app.vive", entry="quote", source=source_text)["nominals"]
                        self.assertEqual(record["fieldTypes"], dict.fromkeys(fields, supplier))

    def test_a_local_worker_uses_the_application_that_issued_its_input_type(self):
        source = """pub family Make Name
  pub type Name = u8
instantiate Make Digit
signature: lane:Digit
pub fn probe():word
  step := fn(lane):word => word(lane +% 1)
  return step(255)
"""
        for width, expected in [('u8', 0), ('u16', 256)]:
            args = dict(path='app.vive', source=source.replace('u8', width))
            self.assertEqual(request('run', entry='probe', **args)['observation']['result'], expected)
            api = request('api', **args)
            self.assertEqual(api['aliases']['Digit']['resolved']['kind'], width)

    def test_a_checked_field_tracks_borrowed_reads_and_indexed_edits(self):
        provider = """record Pair left right:word derive copy forget
fn bump(edit n:word)
  n += 1
pub fragment Read(place dst, syntax column)
  pick := fn(row:&Pair):word => row.{column}
  rows:Pair[1] := [Pair(3,8)]
  bump(edit rows[0].{column})
  dst = pick(&rows[0])
"""
        caller = """pub import lib (Read)
pub fn run() -> dst:word
  expand Read(dst,left)
"""
        approvals = []
        for field, expected in [('left', 4), ('right', 9)]:
            app = caller.replace('dst,left', 'dst,' + field)
            args = dict(path='app.vive', source=app, files={'lib.vive': provider})
            self.assertEqual(request('run', entry='run', **args)['observation']['result'], expected)
            approvals.append(request('api', **args)['templates']['Read'])
        self.assertEqual(*approvals)

    def test_ordinary_and_generated_records_have_the_same_field_access(self):
        source = """pub family Options Name
  pub record Name left right:word derive copy forget
instantiate Options Pair
pub fn amount(row:&Pair):word => row.right
pub record Plain left right:word derive copy forget
pub fn untouched(row:&Plain):word => row.right
pub record Wrap selected:Pair dormant:Plain derive copy forget
pub fn nested(row:&Wrap):word => row.selected.right +% word(nameof(row.selected.right)[0])
pub fn dormant(row:&Wrap):word => row.dormant.right
pub fn probe():word
  row := Wrap(Pair(1,2),Plain(3,4))
  guard amount(row.selected) == 2
  guard untouched(row.dormant) == 4
  guard dormant(row) == 4
  return nested(row)
"""
        case = dict(path="app.vive", source=source)
        self.assertEqual(request("run", entry="probe", **case)["observation"]["result"], 2 + ord("r"))
        fields = {r["name"]: r["fields"] for r in request("api", **case)["nominals"]}
        self.assertEqual(fields["Pair"], fields["Plain"])
        self.assertEqual([slot["ty"]["name"] for slot in fields["Wrap"]], ["Pair", "Plain"])

    def test_a_local_worker_uses_the_defining_fragments_roles(self):
        provider = """pub fragment Read(place dst)
  step := fn(lane):word => word(lane +% 1)
  dst = step(255)
"""
        caller = """import widths (Read)
signature: lane:u16
pub fn probe() -> dst:word
  expand Read(dst)
"""
        def run(source):
            return request("run", path="main.vive", source=caller, entry="probe",
                           files={"widths.vive": source})["observation"]["result"]

        self.assertEqual(run("signature: lane:u8\n" + provider), 0)
        self.assertEqual(run(provider.replace("fn(lane)", "fn(lane:u16)")), 256)
        with self.assertRaisesRegex(Diagnostic, "missing type for 'lane'"):
            run(provider)

    def test_reexported_templates_keep_their_original_supplier(self):
        source = """signature Hidden(n:u8=7)
pub signature Port(..Hidden):word
pub fragment Work(place dst,static n=3)
  dst = n
"""
        files = {"red.vive": source, "blue.vive": source,
                 "via.vive": "pub import red (Port as Input, Work as Action)\n"}
        app = "pub import via (Input as Current, Action as Use)\nsignature Port(n:word)\n"
        before = request("api", path="app.vive", files=files, source=app)
        self.assertEqual(before["templates"]["..Current"]["name"], "..red.vive#Port")
        self.assertEqual(before["templates"]["Use"]["name"], "red.vive#Work")
        files["via.vive"] = files["via.vive"].replace("red", "blue")
        after = request("api", path="app.vive", files=files, source=app)
        self.assertNotEqual(before["fingerprint"], after["fingerprint"])

    def test_a_worker_keeps_the_effective_signature_and_its_public_issuer(self):
        lib = """pub type Lane = u8
pub signature Add(x:Lane):Lane
pub fragment Build(place dst) local step
  step := fn:Add => x +% 1
  dst = word(step(255))
"""
        app = "import lib (Build)\npub fn run() -> dst:word\n  expand Build(dst)\n"
        hidden = lib.replace("pub signature", "signature").replace("pub type", "type")
        published = "pub import lib (Add)\n" + app
        for source, buyer, private in ((lib, published, "step"), (hidden, app, "Add")):
            files = {"lib.vive": source}
            call = dict(path="app.vive", source=buyer, files=files)
            self.assertEqual(request("run", entry="run", **call)["observation"]["result"], 0)
            grant = request("api", **call)["fingerprint"]
            files["lib.vive"] = source.replace(private, "other")
            self.assertEqual(request("api", **call)["fingerprint"], grant)
            files["lib.vive"] = source.replace("u8", "u16")
            self.assertEqual(request("run", entry="run", **call)["observation"]["result"], 256)
            self.assertEqual(request("api", **call)["fingerprint"] != grant, buyer == published)

    def test_a_family_places_a_selected_input_group(self):
        source = """pub signature Args(x:word)
pub family Make target inputs
  pub fn target(..inputs, spare:word):word => x
instantiate Make(step,Args)
pub fn run():word => step(3,7)
"""

        def frame(program, expected):
            call = dict(path="app.vive", source=program)
            self.assertEqual(request("run", entry="run", **call)["observation"]["result"], expected)
            return request("api", entry="step", **call)["functions"][0]["frame"]

        first = frame(source, 3)
        self.assertEqual(first, frame(source.replace("Args", "Next"), 3))
        self.assertNotEqual(first, frame(source.replace("..inputs, spare:word", "spare:word, ..inputs"), 7))

    def test_an_open_worker_input_binds_the_column_that_fills_it(self):
        provider = """pub record Cell value:word derive copy forget
pub record Pair left:Cell right:Cell derive copy forget
signature edit: part.right.value:Pair
signature edit: spare.left.value:Pair
fragment Relay(place dst, syntax apply, syntax role)
  expand apply(dst,role)
pub fragment Give(place dst, syntax apply, syntax roles)
  static for slot in roles
    expand Relay(dst,apply,slot)
"""
        client = """import lib (Give,Cell,Pair)
signature edit: part.right.value:Pair
signature edit: spare.left.value:Pair
fragment Use(place dst,syntax heading)
  worker := fn({heading}):word
    value = 9
    return 0
  pair := Pair(Cell(1),Cell(2))
  done := worker(edit pair)
  dst = pair.left.value *% 10 +% pair.right.value +% done
pub fn run() -> result:word
  expand Give(result,Use,[part])
"""
        files = {"lib.vive": provider}
        call = dict(path="app.vive", source=client, files=files, entry="run")
        self.assertEqual(request("run", **call)["observation"]["result"], 19)
        files["lib.vive"] = provider.replace("part.right", "part.left")
        call["source"] = client.replace("spare.left", "spare.right")
        self.assertEqual(request("run", **call)["observation"]["result"], 19)
        call["source"] = client.replace("part.right", "part.left")
        self.assertEqual(request("run", **call)["observation"]["result"], 92)
        call["source"] = client.replace("edit: part.", ": part.")
        with self.assertRaisesRegex(Diagnostic, "assignment requires an edit"):
            request("run", **call)

    def test_an_indexed_worker_opening_uses_the_formal_coordinate(self):
        lib = """record Item size:word derive copy forget
signature: rows:Item[2]
pub fragment Read(place dst)
  step := fn(rows[which](size),which:word):word => size
  dst = step([Item(3),Item(8)],1)
"""
        caller = "import lib (Read)\npub fn run() -> dst:word\n  which := 0\n  expand Read(dst)\n"
        call = dict(path="app.vive", source=caller, entry="run")
        self.assertEqual(request("run", files={"lib.vive": lib}, **call)["observation"]["result"], 8)
        with self.assertRaisesRegex(Diagnostic, "fragment needs an input for 'which'"):
            request("run", files={"lib.vive": lib.replace(",which:word", ",other:word")}, **call)

    def test_an_open_worker_keeps_the_edit_issued_by_its_template(self):
        provider = """pub record Cell work:word derive copy forget
pub record Holder aa:Cell bb:Cell derive copy forget
signature edit: pre_lane.bb.work:Holder
signature edit: pre_spare.aa.work:Holder
pub fragment Give(place dst, syntax names)
  static for slot in names
    f := fn(pre_{slot}):word
      work = 9
      return 0
    owner := Holder(Cell(7),Cell(17))
    done := f(edit owner)
    dst = dst +% owner.aa.work *% 100 +% owner.bb.work +% done
"""
        client = """import lib (Cell, Holder, Give)
signature edit: pre_lane.aa.work:Holder
pub fn run() -> dst:word
  dst = 0
  expand Give(dst,[lane])
"""
        def read(body, app=client):
            call = dict(path="app.vive", source=app, files={"lib.vive": body}, entry="run")
            return request("run", **call)["observation"]["result"]

        self.assertEqual(read(provider), 709)
        self.assertEqual(read(provider.replace("lane.bb", "lane.aa")), 917)
        self.assertEqual(read(provider.replace("spare.aa", "spare.bb")), 709)
        both = client.replace("[lane]", "[spare,lane]")
        self.assertEqual(read(provider, both), 1626)
        with self.assertRaisesRegex(Diagnostic, "assignment requires an edit"):
            read(provider.replace("edit: pre_lane", ": pre_lane"))

    def test_renamed_generic_reports_the_width_required_by_a_private_callee(self):
        provider = 'fn inspect<T:integer>(x:T):word => T.is_signed\npub fn visit<I:integer>(x:I):word => inspect(x)'
        fields = dict(path='root.vive', files={'model.vive': provider}, source='pub import model (visit as query)')
        before = request('api', entry='query', **fields)
        fields['files']['model.vive'] = provider.replace('T.is_signed', 'x.bits')
        after = request('api', entry='query', **fields)
        row, = after['functions']
        self.assertEqual((row['name'], row['type_params']), ('query', ['I']))
        width = {'kind': 'integerWidth', 'type': {'kind': 'parameter', 'name': 'I'}}
        self.assertIn(width, row['requires'])
        self.assertNotIn(width, before['functions'][0]['requires'])
        self.assertNotEqual(before['fingerprint'], after['fingerprint'])
        fields['files']['model.vive'] = fields['files']['model.vive'].replace('inspect', 'helper')
        self.assertEqual(request('api', entry='query', **fields), after)

    def test_array_binding_in_a_module_without_nominal_types(self):
        source = """fn score<T>(x:T):word => 99
fn first(x:u8[1]):word => x[0].bits
bind score<u8[1]> first
pub fn go(x:u8):word => score([x])
"""
        result = request('run', path='score.vive', source=source, entry='go', inputs=[3])
        self.assertEqual(result['observation']['result'], 3)

    def test_api_tracks_a_changed_private_receiver_on_the_same_method(self):
        model = """record Left item:word
record Right item:word
pub method pick<P,Q> in result?:word ok result err -
fn value():word => 7
bind pick<Left,word> value
bind pick<Right,u32> value
pub fn visit<T>():word => pick<Left,T>()
"""
        def query(source):
            return request('api', path='model.vive', source=source, entry='visit')

        before = query(model)
        after = query(model.replace('Left,T', 'Right,T'))
        self.assertNotIn('Left', json.dumps(before))
        self.assertEqual(before, query(model.replace('Left', 'First')))
        self.assertNotEqual(before['fingerprint'], after['fingerprint'])
        export = 'pub import model (visit as query)'
        fields = dict(path='api.vive', files={'model.vive': model}, entry='query')
        self.assertEqual(request('api', source=export, **fields),
                         request('api', source=export + '\npub import model (visit as a)', **fields))
        caller = dict(path='caller.vive', source='import model (visit)\npub fn f():word => visit<word>()')
        request('check', files={'model.vive': model}, **caller)
        with self.assertRaisesRegex(Diagnostic, 'no implementation'):
            request('check', files={'model.vive': model.replace('Left,T', 'Right,T')}, **caller)

    def test_slice_worker_reports_selections_through_generic_helpers(self):
        model = """extern c fn host() -> out:word = query
fn foreign():word => host()
fn pair<P,Q>():word => 2
bind pair<u32,word> foreign
fn step<P,Q>():word => pair<P,Q>()
pub fn visit<A>(edit left right:mutslice<word>) -> out:word => step<word,A>()
"""
        caller = """import model (visit)
fn worker() -> out:word
  using data:buffer<word> := ..0
  split.call(visit<word>, data, 0, out)?
pub fn answer():word !{spawn}
  scope
    h := spawn worker()
    result := await h
    return result
"""
        declared = model.replace('fn pair<P,Q>():word => 2', """method pair<P,Q> in out?:word ok out err -
fn safe():word => 2
bind pair<word,word> safe""").replace('step<word,A>', 'step<word,word>')
        fields = dict(path='main.vive', source=caller, entry='answer')
        for source, changed in [(model, model.replace('word,A', 'u32,A')),
                                (model, model + 'bind pair<word,word> foreign'),
                                (declared, declared.replace('step<word,word>', 'step<u32,word>'))]:
            self.assertEqual(request('run', files={'model.vive': source}, **fields)['observation']['result'], 2)
            before = request('api', path='model.vive', source=source, entry='visit')
            after = request('api', path='model.vive', source=changed, entry='visit')
            self.assertNotEqual(before['fingerprint'], after['fingerprint'])
            with self.assertRaisesRegex(Diagnostic, 'threadsafe'):
                request('check', files={'model.vive': changed}, **fields)

    def test_hidden_implementations_keep_their_own_nested_calls(self):
        template = """fn compare<T:integer>(n:T):word => if n == 128 then 1 else 0
fn small(n:i8):word => 10
fn big(n:word):word => 20
fn innerA<T>(n:T):word => compare(n)
bind innerA<i8> small
fn innerB<T>(n:T):word => compare(n)
bind innerB<word> big
fn outerA<T>(n:T):word => {left}(n)
bind outerA<i8> small
fn outerB<T>(n:T):word => {right}(n)
bind outerB<word> big
pub fn visit<T>(n:T):word => outerA(n) +% outerB(n)
"""
        def query(source):
            return request('api', path='model.vive', source=source, entry='visit')

        model = template.format(left='innerB', right='innerA')
        changed = template.format(left='innerA', right='innerB')
        before = query(model)
        self.assertEqual(before, query(model.replace('outerA', 'z').replace('innerB', 'a')))
        self.assertNotIn('outer', json.dumps(before))
        self.assertNotEqual(before['fingerprint'], query(changed)['fingerprint'])
        caller = dict(path='main.vive', source='import model (visit)\npub fn main():word => visit(i8(0))')
        self.assertEqual(request('run', files={'model.vive': model}, **caller)['observation']['result'], 20)
        with self.assertRaisesRegex(Diagnostic, 'outside i8'):
            request('check', files={'model.vive': changed}, **caller)

    def test_unsafe_override_does_not_hide_new_exclusions_on_the_default(self):
        model = """extern c threadsafe fn query() -> out:word = first
extern c fn other() -> out:word = second
fn foreign():word => other()
fn read<T>():word => query()
bind read<u32> foreign
pub fn visit<A>():word => read<A>()
pub fn plain():word => query()
"""
        changed = model.replace('threadsafe ', '')
        for entry, call in [('visit', 'visit<word>'), ('plain', 'plain')]:
            before = request('api', path='model.vive', source=model, entry=entry)
            after = request('api', path='model.vive', source=changed, entry=entry)
            self.assertNotEqual(before['fingerprint'], after['fingerprint'])
            caller = f"""import model ({entry})
pub fn answer():word !{{spawn}}
  scope
    h := spawn {call}()
    result := await h
    return result
"""
            fields = dict(path='main.vive', source=caller, entry='answer')
            request('check', files={'model.vive': model}, **fields)
            with self.assertRaisesRegex(Diagnostic, 'threadsafe'):
                request('check', files={'model.vive': changed}, **fields)

    def test_held_resource_constrains_only_the_first_method_call(self):
        model = """resource Ticket id:word
proc work<T> in - ok - err -
  return ok
end
proc bad in - ok - err -
  fault
end
bind work<u32> bad
pub proc visit<A,B> in id:word ok = err =
  locals n:word ticket:Ticket
  set n id
  pack ticket n
  call work<A> -> pass pass
pass:
  unpack ticket n
  drop n
  call work<B> ?
  return ok
end
"""
        buyer = 'import model (visit)\npub proc answer in n:word ok = err =\n  call visit<word,u32> n ?\n  return ok\nend'
        flipped = model.replace('work<A>', 'work<B>').replace('work<B> ?', 'work<A> ?')
        fields = dict(path='main.vive', source=buyer, entry='answer')
        request('check', files={'model.vive': model}, **fields)
        with self.assertRaisesRegex(Diagnostic, 'no implicit disposer'):
            request('check', files={'model.vive': flipped}, **fields)
        before = request('api', path='model.vive', source=model)
        self.assertEqual(before, request('api', path='model.vive', source=model.replace('Ticket', 'Receipt')))
        self.assertNotEqual(before['bindings'], request('api', path='model.vive', source=flipped)['bindings'])

    def test_word_constant_in_a_frame_with_explicit_edit(self):
        src = """type W = word
proc keep(edit n:W, out?:word) ok(=,out) err(=,out)
  out = n
pub fn main -> result:word
  invoke keep word.max result ?
"""

        def run(source):
            return int(request('run', path='main.vive', source=source, entry='main')['observation']['result'])

        self.assertEqual(run(src), 2**64 - 1)
        writer = src.replace('  out = n', '  n +%= 1\n  out = n')
        with self.assertRaisesRegex(Diagnostic, 'verified read-only scalar'):
            run(writer)
        self.assertEqual(run(writer.replace('edit n', 'n')), 0)

    def test_concrete_scalar_reads_through_open_inputs(self):
        caller = """import model (keep)
pub fn answer(x:word):word
  invoke keep<word>(x,x)?
  invoke keep<word>(x,37)?
  return x
"""
        generic = "pub fn keep<T>(edit a b:T)\n  return\n"
        method = """fn selected(edit a b:word)
  return
method apply<T>(a b:word) ok = err =
bind apply<word> selected
pub fn keep<T>(edit a b:word)
  invoke apply<T>(a,b)?
pub fn deferred<U>(edit a b:word)
  invoke keep<u32>(a,b)?
"""
        template = "pub fn via<U>(x:word)\n  invoke keep<word>(x,x)?\n"
        fields = dict(path='main.vive', source=caller, entry='answer')
        for model, ty in ((generic, 'T'), (method, 'word')):
            request('api', path='model.vive', source=model + template)
            result = request('run', files={'model.vive': model}, inputs=[91], **fields)
            self.assertEqual(result['observation']['result'], 91)
            swap = model.replace('  return\n', f'  let t:{ty}\n  move a t\n  move b a\n  move t b\n')
            with self.assertRaisesRegex(Diagnostic, 'verified read-only scalar'):
                request('api', path='model.vive', source=swap + template)
            with self.assertRaisesRegex(Diagnostic, 'verified read-only scalar'):
                request('check', files={'model.vive': swap}, **fields)

    def test_fixed_receiver_preserves_open_reads(self):
        library = """record Policy
fn keep<T>(edit a b:T)
  return
fn worker<T>(edit a b:word)
  BODY
method route<P,T>(a b:word) ok = err =
bind route<Policy,_> worker
pub fn via<U>(edit x:word)
  invoke route<Policy,U>(x,x)?
"""
        override = """fn swap(edit a b:word)
  let tmp:word
  move a tmp
  move b a
  move tmp b
bind route<Policy,u32> swap
"""
        for body in ('return', 'invoke keep<word>(a,b)?'):
            source = library.replace('BODY', body)
            request('api', path='model.vive', source=source)
            with self.assertRaisesRegex(Diagnostic, 'verified read-only scalar'):
                request('api', path='model.vive', source=source + override)

    def test_method_effects_and_grants_count_one_public_slot_per_slice(self):
        model = """extern c threadsafe fn flush(id:word) = external_flush effect sync@id
pub record Pair
  first second:word
pub fn via<P>(edit child:mutslice<word>, edit pair:Pair)
  invoke flush(pair.first)?
fn other(edit child:mutslice<word>, edit pair:Pair)
  invoke flush(pair.second)?
bind via<u32> other
pub fn visit<A>(edit child:mutslice<word>, edit pair:Pair)
  permit[sync@pair.first] invoke via<A>(child,pair)?
"""
        child = request('api', path='model.vive', entry='visit', source=model)
        scalar = request('api', path='model.vive', entry='visit', source=model.replace('edit child:mutslice<word>', 'child:word'))
        self.assertEqual(child['bindings'], scalar['bindings'])
        self.assertEqual(child['functions'][0]['requires'], scalar['functions'][0]['requires'])

    def test_method_permissions_follow_repacked_private_fields(self):
        model = """extern c threadsafe fn flush(id:word) = external_flush effect sync@id
record Pair left:word right:word derive copy forget
fn log(edit pair:Pair)
  invoke flush(pair.left)?
method action<T>(pair:Pair) ok = err =
bind action<word> log
fn via<P>(edit x y:word)
  pair := Pair(y, x)
  invoke action<P>(pair)?
pub fn visit<A>(edit x y:word)
  permit[sync@y] invoke via<A>(x, y)?
"""
        buyer = 'import model (visit)\npub fn answer(edit a b:word)\n  invoke visit<word>(a,b)?'
        fields = dict(path='main.vive', source=buyer, entry='answer')
        request('check', files={'model.vive': model}, **fields)
        before = request('api', path='model.vive', source=model, entry='visit')
        renamed = model.replace('left', 'first').replace('right', 'second')
        self.assertEqual(before, request('api', path='model.vive', source=renamed, entry='visit'))
        for changed in (model.replace('Pair(y, x)', 'Pair(x, y)'),
                        model.replace('sync@y', 'sync@x'),
                        model.replace('flush(pair.left)', 'flush(pair.right)')):
            after = request('api', path='model.vive', source=changed, entry='visit')
            self.assertNotEqual(before['fingerprint'], after['fingerprint'])
            with self.assertRaisesRegex(Diagnostic, 'permitted resources'):
                request('check', files={'model.vive': changed}, **fields)

    def test_two_calls_to_the_same_method_keep_their_distinct_worker_duties(self):
        template = """extern c fn host() -> out:word = query
fn foreign():word => host()
fn pick<T>():word => 1
bind pick<u32> foreign
fn via<P>():word => pick<P>()
pub fn visit<A,B>():word !{{spawn}}
  scope
    h := spawn via<{first}>()
    x := await h
    y := via<{last}>()
    return x +% y
"""
        model = template.format(first='A', last='B')
        changed = template.format(first='B', last='A')
        before = request('api', path='model.vive', source=model, entry='visit')
        after = request('api', path='model.vive', source=changed, entry='visit')
        self.assertNotEqual(before['fingerprint'], after['fingerprint'])
        buyer = 'import model (visit)\npub fn answer():word !{spawn} => visit<word,u32>()'
        fields = dict(path='main.vive', source=buyer, entry='answer')
        request('check', files={'model.vive': model}, **fields)
        with self.assertRaisesRegex(Diagnostic, 'threadsafe'):
            request('check', files={'model.vive': changed}, **fields)

    def test_key_supplies_order_through_a_private_helper(self):
        head = 'fn ordered<O:ord>(v:O):word => 0\npub fn visit<K:key>(x:K):word => '
        self.assertEqual(request('api', path='model.vive', source=head + '0'),
                         request('api', path='model.vive', source=head + 'ordered(x)'))

    def test_signature_keeps_declared_bounds_while_a_body_is_unfinished(self):
        fields = dict(path='draft.vive', source='pub fn cast<X:integer,Y:float>(x:X):Y => missing(x)')
        sig, = request('signature', entry='cast', **fields)['signatures']
        self.assertEqual(sig['type_bounds'], {'X': 'integer', 'Y': 'float'})

    def test_imported_value_helpers_preserve_local_frame_names(self):
        fields = dict(path='root.vive', files={
            'helpers.vive': 'pub fn identity(b:bool):bool => b',
        }, source="""import helpers
pub fn surface_link_0(n:word) -> value:word => 42
pub fn run(flag:bool):bool => helpers.identity(flag)
""")
        run = request("run", **fields, entry="run", inputs=[True])["observation"]
        self.assertEqual(run, {"status": "ok", "result": True})
        frame = request("run", **fields, entry="surface_link_0", inputs=[1])["observation"]
        self.assertEqual(frame, {"status": "ok", "result": 42})

    def test_match_returns_the_selected_imported_outcome(self):
        source = """import units as u
fn twice [trap](x:u.N):u.N => x + x
pub fn run(n:u.N):u.N
  match u.bump(n)
    Ok(next) => return twice(next)
    Err(_) => return 0
"""
        for n, expected in [(2, {'status': 'ok', 'result': 6}), (3, {'status': 'trap'}),
                            (7, {'status': 'ok', 'result': 0})]:
            with self.subTest(n=n):
                result = request('run', path=HERE/'fixtures/entry.vive', source=source, entry='run', inputs=[n])
                self.assertEqual(result['observation'], expected)

    def test_float_inputs_keep_rounded_literals_distinct_from_runtime_operands(self):
        seller = """pub fragment Read(place out,n:f32=16777217.0)
  out = n.bits
"""
        app = """import model (Read)
codes Fee = Low=2
fn weight(x:f32):f32 => x
pub fn probe():word
  out := 0
  expand Read(out)
  guard out == 0x4b800000
  expand Read(out,16777216.0)
  guard out == 0x4b800000
  expand Read(out,weight(1.5))
  guard out == 0x3fc00000
  expand Read(out,.(Fee::Low))
  guard out == 0x40000000
  expand Read(out,-0.0)
  return out
"""
        fields = dict(path="app.vive", source=app, files={"model.vive": seller}, entry="probe")
        self.assertEqual(request("run", **fields)["observation"]["result"], 0x80000000)

    def test_imported_bit_count_applies_the_evaluated_mask_and_shift(self):
        path = HERE.parents[2] / "core/std/client.vive"
        for mask, shift, count in (("u32.max", 24, 32),
                                   ("u32.max", 56, 0),
                                   ("word.max", 56, 33)):
            source = ("import bit_count (BitCount)\n"
                      f"instantiate BitCount(ones,({mask} +% 0),({shift} +% 0))\n")
            fields = dict(path=path, source=source, entry="ones")
            self.assertEqual(request("run", **fields, inputs=[0x1ffffffff])["observation"]["result"], count)

    def test_byte_input_keeps_decoded_literals_and_runtime_views_distinct(self):
        app = r"""import model (Add)
pub fn read(src:bytes):word
  value := 0
  expand Add(value)
  expand Add(value,(b"\xc3\xa9"))
  expand Add(value,src)
  return value
"""
        for formal in ("text:bytes", "syntax text"):
            model = f'pub fragment Add(place dst,{formal}="é")\n  dst += word(text[0]) *% 256 +% word(text[1])\n'
            fields = dict(path="app.vive", source=app, files={"model.vive": model}, entry="read")
            got = request("run", **fields, inputs=["hex:0708"])["observation"]["result"]
            self.assertEqual(got, 2 * 0xc3a9 + 0x0708)

    def test_a_supplied_column_keeps_word_width_in_a_default(self):
        for mode, ty, wide in (("syntax", "u8", None), ("syntax", "u16", 256), ("static", "word", 256)):
            book = f"""pub codes Fee columns cost:u8
  At 255
pub fragment Quote(place dst,syntax first,syntax bonus=u8(1),{mode} n=(first +% bonus))
  amount:{ty} := .(n)
  dst = word(amount)
"""
            for term, expected in (("Prices::At.cost", wide), ("word(255)", wide), ("255", 0)):
                app = f"""pub import book (Quote,Fee as Prices)
pub fn probe() -> dst:word
  expand Quote(dst,{term})
"""
                src = dict(path="app.vive", source=app, files={"book.vive": book})
                actual = request("run", entry="probe", **src)["observation"]
                self.assertEqual(actual["status"], "err" if expected is None else "ok")
                self.assertEqual(actual["result"], expected)

    def test_an_unsigned_column_stays_typed_when_it_also_supplies_a_length(self):
        source = """codes Fee columns cost:u8
  At 255
pub fragment Read(place dst,x:word[N],syntax N)
  q:u8 := .(N +% 1)
  dst = word(q) +% x[0]
pub fn probe() -> dst:word
  row:word[255] := ..0
  expand Read(dst,row,Fee::At.cost)
"""
        for operand, status in [("Fee::At.cost", "err"), ("word(255)", "err"), ("255", "ok")]:
            case = dict(path="app.vive", source=source.replace("Fee::At.cost", operand))
            self.assertEqual(request("run", entry="probe", **case)["observation"]["status"], status)

    def test_a_required_catalog_supplies_the_rounded_float_or_byte_default(self):
        app = "pub import book (Quote,Fee as Prices)\npub fn probe() -> dst:word\n  expand Quote(dst,Prices)\n"
        for ty, read, cells in (
            ("bytes", "word(price[0])", [('"a"', 97), (r'b"\x61"', 97), ('"b"', 98)]),
            ("f32", "price.bits & 255", [("1/3", 171), ("2/6", 171), ("1/2", 0)]),
        ):
            offers = []
            for value, expected in cells:
                book = f"""pub codes Fee columns amount:{ty}
  At {value}
pub fragment Quote(place dst,syntax book,price:{ty}=book::At.amount)
  dst = {read}
"""
                src = dict(path="app.vive", source=app, files={"book.vive": book})
                self.assertEqual(request("run", entry="probe", **src)["observation"]["result"], expected)
                offers.append(request("api", **src)["codes"]["Prices"])
            self.assertEqual(offers[0], offers[1])
            self.assertNotEqual(offers[1], offers[2])

    def test_a_supplied_catalog_keeps_its_issuer_and_allows_price_overrides(self):
        book = """pub fragment Quote(place dst,syntax book,syntax member=book::A,n:word=member.amount)
  dst = n
"""
        offers = []
        for issuer, price in (("left", 7), ("left", 8), ("right", 7)):
            rates = f"pub codes Rates columns amount:u8\n  A {price}\n  B 9\n"
            app = f"""pub import {issuer} (Rates as Prices)
pub import seller (Quote)
pub fn probe() -> dst:word
  expand Quote(dst,Prices)
pub fn other() -> dst:word
  expand Quote(dst,Prices,Prices::B)
pub fn mine(n:word) -> dst:word
  expand Quote(dst,Prices,Prices::B,n)
"""
            q = dict(path="app.vive", source=app, files={"seller.vive": book, issuer + ".vive": rates})
            for entry, args, expected in (("probe", [], price), ("other", [], 9), ("mine", [11], 11)):
                self.assertEqual(request("run", entry=entry, inputs=args, **q)["observation"]["result"], expected)
            api = request("api", **q)
            offers.append((api["templates"]["Quote"], api["codes"]["Prices"]))
        for template, prices in offers[1:]:
            self.assertEqual(template, offers[0][0])
            self.assertNotEqual(prices, offers[0][1])

    def test_a_generated_price_default_can_be_overridden_at_runtime(self):
        app = """pub import book (Quote)
pub fn probe():word => Quote()
pub fn mine(n:word):word => Quote(n)
"""
        offers = []
        for price, markup in ((7, 1), (6, 2), (8, 1)):
            book = f"""codes Fee columns amount:u8
  At {price}
family Supply(static fee)
  pub fn Quote(n:word=fee):word => n
instantiate Supply((Fee::At.amount +% {markup}))
"""
            q = dict(path="app.vive", source=app, files={"book.vive": book})
            self.assertEqual(request("run", entry="probe", **q)["observation"]["result"], price + markup)
            self.assertEqual(request("run", entry="mine", inputs=[91], **q)["observation"]["result"], 91)
            offers.append(request("api", **q)["fingerprint"])
        self.assertEqual(offers[0], offers[1])
        self.assertNotEqual(offers[0], offers[2])

    def test_a_catalog_index_keeps_the_width_of_each_operand(self):
        app = "pub import book (Quote)\npub fn probe() -> dst:word\n  expand Quote(dst)\n"
        for operand, value in (('"A".len', 9), ('u8("A".len)', 7),
                               ('b"A".stride', 9), ("nameof(Fee,0).len", 9),
                               ("maskof(Fee,A)", 7), ("maskof(Fee,A:true)", 9)):
            book = f"""codes Fee columns amount:u8
  A 7
  B 9
pub fragment Quote(place dst)
  dst = Fee::amount[(u8(255) +% {operand}) % 255]
"""
            q = dict(path="app.vive", source=app, files={"book.vive": book})
            self.assertEqual(request("run", entry="probe", **q)["observation"]["result"], value)

    def test_a_row_default_can_refuse_in_the_callers_arithmetic_mode(self):
        book = """codes Fee columns amount:u8
  At 7
  Next 9
pub fragment Quote(place dst,i:u8=(255 + 1))
  dst = Fee::amount[i]
"""
        for mode, status, value in (("checked", "err", None), ("wrapping", "ok", 7)):
            app = f"""pub import book (Quote)
pub fn probe [{mode}]() -> dst:word
  expand Quote(dst)
pub fn other [{mode}]() -> dst:word
  expand Quote(dst,1)
"""
            q = dict(path="app.vive", source=app, files={"book.vive": book})
            result = request("run", entry="probe", **q)["observation"]
            self.assertEqual((result["status"], result["result"]), (status, value))
            self.assertEqual(request("run", entry="other", **q)["observation"]["result"], 9)

    def test_a_private_default_binds_the_sellers_price_and_keeps_the_callers_catalog_open(self):
        seller = """import rates
type Fee = u8
codes Fee = At=254
codes Extra = Step=8
fragment Bill(place dst,Fee:u8,syntax Extra,n:u8=.({Fee}::At +% rates.Extra::At +% `Extra`::Step),static width=Fee.bit_width)
  dst = word(n) +% width
pub fragment Quote(place dst,Fee:u8,syntax Extra)
  expand Bill(dst,Fee,Extra)
"""
        app = """pub import book (Quote)
type Fee = u16
codes Fee = At=9
codes Extra = Step=1
pub fn probe():word
  out := 0
  expand Quote(out,3,Extra)
  return out
"""
        q = dict(path="app.vive", files={"book.vive": seller, "rates.vive": "pub codes Extra = At=1\n"})
        self.assertEqual(request("run", source=app, entry="probe", **q)["observation"]["result"], 8)

    def test_integer_defaults_and_worker_arguments_resolve_in_their_own_scope(self):
        seller = """type Digit = u8
pub fragment Append(place out,n:Digit=2)
  out = out *% 10 +% word(n)
"""
        app = """import model (Append)
fn Digit(x:word):u8 => u8(x +% 1)
pub fn read():word
  value := 0
  expand Append(value)
  expand Append(value,Digit(2))
  expand Append(value,.(2))
  return value
"""
        fields = dict(path="app.vive", source=app, files={"model.vive": seller}, entry="read")
        self.assertEqual(request("run", **fields)["observation"]["result"], 232)

    def test_decimal_syntax_can_feed_two_precisions(self):
        source = "import model (Both)\npub fn read():word\n  n := 0\n  expand Both(n)\n  return n\n"
        for text, bits in (("1.00000001", 0x3ff0000002af31dc),
                           ("(1000000010e-9)", 0x3ff0000002af31dc),
                           ("1.00000002", 0x3ff00000055e63b9),
                           ("(-0)", 1 << 63), ("(-0.0)", 1 << 63)):
            model = f"""pub fragment Both(place dst,syntax value={text})
  a:f32 := value
  b:f64 := value
  guard a.bits == {0x80000000 if bits == 1 << 63 else 0x3f800000}
  dst = b.bits
"""
            q = dict(source=source, path="app.vive", files={"model.vive": model}, entry="read")
            self.assertEqual(int(request("run", **q)["observation"]["result"]), bits)

    def test_grouped_syntax_resolves_workers_types_and_shadowed_fields(self):
        seller = """pub fn weight(n:word):word => n +% 1
pub fragment Append(place out,syntax worker,syntax value=(worker(2)))
  out = out *% 10 +% word(value)
"""
        app = """import model (Append,weight as compute)
type weight = u8
record Limits min:word derive copy forget
pub fn read():word
  n := 0
  expand Append(n,compute)
  expand Append(n,compute,(weight(4)))
  expand Append(n,compute,(u8 ((true))))
  u8 := Limits(5)
  expand Append(n,compute,u8.min)
  return n
"""
        q = dict(path="app.vive", source=app, files={"model.vive": seller}, entry="read")
        self.assertEqual(request("run", **q)["observation"]["result"], 3415)

    def test_explicit_place_overrides_leave_the_declared_alias_intact(self):
        for formal, supplied, digit in (("static n=2", 2, "n"),
                                        ("n:word=word(u8(2))", 2, "n"),
                                        ("n:word=word(true)", 1, "n +% 1"),
                                        ("n:i8=-128", -128, "n -% i8.min +% 2")):
            app = f"""pub import digits (Digit)
pub fn read() -> dst:word
  sum := 0
  expand Digit(sum)
  other := 0
  expand Digit(sum,{supplied},other)
  return sum *% 100 +% other
"""
            lib = f"pub fragment Digit(place src,{formal},place dst=src)\n  dst = src *% 10 +% word({digit})\n"
            fields = dict(path="app.vive", source=app, files={"digits.vive": lib})
            self.assertEqual(request("run", **fields, entry="read")["observation"]["result"], 222)
            params = request("api", **fields)["templates"]["Digit"]["parameters"]
            self.assertEqual(params[1]["default"], formal.split("=")[1])
            self.assertEqual(params[2]["default"], "src")

    def test_logical_signature_suggests_a_call_with_an_exact_default(self):
        fields = dict(path='defaults.vive',
                      source='fn step(x:word, n:word=0x123456789abcdef) -> y:word => x ^ n\n')
        sig = request('signature', **fields, entry='step')['signatures'][0]
        mask = 0x123456789abcdef
        self.assertEqual(sig['parameters'][1]['default'], str(mask))
        call = sig['calls'][0]['text']
        fields['source'] += f'pub fn go(x:word):word\n  {call}\n  return y\n'
        result = request('run', **fields, entry='go', inputs=[1])
        self.assertEqual(result['observation']['result'], str(mask ^ 1))

    def test_provider_api_covers_states_and_exposed_frame_slots(self):
        provider = """pub fn spare():word => 4
pub proc idle(%State)
  return
pub frame State data:word held:word
  expose held
  state active held data"""
        buyer = """import provider (State)
pub proc use(out?:word, %State.active) ok(out,%State.active) err(%State.active)
  out = held +% 1
"""
        def api(source, **options):
            return request('api', path='provider.vive', source=source, **options)

        before = api(provider)
        self.assertEqual(api(provider, entry='idle')['frames'], before['frames'])
        self.assertNotIn('frames', api(provider, entry='spare'))
        request('check', path='buyer.vive', source=buyer, files={'provider.vive': provider})
        for changed in (provider.replace('expose held', 'expose data'), provider.replace('active', 'ready')):
            self.assertNotEqual(api(changed)['fingerprint'], before['fingerprint'])
            with self.assertRaises(Diagnostic):
                request('check', path='buyer.vive', source=buyer, files={'provider.vive': changed})

    def test_reexported_layouts_follow_the_selected_procedure(self):
        source = "pub frame State x:word\n  state ready x\npub proc step(%State.ready)\n  return\n"
        files = {"left.vive": source, "right.vive": source.replace("ready", "live")}
        view = dict(path="app.vive", files=files, source="""pub import left (State as A, step as first)
pub import right (State as `B-state`, step as second)
frame Local x:word
""")
        self.assertEqual(set(request("api", **view)["frames"]), {"A", "B-state"})
        second = request("api", **view, entry="second")
        self.assertEqual(set(second["frames"]), {"B-state"})
        self.assertIn("%B-state.live", second["functions"][0]["frame"])
        row, = request("signature", **view, entry="second")["signatures"]
        call = row["calls"][0]["text"].replace(" else refused", "?")
        client = view["source"] + "pub proc use(%`B-state`.live)\n  "
        request("check", **dict(view, source=client + call))
        with self.assertRaisesRegex(Diagnostic, "hyphenated"):
            request("check", **dict(view, source=client + "invoke second(%B-state)?"))
        with self.assertRaises(Diagnostic):
            request("check", path="app.vive", source="import left (State)\n",
                    files={"left.vive": source.replace("pub frame", "frame")})

    def test_mixed_frame_moves_a_word_into_a_vacant_group(self):
        source = """frame Counter n:word
pub proc fill(value:word, %Counter.empty) -> %Counter
  n = move value
pub fn main():word
  value := 42
  let result:word
  invoke fill(value, result)?
  return result
"""
        run = request('run', path='main.vive', source=source, entry='main')
        self.assertEqual(run['observation']['result'], 42)
        masked = source.replace('-> %Counter', 'ok(%Counter) err(=)')
        for marker in ('%Counter.empty', 'ok(%Counter)'):
            malformed = masked.replace(marker, marker.replace('Counter', 'Co unter'))
            with self.assertRaises(Diagnostic):
                request('check', path='main.vive', source=malformed)

    def test_a_public_type_cannot_publish_a_private_frame(self):
        owner = "frame State x:word\npub record State n:word derive copy forget\n"
        client = "import owner (State)\npub proc reveal(%State)\n  return\n"
        with self.assertRaisesRegex(Diagnostic, "conflicts with a frame"):
            request('check', path='client.vive', source=client, files={'owner.vive': owner})

    def test_a_captured_frame_cannot_rebind_a_type_from_the_entry_file(self):
        owner = "import buyer (bump)\npub type State = word\n"
        buyer = "import owner (Ready)\nframe State n:word\n"
        for definition, use in (
                ("pub signature Ready(%State)\n", "pub proc bump:Ready\n  return\n"),
                ("pub family Ready name\n  pub proc name(%State)\n    return\n", "instantiate Ready bump\n")):
            with self.assertRaisesRegex(Diagnostic, "unknown frame"):
                request('check', path='owner.vive', source=owner + definition, files={'buyer.vive': buyer + use})

    def test_shared_frame_spelling_keeps_both_exits(self):
        buyer = """import owner (Ready)
pub proc bump:Ready
  if n == 0
    n = 7
    fail
  n +%= 1
  return
"""
        owner = """import buyer (bump)
frame Counter n:word
  expose n
pub signature Ready(%Counter)
proc advance(%Counter)
  invoke bump(..)?
pub fn caller(value:word):word
  n := value
  if try invoke advance(n)
    return n
  return n +% 100
"""
        fields = dict(path='buyer.vive', source=buyer, files={'owner.vive': owner})
        row, = request('signature', entry='bump', **fields)['signatures']
        call = row['calls'][0]['text']
        fields['source'] += f'proc relay:Ready\n  {call}\n  return\n  refused:\n  fail\n'
        request('check', **fields)
        for masks in ("", " ok(=) err(=)"):
            source = owner.replace("Ready(%Counter)", "Ready(%Counter)" + masks)
            for value, result in ((41, 42), (0, 107)):
                run = request('run', path='owner.vive', source=source, files={'buyer.vive': buyer},
                              entry='caller', inputs=[value])
                self.assertEqual(run['observation']['result'], result)

    def test_signature_for_a_returned_group_member(self):
        source = "signature Input take x:word n:word\nfn bump(..a:Input) -> a.x => a.x +% a.n\n"
        row = request('signature', path='take.vive', source=source, entry='bump')['signatures'][0]
        forms = {call['form']: call['text'] for call in row['calls']}
        for form in ('binding', 'assignment'):
            call = forms[form]
            caller = f"pub fn probe(..a:Input):word\n  {call}\n  return {call.split()[0]}\n"
            run = request('run', path='take.vive', source=source + caller, entry='probe', inputs=[7, 9])
            self.assertEqual(run['observation']['result'], 16)

    def test_conditional_operand_checks_both_arms_and_runs_one(self):
        source = ("import units as u\n"
                  "pub fn run [trap](n d:u.N):u.N => n + (if d == 0 then 1 else 1/d)")
        path = HERE / 'fixtures/entry.vive'
        for inputs, expected in [([6, 0], {'status': 'ok', 'result': 7}),
                                 ([6, 2], {'status': 'ok', 'result': 6}),
                                 ([7, 0], {'status': 'trap'})]:
            with self.subTest(inputs=inputs):
                result = request('run', path=path, source=source, entry='run', inputs=inputs)
                self.assertEqual(result['observation'], expected)
        with self.assertRaises(Diagnostic) as caught:
            request('check', path=path, source=source.replace('then 1', 'then u.E(1)'))
        self.assertEqual(caught.exception.code, 'S_CORE_REJECTED')

    def test_mixed_signatures_preserve_value_contracts_and_logical_calls(self):
        path = HERE.parents[2] / 'core/tests/integration/typed_modules/mixed.vive'
        rows = {s['name']: s for s in request('signature', path=path)['signatures']}
        self.assertEqual(rows['round']['parameters'][0]['type'], 'Temp')
        self.assertEqual(rows['next']['kind'], 'logical')
        call = rows['round']['calls'][0]['text']
        source = path.read_text() + f'\npub fn probe(x:Temp):Temp\n  {call}\n  return result\n'
        result = request('run', path=path, source=source, entry='probe', inputs=[2])
        self.assertEqual(result['observation']['result'], 3)

    def test_public_aliases_keep_their_authority(self):
        fields = dict(path='mixed.vive', files={
            'place.vive': 'pub fn inc(n:word) -> r:word => n +% 1',
            'a.vive': 'pub fn maybe(x:bool):bool !{spawn} => x',
        }, source="""import a as h
import place as p
pub fn run(x:bool):bool !{spawn} => h.maybe(x)
pub fn copy(x:word) -> y:word => x
""")
        rows = {s['name']: s for s in request('signature', **fields)['signatures']}
        self.assertEqual(set(rows), {'run', 'h.maybe', 'p.inc', 'copy'})
        self.assertEqual(rows['h.maybe']['effects'], ['spawn'])
        self.assertEqual(request('signature', **fields, entry='h.maybe')['signatures'], [rows['h.maybe']])

    def test_public_defaults_cannot_capture_same_named_supplier_declarations(self):
        provider = """import rates (read as bool)
type Coin = u8
pub fragment Bill(place dst,place Coin,syntax fee,width:word=Coin.bit_width,charge:word=fee(1))
  dst = width +% charge
"""
        buyer = """import wire (Bill)
record Row bit_width:word derive copy forget
fn cost(n:word):word => n +% 10
pub fn probe() -> dst:word
  row := Row(9)
  expand Bill(dst,row,cost)
"""
        files = {'wire.vive': provider, 'rates.vive': 'pub fn read(n:word):word => n +% 2'}
        fields = dict(path='buyer.vive', source=buyer, files=files)
        self.assertEqual(request('run', entry='probe', **fields)['observation']['result'], 20)
        # A static width would read the supplier's type. Here bool(1)
        # would call the supplier's imported procedure.
        for original, changed in [('width:word', 'static width'), ('fee(1)', 'bool(1)')]:
            files['wire.vive'] = provider.replace(original, changed)
            with self.subTest(changed=changed):
                with self.assertRaises(Diagnostic) as error:
                    request('api', **fields)
                self.assertEqual(error.exception.code, 'S_SYNTAX')

    def test_context_and_run_read_the_same_unsaved_entry_and_import(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'app.vive'
            path.write_text('pub fn old():word => 1')
            files = {'app.vive': 'import helper (value)\npub fn edited():word => value()',
                     'helper.vive': 'pub fn value():word => 12'}
            fields = dict(path=path, files=files, entry='edited')
            self.assertEqual(request('run', **fields)['observation']['result'], 12)
            view = request('authoring-context', **fields, context=True)
            self.assertEqual(view['description']['entry'], 'edited')
            self.assertEqual({Path(f['path']).name: f['source'] for f in view['files']}, files)

            absolute = {str(path): files[path.name], 'helper.vive': files['helper.vive']}
            run = request('run', path=os.path.relpath(path), files=absolute, entry='edited')
            self.assertEqual(run['observation']['result'], 12)
            with self.assertRaises(RuntimeError):
                request('run', path=path, entry='old', source=False)

            link = path.with_name('link.vive')
            link.symlink_to(path)
            broken = dict(path=link, files={link.name: 'pub fn bad():word => missing'})
            fn, = request('authoring-parse', **broken)['functions']
            self.assertEqual(fn['name']['text'], 'bad')
            with self.assertRaises(Diagnostic) as error:
                request('check', **broken)
            self.assertEqual((error.exception.code, error.exception.token.text), ('S_NAME', 'missing'))

    def test_standard_module_query_and_import_ignore_unsaved_project_namesakes(self):
        files = {'std/bit_count.vive': 'pub fn bits_count_ones(n:word):word => 30'}
        fields = dict(inputs=[3], files=files)
        std = request('run', path='std.bit_count', entry='bits_count_ones', **fields)
        self.assertEqual(std['observation']['result'], 2)
        view = request('authoring-context', path='std.bit_count', entry='bits_count_ones', files=files)
        installed = entry_path('std.bit_count', Path.cwd()).read_text()
        self.assertEqual(view['files'][0]['source'], installed)
        self.assertEqual(request('api', path='std.bit_count', source=installed),
                         request('api', path='std.bit_count'))
        source = 'import std.bit_count (bits_count_ones)\npub fn run(n:word):word => bits_count_ones(n)'
        named = request('run', path='entry.vive', source=source, entry='run', **fields)
        self.assertEqual(named['observation']['result'], 2)
        sibling = source.replace('std.bit_count', '"bit_count.vive"')
        edited = request('run', path='std.utf8', source=sibling, entry='run', **fields)
        self.assertEqual(edited['observation']['result'], 2)
        quoted = source.replace('std.bit_count', '"std/bit_count.vive"')
        local = request('run', path='entry.vive', source=quoted, entry='run', **fields)
        self.assertEqual(local['observation']['result'], 30)

    def test_method_selections_quote_each_hyphenated_component(self):
        files = {'shop.vive': 'pub fn `get-item`(x:word):word => x +% 3'}
        pick = 'methods `shop-ref`.`get-item` as `via-now`'
        source = 'import shop as `shop-ref`\n' + pick + '\npub fn main(x:word):word => x.`via-now`()'
        fields = dict(path='app.vive', files=files, entry='main', inputs=[22])
        self.assertEqual(request('run', source=source, **fields)['observation']['result'], 25)
        for key in ('shop-ref', 'get-item', 'via-now'):
            bare = pick.replace(f'`{key}`', key)
            with self.assertRaisesRegex(Diagnostic, 'hyphenated name'):
                request('run', source=source.replace(pick, bare), **fields)

    def test_record_origins_and_disposer_keep_whole_names(self):
        source = """opaque record Leaf value:word
opaque record Boxes `low-a`:Leaf right:Leaf
opaque record Position anchored Leaf value:word
opaque record Left anchored Boxes via `low-a` inner:Position
opaque record Marks paired `low-a` right `low-a`:Position right:Position
fn `drop-it`(value:word)
opaque mobile record Token dispose via `drop-it` value:word
pub fn receipt():word
  using t := Token(9)
  return t.value
"""
        fields = dict(path='receipt.vive', entry='receipt')
        self.assertEqual(request('run', source=source, **fields)['observation']['result'], 9)
        for label in ('via `low-a`', 'paired `low-a`', 'via `drop-it`'):
            bare = source.replace(label, label.replace('`', ''))
            with self.assertRaisesRegex(Diagnostic, 'hyphenated name'):
                request('run', source=bare, **fields)

    def test_integer_binder_keeps_its_quoted_name(self):
        source = """pub fn next<`V-1`:integer>(x:`V-1`):`V-1` => x +% 1
pub fn main():word => next<u8>(255).bits
"""
        fields = dict(path='count.vive', entry='main')
        self.assertEqual(request('run', source=source, **fields)['observation']['result'], 0)
        with self.assertRaisesRegex(Diagnostic, 'hyphenated name'):
            request('run', source=source.replace('<`V-1`:', '<V-1:'), **fields)

    def test_reexported_receiver_keeps_methods_and_their_hidden_result_types(self):
        files = {'model.vive': """domain Count = 0..=9
pub record Item n:word derive copy forget
pub fn Item_count(self:&Item):Count => Count(self.n)
fn Item_private(self:&Item):word => 12
""", 'facade.vive': 'pub import model (Item as Cell)\npub fn answer():word => 1'}
        client = 'import facade (Cell)\npub fn main():word\n  x := Cell(12)\n  return word(x.count())'

        def inspect(**fields):
            return request('api', path='facade.vive', files=files, **fields)

        def observe():
            return request('run', path='client.vive', files=files, source=client)['observation']

        selected = inspect(entry='answer')
        api = inspect()
        self.assertEqual(api['functions'], selected['functions'])
        count, = api['methods']['Cell']
        self.assertEqual(count['name'], 'count')
        self.assertIn('self:ref<Cell>', count['frame'])
        self.assertEqual(api['domains']['model.Count']['bounds'], [0, 9])
        self.assertEqual(observe()['status'], 'err')
        files['model.vive'] = files['model.vive'].replace('=9', '=15')
        wider = inspect()
        self.assertNotEqual(api['fingerprint'], wider['fingerprint'])
        self.assertEqual(observe()['result'], 12)
        files['model.vive'] = files['model.vive'].replace('Item_count', 'Item_size')
        self.assertNotEqual(wider['fingerprint'], inspect()['fingerprint'])
        with self.assertRaises(Diagnostic) as error:
            observe()
        self.assertEqual(error.exception.code, 'S_CALL')
        self.assertEqual(inspect(entry='answer'), selected)

    def test_generic_method_reports_a_hidden_selection_by_receiver_name(self):
        model = """pub record Item n:word derive copy forget
fn hidden<T>(value:&T) -> out:word
  out = 1
pub fn Item_pair<T>(self:&Item, x y:&T) -> out:word !{spawn}
  invoke parallel hidden(x, a) | hidden(y, b) ?
  out = a +% b
"""
        api = request('api', path='facade.vive', files={'model.vive': model},
                      source='pub import model (Item as Cell)')
        pair, = api['methods']['Cell']
        self.assertEqual(pair['type_params'], ['T'])
        calls = [row['procedure'] for row in pair['requires'] if row['kind'] == 'selectedCall']
        self.assertEqual(calls, ['Cell.pair'])

        exported = request('api', path='facade.vive', files={'model.vive': model},
                           source='pub import model (Item as Cell, Item_pair as both)')
        ref, = exported['methods']['Cell']
        worker, = exported['functions']
        self.assertEqual((ref['name'], ref['entry']), ('pair', worker['name']))
        self.assertEqual(worker['name'], 'both')

        shadow = request('api', path='facade.vive', files={'model.vive': model},
                         source='pub import model (Item as T)')
        self.assertIn('self:ref<model.Item>', shadow['methods']['T'][0]['frame'])

    def test_private_import_names_do_not_rename_public_frame_types(self):
        files = {'data.vive': 'pub record Item n:word derive copy forget\n'
                              'pub fn make(n:word):Item => Item(n)'}
        fields = dict(path='root.vive', files=files, source='pub import data (make)')
        original = request('api', **fields)
        fields['source'] += '\nimport data as a (Item as X)'
        self.assertEqual(request('api', **fields), original)
        row, = request('signature', **fields, entry='make')['signatures']
        self.assertEqual(row['success'][0]['type'], 'X')
        fields['source'] = 'pub import data (make, Item as X)'
        public = request('api', **fields)
        self.assertEqual(public['nominals'][0]['name'], 'X')
        self.assertNotEqual(public['fingerprint'], original['fingerprint'])

    def test_host_convention_of_a_reexported_parallel_worker(self):
        files = {'provider.vive': 'pub extern c threadsafe fn fetch(x:word) -> out:word = read_host',
                 'view.vive': 'pub import provider (fetch as get_value)'}
        client = """import view (get_value)
pub fn pair(x y:word) -> out:word !{spawn}
  invoke parallel get_value(x, a) | get_value(y, b) ?
  out = a +% b
"""
        call = dict(path='client.vive', source=client, files=files)
        view = dict(path='view.vive', files=files, entry='get_value')
        api = request('api', **view)
        provider = api['functions'][0]['provider']
        self.assertEqual(provider['mode'], 'threadSafe')
        self.assertEqual(request('check', **call)['core_admission'], 'checked')
        files['provider.vive'] = files['provider.vive'].replace('threadsafe ', '')
        self.assertNotEqual(request('api', **view)['fingerprint'], api['fingerprint'])
        with self.assertRaisesRegex(Diagnostic, 'threadsafe'):
            request('check', **call)

    def test_private_qualifiers_do_not_displace_transitive_api_names(self):
        files = {'data.vive': 'pub record Item n:word derive copy forget\n'
                              'pub fn make(n:word):Item => Item(n)',
                 'mid.vive': 'pub import data (make)'}
        fields = dict(path='root.vive', files=files, source='pub import mid (make)')
        public = request('api', **fields)
        fields['source'] += '\nimport data as a (Item as Q)'
        self.assertEqual(request('api', **fields), public)
        row, = request('signature', **fields, entry='make')['signatures']
        self.assertEqual(row['success'][0]['type'], 'Q')

        fields['source'] = 'pub import mid (make)'
        files['mid.vive'] = 'import data as old\npub fn make(n:word):old.Item => old.make(n)'
        wrapped = request('api', **fields)
        files['mid.vive'] = files['mid.vive'].replace('old', 'other')
        self.assertEqual(request('api', **fields), wrapped)
        files['helpers/data.vive'] = 'pub fn spare():word => 9'
        fields['source'] += '\nimport "helpers/data.vive" as helpers'
        self.assertEqual(request('api', **fields), wrapped)

    def test_reexported_signatures_distinguish_same_named_hidden_types(self):
        files = {}
        for alias, ty in [('a', 'word'), ('b', 'u8')]:
            files[f'{alias}/types.vive'] = (
                f'module types\npub record Item key:{ty} derive copy forget\n'
                f'pub fn make(key:{ty}):Item => Item(key)')
            files[f'{alias}.vive'] = f'pub import "{alias}/types.vive" as model (make)'
        source = 'import a\nimport b'
        rows = request('signature', path='root.vive', files=files, source=source)['signatures']
        self.assertEqual({row['name']: row['success'][0]['type'] for row in rows},
                         {'a.make': 'a.model.Item', 'b.make': 'b.model.Item'})
        exports = 'pub import a (make as first)\npub import b (make as second)'
        api = request('api', path='root.vive', files=files, source=exports)
        self.assertEqual([r['name'] for r in api['nominals']], ['a.model.Item', 'b.model.Item'])
        moved = {path.replace('a/types.vive', 'a/rows.vive'): text.replace('a/types.vive', 'a/rows.vive')
                 for path, text in files.items()}
        shifted = request('api', path='root.vive', files=moved, source=exports)
        self.assertEqual([r['name'] for r in shifted['nominals']], ['a.model.Item', 'b.model.Item'])
        before, after = ({w['name']: w['definition'] for w in report['functions']} for report in (api, shifted))
        self.assertNotEqual(before['first'], after['first'])
        self.assertEqual(before['second'], after['second'])

        files['a/types.vive'] = files['a/types.vive'].replace('module types', 'module z')
        source = 'import a\nimport "b/types.vive" as aa\nimport "b/types.vive" as z'
        row, = request('signature', path='root.vive', files=files, source=source, entry='a.make')['signatures']
        self.assertEqual(row['success'][0]['type'], 'a.model.Item')

    def test_imported_float_defaults_preserve_the_sign_of_zero(self):
        source = "pub import quote (Sample)\npub fn probe() -> dst:word\n  expand Sample(dst)\n"
        offers = []
        for literal, sign in (("0.0", 0), ("-0.0", 1)):
            quote = f"pub fragment Sample(place out, x:f32={literal}, gain:f64=f64(x))\n  out = gain.bits >> 63\n"
            case = dict(path="app.vive", source=source, files={"quote.vive": quote})
            self.assertEqual(request("run", entry="probe", **case)["observation"]["result"], sign)
            offers.append(request("api", **case)["templates"]["Sample"])
        self.assertNotEqual(offers[0], offers[1])

    def test_public_table_shapes_follow_checked_cells_and_hidden_offsets(self):
        files = {'data.vive': """pub static table Keys
  mode 5, code 7
pub table Price
  columns value:f32 count:u16
  0.5 3
pub table labels u8 offsets bounds u16
  "OK"
  ""
"""}
        query = dict(path='root.vive', files=files, source='pub import data (labels as text, Price, Keys)\n'
                    'pub fn read():word => 1')
        before = request('api', **query)
        tables = before['tables']
        self.assertEqual(tables['Keys']['rows'], [['mode', '5'], ['code', '7']])
        self.assertEqual({k: (v['type'], v['length']) for k, v in tables.items() if k != 'Keys'},
                         {'Price::value': ('f32', 1), 'Price::count': ('u16', 1), 'text': ('u8', 2)})
        offsets = tables['text']['offsets']
        self.assertEqual((offsets['type'], offsets['length']), ('u16', 3))
        self.assertNotIn('name', offsets)
        selected = request('api', entry='read', **query)
        files['data.vive'] += '  ""\n'
        after = request('api', **query)
        self.assertNotEqual(before['fingerprint'], after['fingerprint'])
        self.assertEqual(after['tables']['text']['offsets']['length'], 4)
        self.assertEqual(selected, request('api', entry='read', **query))

    def test_physical_call_through_an_imported_interface(self):
        provider = """pub interface Step
  fn get(self:Self):word
fn add(n:word):word => n +% 1
impl Step for word
  get = add
"""
        caller = """import provider (Step as Read)
pub proc next in n:word out?:word ok = out err =
  call Read.get n out else refused
  return ok
refused:
  return err
end
"""
        got = request('run', path='app.vive', source=caller, files={'provider.vive': provider},
                      entry='next', inputs=[3])
        self.assertEqual(got['observation']['result'], 4)

    def test_public_members_retain_code_values_and_interface_order(self):
        head = ('pub codes Priority = Done=7 More=9007199254740993\n'
                'pub interface Pick(self:&Self)\n')
        a, b = '  fn one():word\n', '  fn two(n:u16):word\n'

        def api(text):
            return request('api', path='root.vive', files={'data.vive': text},
                           source='pub import data (Priority as Level, Pick as Choice)')

        before = api(head + a + b)
        self.assertEqual(before['codes']['Level']['members'],
                         [{'name': 'Done', 'value': 7}, {'name': 'More', 'value': '9007199254740993'}])
        self.assertEqual(before['protocols'], {'Choice': ['one', 'two']})
        after = api(head + b + a)
        self.assertEqual(after['functions'], before['functions'])
        self.assertNotEqual(after['fingerprint'], before['fingerprint'])
        self.assertNotEqual(api(head.replace('Done=7', 'Done=8') + a + b)['fingerprint'], before['fingerprint'])

    def test_fragment_captures_follow_the_defining_type_and_public_alias(self):
        files = {'model.vive': """pub type Width = u16
pub fragment Narrow(place dst, input:Width)
  dst = word(input)
pub fragment Default(place dst, syntax U, input:T, syntax T=U)
  dst = word(input)
pub signature Row n:Width
"""}
        fields = dict(path='root.vive', files=files, source='pub import model (Narrow, Default, Row, Width as Size)')
        forms = request('api', **fields)['templates']
        signature, = request('signature', entry='Narrow', **fields)['templates']
        self.assertEqual(forms['Narrow']['parameters'], signature['parameters'])
        self.assertEqual(signature['parameters'][1]['type'], 'Size')
        self.assertEqual(forms['..Row']['parameters'][0]['type'], 'Size')
        self.assertEqual(forms['Default']['parameters'][2]['type'], 'T')
        self.assertEqual(forms['Default']['parameters'][3]['default'], 'U')

        fields['source'] = 'pub import model (Narrow, Default)'
        files['model.vive'] = files['model.vive'].replace('pub type', 'type')
        before = request('api', **fields)
        files['model.vive'] = files['model.vive'].replace('u16', 'u32')
        after = request('api', **fields)
        self.assertEqual(after['aliases']['model.Width']['resolved']['kind'], 'u32')
        self.assertNotEqual(before['fingerprint'], after['fingerprint'])

        files['model.vive'] = 'type T = u8\n' + files['model.vive'].replace('input:T', 'input:&T')
        self.assertEqual(after['aliases'], request('api', **fields)['aliases'])

    def test_a_syntax_parameter_shadows_an_import_in_a_capture_type(self):
        provider = """import first (Item as Keys)
type Box<T> = T
pub fragment Wrapped(place dst, syntax Keys, n:Box<Keys> = 255)
  dst = word(n +% 1)
"""
        files = {"first.vive": "pub type Item = u8", "second.vive": "pub type Item = u16",
                 "other.vive": "pub type Item = u16", "color.vive": provider}
        call = dict(path="app.vive", files=files, entry="run", source="""import color (Wrapped), second as Ink
pub fn run() -> dst:word
  expand Wrapped(dst, Ink.Item)
""")
        self.assertEqual(request("run", **call)["observation"]["result"], 256)
        files["color.vive"] = provider.replace("import first", "import other")
        self.assertEqual(request("run", **call)["observation"]["result"], 256)
        files["second.vive"] = "pub type Item = u8"
        self.assertEqual(request("run", **call)["observation"]["result"], 0)

    def test_signature_roundtrip_keeps_array_count_and_element_bindings(self):
        source = """type `Lane-A` = u8
pub fragment Build(place dst, static count, v:`Lane-A`[count])
  dst = word(v[0] +% 1)
"""
        row, = request("signature", path="app.vive", source=source, entry="Build")["templates"]
        shown = row["parameters"][2]["type"]
        client = source.replace("`Lane-A`[count]", shown) + "pub fn run() -> dst:word\n  expand Build(dst,2,[255,4])"
        call = dict(path="app.vive", entry="run")
        self.assertEqual(request("run", source=client, **call)["observation"]["result"], 0)
        wider = client.replace("`Lane-A` = u8", "`Lane-A` = u16")
        self.assertEqual(request("run", source=wider, **call)["observation"]["result"], 256)
        with self.assertRaises(Diagnostic):
            request("run", source=client.replace("Build(dst,2,", "Build(dst,3,"), **call)

    def test_signature_example_keeps_a_quoted_type_argument(self):
        source = """pub type `Input-T` = u16
pub fn `read-it`<`Input-T`>(arg:`Input-T`):`Input-T` => arg
"""
        row, = request("signature", path="app.vive", source=source, entry="read-it")["signatures"]
        ty = row["parameters"][0]["type"]
        binding = next(c["text"] for c in row["calls"] if c["form"] == "binding")
        client = source + f"pub fn run():word\n  arg:{ty} := 321\n  {binding}\n  return word(result)\n"
        self.assertEqual(request("run", path="app.vive", source=client, entry="run")["observation"]["result"], 321)

    def test_layout_amount_uses_the_supplied_catalog(self):
        calc = """codes A = N=2
pub type Gate_1 = u8
pub type Gate_2 = u16
pub fragment Calculate(place dst,syntax book)
  static for K in [0]
    dst = Gate_{({book}::N+K)}.bit_width
"""
        source = """import calc (Calculate)
pub codes A = N=1
pub fragment Build(place dst)
  expand Calculate(dst,A)
pub fn main() -> dst:word
  expand Build(dst)
"""
        fields = dict(path="app.vive", source=source, files={"calc.vive": calc})
        self.assertEqual(request("run", entry="main", **fields)["observation"]["result"], 8)
        fields["source"] = source.replace("A = N=1", "A = N=2")
        self.assertEqual(request("run", entry="main", **fields)["observation"]["result"], 16)

    def test_grouped_input_preserves_neighboring_layout_selections(self):
        source = """import "a.vive" as Left
import "b.vive" as Right
fragment Add(place dst,syntax n)
  dst = 0
  static for (M,P,J) in [(Left,Cell,1),(Right,Cell,2)]
    dst = (100 *% dst) +% {n} +% sizeof<{M}.{P}_{J}>()
pub fragment Width(place dst)
  expand Add(dst,(1 +% 1))
pub fn read() -> amount:word
  expand Width(amount)
"""
        files = {
            "a.vive": "pub type Cell_1 = u16\npub type Cell_2 = u32\n",
            "b.vive": "pub type Cell_1 = u8\npub type Cell_2 = u64\n",
        }
        fields = dict(path="lib.vive", source=source, files=files)
        # The two iterations contribute 2 + 2 and 2 + 8.
        self.assertEqual(request("run", entry="read", **fields)["observation"]["result"], 410)

    def test_byte_field_selection_keeps_the_imports_of_a_nested_helper(self):
        files = {'formats.vive': 'pub type A = bytes<u16be>\npub type B = bytes<u16le>'}
        app = """pub import lib (Read,L,R)
pub fragment Load(place dst, place src)
  expand Read(dst,src)
pub fn run():word
  raw:u8[2] := [3,5]
  dst := 0
  expand Load(dst,raw)
  return dst
"""
        for first, last, expected in [('A', 'B', 1283), ('B', 'A', 773)]:
            files['lib.vive'] = f'pub import formats ({first} as L,{last} as R)\n' + """fragment Take(place dst, place src, syntax T)
  tmp:bytes := src[..]
  dst = tmp.{T}[0]
pub fragment Read(place dst, place src)
  static for T in [L,R]
    expand Take(dst,src,{T})
"""
            fields = dict(path='app.vive', source=app, files=files)
            self.assertEqual(request('run', entry='run', **fields)['observation']['result'], expected)
            aliases = request('api', **fields)['aliases']
            kinds = {'A': 'bytes<u16be>', 'B': 'bytes<u16le>'}
            self.assertEqual([aliases[k]['resolved']['kind'] for k in ('L', 'R')], [kinds[first], kinds[last]])

    def test_published_field_order_selects_the_type_read_by_the_loop(self):
        files = {"widths.vive": "pub type A = u8\npub type B = u32"}
        reports = []
        for left, right, expected in [("A", "B", 32), ("B", "A", 8)]:
            source = f"import widths (A as Start, {left} as L, {right} as R)\n" + """pub record Plan first:Start second:L last:R derive copy forget
fn width<T:integer>(item:T):word => T.bit_width
pub fragment Each(place dst)
  fields := Plan(0,0,0)
  static for col in Plan(..)
    dst = width(fields.{col})
pub fn run() -> dst:word
  expand Each(dst)
"""
            call = dict(path="app.vive", source=source, files=files, entry="run")
            self.assertEqual(request("run", **call)["observation"]["result"], expected)
            reports.append(request("api", path="app.vive", source=source, files=files)["fingerprint"])
        self.assertNotEqual(*reports)

    def test_fragment_range_requires_a_binding_for_a_syntax_input(self):
        provider = """type Key = u8
pub fragment Give(place dst,syntax put)
  expand put(..)
"""
        app = """import lib (Give)
type Key = u64
fragment Size(place dst,syntax Key)
  dst = sizeof<{Key}>()
pub fn run() -> dst:word
  expand Give(dst,Size)
"""
        def run(lib, client=app):
            return request("run", path="app.vive", source=client, files={"lib.vive": lib},
                           entry="run")["observation"]["result"]

        with self.assertRaisesRegex(Diagnostic, "no visible binding for syntax input 'Key'"):
            run(provider)
        self.assertEqual(run(provider.replace("put(..)", "put(dst,Key)")), 1)
        self.assertEqual(run(provider, app.replace("syntax Key)", "syntax Key=u16)")), 2)
        self.assertEqual(run(provider.replace("syntax put)", "syntax put,syntax Key)"),
                             app.replace("Give(dst,Size)", "Give(dst,Size,u32)")), 4)

    def test_generated_fragment_range_uses_early_syntax_bindings(self):
        provider = """type Key = u8
pub family Make name put
  pub fn name() -> dst:word
    expand put(..)
"""
        app = """import lib (Make)
fragment Size(place dst,syntax Key)
  dst = sizeof<{Key}>()
instantiate Make run Size
"""
        def run(source):
            return request('run', path='app.vive', source=app, files={'lib.vive': source},
                           entry='run')['observation']['result']

        late = provider.replace('    expand', '    static for Key in [u32]\n      expand')
        for source in [provider, late]:
            with self.assertRaisesRegex(Diagnostic, "no visible binding for syntax input 'Key'"):
                run(source)
        self.assertEqual(run(late.replace('put(..)', 'put(dst,Key)')), 4)
        early = provider.replace('  pub fn', '  static for Key in [u16]\n    pub fn')
        self.assertEqual(run(early.replace('    expand', '      expand')), 2)

    def test_caller_selected_helper_can_require_a_forwarded_type(self):
        provider = """pub type Key = u8
type Lane<T> = T
fn get<T>(x:T):T => x
pub fragment Give(place dst, syntax put)
  expand put(dst,%s)
"""
        app = """import lib (Give)
pub import lib (Key)
fragment Store(place dst,v:u8)
  dst = word(v)
fragment Size(place dst,syntax ty)
  dst = sizeof<{ty}>()
pub fn run() -> dst:word
  expand Give(dst,%s)
"""
        for worker, operand in [("Store", "(get<Key>(1))"), ("Size", "Lane<Key>")]:
            with self.subTest(worker=worker):
                source = provider % operand
                files = {"lib.vive": source}
                call = dict(path="app.vive", files=files, source=app % worker)
                self.assertEqual(request("run", entry="run", **call)["observation"]["result"], 1)
                before = request("api", **call)["fingerprint"]
                files["lib.vive"] = source.replace("Key = u8", "Key = u32")
                if worker == "Size":
                    self.assertEqual(request("run", entry="run", **call)["observation"]["result"], 4)
                    wide = request("api", **call)["fingerprint"]
                    self.assertNotEqual(wide, before)
                    files["lib.vive"] = files["lib.vive"].replace("Lane", "Alias")
                    self.assertEqual(request("api", **call)["fingerprint"], wide)
                else:
                    with self.assertRaisesRegex(Diagnostic, "expect(ed|s) u8"):
                        request("run", entry="run", **call)

    def test_a_long_fragment_passes_each_callback_argument_in_order(self):
        source = "pub fragment Give(place dst, syntax visit)\n"
        source += "  expand visit(dst,1)\n" * 64 + "  expand visit(dst,3)\n"
        caller = """import lib (Give)
fragment Accumulate(place dst, static n)
  dst = dst *% word(n) +% 1
pub fn answer():word
  total := 0
  expand Give(total,Accumulate)
  return total
"""
        call = dict(path="app.vive", files={"lib.vive": source}, source=caller, entry="answer")
        self.assertEqual(request("run", **call)["observation"]["result"], 64 * 3 + 1)

    def test_catalog_keywords_and_a_callback_in_one_family(self):
        source = """pub fragment Read(place out)
  out = 7
pub family Make(name,apply)
  pub codes Labels
    expand {name}
  pub static codes Keywords
    (static for)
  pub static table Words
    for name
    static name
  pub fn {name}():word
    codes := fn() -> value:word
      expand apply(value)
    n := codes()
    static for key label in Words
      guard Labels::expand == 0 && Labels::{label} == 1
      n +%= Keywords::{key}
    return n
instantiate Make(entry,Read)
"""
        args = dict(path="entry.vive", source=source, entry="entry")
        self.assertEqual(request("run", **args)["observation"]["result"], 8)
        projected = dict(args, source=source.replace("table Words", "table Words ="))
        self.assertEqual(request("run", **projected)["observation"]["result"], 8)
        words = request("api", path="entry.vive", source=source)["tables"]["Words"]
        self.assertEqual(words["rows"], [["for", "entry"], ["static", "entry"]])

    def test_catalog_selections_have_written_separators(self):
        def read(tag, expression):
            app = f"import fees (Read, Fee)\npub fn main() -> n:word\n  expand Read(n,{tag})\n"
            lib = ("pub codes Fee = Low=2\npub fragment Read(place dst,syntax tag)\n"
                   f"  dst = word({expression})\n")
            result = request("run", path="main.vive", source=app, files={"fees.vive": lib}, entry="main")
            return result["observation"]["result"]

        self.assertEqual(read("Low", "Fee::{tag}.mask"), 4)
        self.assertEqual(read("Fee::Low.mask", "{tag}"), 4)
        with self.assertRaisesRegex(Diagnostic, "one name"):
            read("Low.mask", "Fee::{tag}")
        for tag, expression in [("::Low", "Fee {tag}"), (":Low", "Fee:{tag}"), ("Fee:", "{tag}:Low")]:
            with self.assertRaisesRegex(Diagnostic, "complete selection"):
                read(tag, expression)

    def test_nested_place_bindings_preserve_the_write_target(self):
        source = """fragment Sum(syntax dst,syntax a,syntax b)
  dst[0] = a[0] +% b[0]
fragment Work(place left,place middle,syntax peer)
  static for one in [left]
    static for two in [middle]
      expand Sum(two,one,peer)
pub fn run(left:bytes, edit middle:mutbytes, right:bytes)
  static for `T` in [right]
    expand Work(left,middle,T)
"""
        call = dict(path="main.vive", entry="run", inputs=["hex:11", "hex:22", "hex:44"])
        for peer, result in [("T", 85), ("`T`", 85), ("left", 34)]:
            body = source.replace("middle,T)", f"middle,{peer})")
            self.assertEqual(request("run", source=body, **call)["observation"]["mutableBytes"], [[result]])
            denied = body.replace("edit middle:mutbytes, right:bytes", "middle:bytes, edit right:mutbytes")
            with self.assertRaises(Diagnostic):
                request("run", source=denied, **call)

    def test_a_private_layout_cell_keeps_its_own_source_span(self):
        lib = """import "wire.vive" as N
pub family Read name next
  pub fn name() -> dst:word
    static for (WidthOfEachField,j) in [(N.Cell,{next})]
      type.size dst WidthOfEachField
"""
        app = "import lib (Read)\ninstantiate Read main unused\n"
        pins = []
        for size in (7, 8):
            wire = {"wire.vive": f"pub type Cell = u8[{size}]\n"}
            run = request("run", path="app.vive", source=app, entry="main", files=wire | {"lib.vive": lib})
            self.assertEqual(run["observation"]["result"], size)
            pins.append(request("api", path="lib.vive", source=lib, files=wire)["fingerprint"])
        self.assertEqual(*pins)

    def test_a_quoted_instruction_type_and_a_value_arm_use_their_own_bindings(self):
        files = {"metrics.vive": "pub fn size(x:word,y:word) -> z:word => x +% y\n"}
        call = dict(path="app.vive", files=files, entry="main",
                    source="import lib (Read)\npub fn main() -> dst:word\n  expand Read(dst,A)\n")
        for head, cell, use, result in (
            ("match dst", "Lane_{key}", "type.size(dst,T)", 3),
            ("match dst", "Lane_{key}", "type.size(dst,`item`)", 7),
            ("dst = match dst", "word(8)", "metrics.size(3,item)", 11),
        ):
            other = "0" if head.startswith("dst") else "dst = 0"
            files["lib.vive"] = f"""import metrics as metrics
type T = u8[3]
type Lane_A = u8[7]
pub fragment Read(place dst,syntax key)
  dst = 0
  {head}
    static for item in [{cell}]
      0 => {use}
      _ => {other}
"""
            self.assertEqual(request("run", **call)["observation"]["result"], result)

    def test_layout_queries_bind_quoted_and_bare_column_names_equally(self):
        for read in ("type.size dst `T`", "type.size(dst,`T`)", "dst = sizeof<`T`>()"):
            source = f"""type T = u8[3]
type Cell_A = u8[7]
fragment Read(place dst, syntax key=A)
  static for (T,j) in [(Cell_{{key}},0)]
    static if j == 0
      {read}
pub fn main() -> dst:word
  expand Read(dst)
"""
            def size(text):
                return request("run", path="app.vive", source=text, entry="main")["observation"]["result"]

            self.assertEqual(size(source), 7)
            self.assertEqual(size(source.replace("`T`", "{T}")), 7)
            self.assertEqual(size(source.replace("(T,j)", "(other,j)")), 3)

    def test_an_emitted_worker_can_assemble_its_own_local_places(self):
        body = """pub family Build name
  pub fn name() -> dst:word
    w0 := 1
    w1 := 2
    static for i in ..2
      w{i} = 7
    dst = w0 +% w1
instantiate Build main
"""
        def run(source):
            return request("run", path="app.vive", source=source, entry="main")["observation"]["result"]

        self.assertEqual(run(body), 14)
        explicit = "fragment Set(place x)\n  x = 7\n"
        self.assertEqual(run(explicit + body.replace("w{i} = 7", "expand Set(w{i})")), 14)
        implicit = "fragment Set()\n  static for i in ..2\n    w{i} = 7\n"
        with self.assertRaisesRegex(Diagnostic, "fragment needs an input for 'w0'"):
            run(implicit + body.replace("static for i in ..2\n      w{i} = 7", "expand Set()"))

        forward = """fragment Read(place dst,syntax x)
  dst = x
fragment Relay(place dst,syntax slot)
  expand Read(dst,slot)
pub family Build name
  pub fn name() -> dst:word
    {name}_varying := 7
    expand Relay(dst,{name}_varying)
instantiate Build main
"""
        self.assertEqual(run(forward), 7)
        split = forward.replace("Relay(dst,{name}_varying)", "Relay(dst,name)")
        with self.assertRaisesRegex(Diagnostic, "fragment needs an input for 'main_varying'"):
            run(split.replace("Read(dst,slot)", "Read(dst,{slot}_varying)"))


    def test_a_signed_input_cannot_split_a_generated_type_name(self):
        seller = """type Lane2 = u8
type `Lane-2` = u8
pub family Issue(name,static n)
  pub fn name(x:Lane{n}=255):word => word(x +% 1)
pub fragment Read(place dst,static n)
  x:Lane{n} := 255
  dst = word(x +% 1)
"""
        buyer = """import seller (Issue, Read)
type Lane2 = u16
type `Lane-2` = u16
instantiate Issue(read,2)
pub fn probe():word
  dst := 0
  expand Read(dst,2)
  return dst +% read()
"""
        case = dict(path="buyer.vive", files={"seller.vive": seller}, entry="probe")
        self.assertEqual(request("run", source=buyer, **case)["observation"]["result"], 0)
        for argument in ("read", "dst"):
            with self.subTest(argument=argument), self.assertRaises(Diagnostic):
                request("run", source=buyer.replace(f"{argument},2", f"{argument},-2"), **case)

    def test_split_name_cannot_cast_to_an_unreported_numeric_alias(self):
        lib = """type Rate_1_1 = u8
type Rate_1_2 = word
pub fragment Price(place dst,syntax key)
  dst = 0
  if Rate_{key}_{key}(1)>0
    dst = 2
"""
        app = """import lib (Price)
type Rate_1_2 = word
type Rate = word
pub fn run() -> dst:word
  expand Price(dst,1)
"""
        for provider in (lib, lib.replace("  if", "  static if")):
            call = dict(path="app.vive", files={"lib.vive": provider}, entry="run")
            self.assertEqual(request("run", source=app, **call)["observation"]["result"], 2)
            split = app.replace("Price(dst,1)", "Price(dst,1_2(1)>0&&Rate)")
            with self.assertRaisesRegex(Diagnostic, "joined inputs must form one name"):
                request("run", source=split, **call)

    def test_each_catalog_in_an_arithmetic_argument_keeps_its_scope(self):
        files = {"quote.vive": """import reader as helper
pub codes Fee = Base=2 Spare=3
pub fragment Quote(place dst, syntax selected)
  expand helper.Read(dst,Fee,selected)
""", "reader.vive": """pub codes Fee = Base=6 Spare=7
pub fragment Read(place dst, syntax book, syntax key)
  static total := Fee::Base + {book}::{key}
  dst = word(total)
"""}
        app = """import quote (Quote)
pub import quote (Fee as Price)
pub fn probe() -> dst:word
  expand Quote(dst,Base)
"""
        fields = dict(path="app.vive", source=app, files=files)
        for price in (2, 4):
            files["quote.vive"] = files["quote.vive"].replace("Base=2", f"Base={price}")
            published = request("api", **fields)["codes"]["Price"]["members"]
            self.assertEqual(published[0], {"name": "Base", "value": price})
            self.assertEqual(request("run", entry="probe", **fields)["observation"]["result"], 6 + price)

    def test_two_column_defaults_follow_each_applied_member(self):
        lib = """codes Fee columns cost:u8 tax:u8
  Small 2 3
  Large 3 2
fragment Pair(place dst,syntax selected,static cost=Fee::{selected}.cost,static tax=Fee::{selected}.tax)
  dst = word(cost) *% 10 +% word(tax)
pub fragment Quote(place dst,syntax selected)
  expand Pair(dst,selected)
"""
        app = """import quote (Quote)
pub fn probe():word
  left := 0
  right := 0
  expand Quote(left,Small)
  expand Quote(right,Large)
  return left *% 100 +% right
"""
        fields = dict(path="app.vive", source=app, files={"quote.vive": lib}, entry="probe")
        self.assertEqual(request("run", **fields)["observation"]["result"], 2332)
        fields["files"]["quote.vive"] = lib.replace("Fee", "Local")
        self.assertEqual(request("run", **fields)["observation"]["result"], 2332)
        fields["files"]["quote.vive"] = lib.replace("Small 2 3", "Small 3 2")
        self.assertEqual(request("run", **fields)["observation"]["result"], 3232)

    def test_a_static_branch_selects_only_the_active_supplier(self):
        lib = """codes West = Local=3 Idle=6
codes East = Local=3 Idle=6
pub fragment Quote(place dst, static west)
  static if west
    dst = word(West::Local)
  static else
    dst = word(East::Local)
"""
        app = """import quote (Quote)
pub fn probe() -> dst:word
  expand Quote(dst,true)
"""

        def selected(text, caller):
            query = dict(path="app.vive", source=caller, files={"quote.vive": text}, entry="probe")
            return request("run", **query)["observation"]["result"]

        revised = lib.replace("East = Local=3", "East = Local=8")
        east = app.replace("true", "false")
        self.assertEqual((selected(lib, app), selected(lib, east)), (3, 3))
        self.assertEqual((selected(revised, app), selected(revised, east)), (3, 8))

    def test_a_static_binding_can_read_an_input_and_a_selected_column(self):
        provider = """pub codes Pair_First_Left = Fee=8 Size=1
pub codes Pair_First_Right = Fee=4 Size=1
pub family Read name side
  static for tag in [Left Right]
    static charge := Pair_{side}_{tag}::Fee
    pub fn {name}{tag}(v:word[Pair_{side}_{tag}::Size], fee:word=charge):word => fee +% v[0]
"""
        call = dict(path="app.vive", source="import lib (Read)\ninstantiate Read calc First\n"
                    "pub fn run():word => calcLeft([3])\n", entry="run")
        def read(lib):
            files = {"lib.vive": lib}
            result = request("run", **call, files=files)["observation"]["result"]
            offer = request("api", **dict(call, entry="calcLeft"), files=files)["functions"][0]
            return result, offer["logical"]["defaults"]["fee"]

        result, pin = read(provider)
        self.assertEqual(result, 11)
        self.assertEqual(read(provider.replace("Fee=4", "Fee=5")), (result, pin))
        changed, grant = read(provider.replace("Fee=8", "Fee=16"))
        self.assertEqual(changed, 19)
        self.assertNotEqual(grant, pin)
        with self.assertRaises(Diagnostic):
            read(provider.replace("Fee=8 Size=1", "Fee=8 Size=2"))

    def test_tuple_columns_are_distinct_written_bindings(self):
        source = """fragment Enter(place dst,syntax pairs)
  static for (left,right) in pairs
    dst = word(left) *% 10 +% word(right)
pub fn run() -> dst:word
  expand Enter(dst,[(2,3)])
"""
        call = dict(path="app.vive", entry="run")
        self.assertEqual(request("run", source=source, **call)["observation"]["result"], 23)
        for columns in ("left,`left`", "left,pairs", "left,{right}"):
            with self.assertRaises(Diagnostic):
                request("run", source=source.replace("left,right", columns), **call)

    def test_a_supplied_list_cell_can_start_or_end_a_type_name(self):
        reader = """type Rate_Blue = u8
type Blue_Rate = u8
fragment Width(place dst,syntax key,n:word=key.bit_width)
  dst = n
pub fragment Read(place dst,syntax items)
  static for KEY in items
    expand Width(dst,PICK)
"""
        sender = """import reader (Read)
type Rate_Blue = u16
type Blue_Rate = u16
pub fragment Quote(place dst)
  expand Read(dst,[Blue])
pub fn run() -> dst:word
  expand Quote(dst)
"""
        choices = [('Rate_{KEY}', 'reader.Rate_Blue', 8), ('{KEY}_Rate', 'Blue_Rate', 16)]
        for key in ('item', '`item`'):
            for term, alias, bits in choices:
                files = {'reader.vive': reader.replace('PICK', term).replace('KEY', key)}
                view = request('api', path='lib.vive', source=sender, files=files)
                self.assertNotIn(alias, view.get('aliases', {}))
                changed = request('api', path='lib.vive', source=sender.replace('Rate', 'WidthOf'),
                                  files={'reader.vive': files['reader.vive'].replace('Rate', 'WidthOf')})
                self.assertEqual(view['fingerprint'], changed['fingerprint'])
                run = request('run', path='lib.vive', source=sender, files=files, entry='run')
                self.assertEqual(run['observation']['result'], bits)

    def test_live_input_can_own_a_numeric_member_name(self):
        source = """type Lane = u8
type Byte = u8
type Guard = u8
record Limits max:word derive copy forget
fragment Sum(place dst,first:u8,second:word)
  dst = word(first) + second
pub fragment Read(place dst, Lane:Limits, n:word=Lane.max)
  static if Guard.bit_width == 8
    expand Sum(dst,Byte.max,n)
  static else
    dst = n
pub fn run() -> dst:word
  r := Limits(17)
  expand Read(dst,r)
"""
        call = dict(path="app.vive", entry="run")
        self.assertEqual(request("run", source=source, **call)["observation"]["result"], 272)
        wide = source.replace("Guard = u8", "Guard = u16")
        self.assertEqual(request("run", source=wide, **call)["observation"]["result"], 17)
        with self.assertRaises(Diagnostic):
            request("run", source=source.replace("Byte = u8", "Byte = u16"), **call)

    def test_quoted_list_item_keeps_its_literal_and_assembled_type(self):
        lib = """type Old = u8
type Old_Rate = u8
fragment Width(place dst, syntax key, a:word={key}.bit_width, b:word={key}_Rate.bit_width)
  dst = a *% 100 +% b
pub fragment Read(place dst, syntax list)
  static for item in list
    expand Width(dst,`item`)
"""
        client = """import lib (Read)
type Old = u16
type Old_Rate = u32
pub fn run() -> dst:word
  expand Read(dst,[Old])
"""
        args = dict(path="app.vive", entry="run", source=client)
        for form in ("item", "`item`"):
            files = {"lib.vive": lib.replace("`item`", form)}
            self.assertEqual(request("run", files=files, **args)["observation"]["result"], 1632)

    def test_a_fragment_needs_the_whole_caller_place(self):
        lib = """fragment Store(place slot)
  slot = 99
pub fragment Offer(syntax key)
  static for where in [key]
    expand Store(where)
pub fragment ByStem(syntax stem)
  expand Offer({stem}2)
"""
        app = """import lib (Offer,ByStem)
record Pair left left2:word derive copy forget
pub fn main():word
  right2 := 23
  row := Pair(11,29)
  static for part in [right]
    expand %s
  return right2 +% row.left2
"""
        def result(actual):
            run = request('run', path='app.vive', source=app.replace('%s', actual),
                          files={'lib.vive': lib}, entry='main')
            return run['observation']['result']

        for actual, root in [('right', 'right2'), ('part', 'right2')]:
            with self.subTest(actual=actual), self.assertRaisesRegex(Diagnostic, f"needs an input for '{root}'"):
                result(f'ByStem({actual})')
        with self.assertRaisesRegex(Diagnostic, 'must form one name'):
            result('ByStem(row.left)')
        self.assertEqual(result('Offer({part}2)'), 128)
        self.assertEqual(result('Offer(row.left2)'), 122)

    def test_joined_field_uses_a_written_operator_and_a_bound_place(self):
        source = """fragment Read(place dst, syntax prior, syntax thing, syntax stem, syntax tail,
              n:word=(prior +% thing.{stem}{tail}))
  dst = n
record View extent2:word derive copy forget
pub fn main() -> answer:word
  held := 71
  right2 := View(23)
  expand Read(answer,held,right2,extent,2)
"""
        args = dict(path="app.vive", entry="main")
        self.assertEqual(request("run", source=source, **args)["observation"]["result"], 94)
        for inputs in ("(held +% right),2", "right2,.extent"):
            with self.assertRaises(Diagnostic):
                request("run", source=source.replace("extent,2", inputs), **args)

    def test_a_complete_numeric_operand_keeps_its_literal_syntax(self):
        source = """fragment Read(place dst, n:f32)
  dst = word(f32(12) + n)
pub fn main() -> r:word
  expand Read(r,%s)
"""
        for literal, expected in (("1.5", 13), ("1e+2", 112), ("-1", 11)):
            run = request("run", path="main.vive", source=source % literal, entry="main")
            self.assertEqual(run["observation"]["result"], expected)
        joined = source.replace("n:f32", "syntax sign, syntax count, n:f32={sign}{count}")
        with self.assertRaises(Diagnostic):
            request("run", path="main.vive", source=joined % "-,1", entry="main")

    def test_a_generated_heading_checks_the_enabled_arm(self):
        provider = """pub codes Fee = Slot_A=7
pub family Make name part enabled=0
  pub fn name():word
    static if enabled == 1
      return word(Fee::Slot_{part})
    static else
      return 42
"""
        client = "import lib (Make)\ninstantiate Make Out Missing\npub fn main():word => Out()\n"
        files = {"lib.vive": provider}
        call = dict(path="app.vive", source=client, files=files, entry="main")
        self.assertEqual(request("run", **call)["observation"]["result"], 42)
        files["lib.vive"] = provider.replace("enabled=0", "enabled=1")
        with self.assertRaises(Diagnostic):
            request("run", **call)
        call["source"] = client.replace("Missing", "A")
        self.assertEqual(request("run", **call)["observation"]["result"], 7)

    def test_a_range_keeps_the_supplier_of_its_endpoint(self):
        provider = """pub codes Bound = N=3
pub fragment CountTo(place dst,static end)
  dst = 0
  static for i in 0..end
    dst +%= 1
pub fragment Count(place dst)
  expand CountTo(dst,Bound::N)
"""
        base = "import lib (Count,CountTo)\npub codes Bound = N=5\npub fn run() -> r:word\n  expand %s\n"
        for invocation, value in [("Count(r)", 3), ("CountTo(r,Bound::N)", 5)]:
            call = dict(path="app.vive", source=base % invocation, files={"lib.vive": provider}, entry="run")
            self.assertEqual(request("run", **call)["observation"]["result"], value)

    def test_a_partial_place_keeps_nominal_scope_and_worker_bindings(self):
        lib = """bytefields right2 7 tag:u8@0
pub fragment Read(place dst,syntax name)
  n:word := {name}2.extent
  static for key in [{name}2]
    task := fn({key}:word) -> result:word
      return key
    dst = task(n)
"""
        app = """import lib (Read)
bytefields right2 9 tag:u8@0
record Cursor extent:word derive copy forget
pub fn main() -> answer:word
  right2 := Cursor(23)
  expand Read(answer,right)
"""
        run = request('run', path='app.vive', source=app, files={'lib.vive': lib}, entry='main')
        self.assertEqual(run['observation']['result'], 9)

    def test_forwarding_checks_the_name_and_index_of_a_place(self):
        lib = """fn read(key:word):word => key
pub fragment ByKey(place dst,syntax key)
  dst = read(..)
pub fragment Select(place dst,place items,syntax stem)
  expand ByKey(dst,%s)
"""
        app = """import lib (Select,ByKey)
pub fn main() -> answer:word
  right2 := 1
  data:word[2] := [7,11]
  static for prefix in [right]
    expand %s
"""
        for partial, actual, want, why in [
            ('{stem}2', 'right2', 1, "no visible place 'key'"),
            ('items[{stem}2]', 'data[right2]', 11, "needs an input for 'right2'"),
        ]:
            args = dict(path='app.vive', files={'lib.vive': lib % partial}, entry='main')
            with self.assertRaisesRegex(Diagnostic, why):
                request('run', source=app % 'Select(answer,data,prefix)', **args)
            run = request('run', source=app % f'ByKey(answer,{actual})', **args)
            self.assertEqual(run['observation']['result'], want)

    def test_a_static_copy_can_use_the_new_place_its_helper_declares(self):
        lib = """fragment Issue(syntax name)
  using name := owner.new(1)
  name[0] = 3
fragment Apply(syntax stem,syntax other,syntax target={other}{(0)})
  expand Issue({stem}{(0)})
  target[0] = target[0] +% 1
pub fragment ByStem(syntax stem,syntax other)
  expand Apply(stem,other)
pub fragment Make(syntax stem,syntax target)
  expand Apply(stem,stem,target)
"""
        app = """import lib (Make,ByStem)
pub fn main() -> answer:word
  static expand key in [root next]
    expand ARG
  return root0[0] *% 10 +% next0[0]
"""
        def run(arg):
            return request('run', source=app.replace('ARG', arg), path='app.vive',
                           files={'lib.vive': lib}, entry='main')['observation']['result']

        self.assertEqual(run('ByStem({key},{key})'), 44)
        self.assertEqual(run('Make({key},root0)'), 53)
        with self.assertRaisesRegex(Diagnostic, "needs an input for 'root0'"):
            run('ByStem({key},root)')

    def test_a_fragment_needs_the_whole_name_of_a_lexical_worker(self):
        lib = """pub fragment Run(place dst,syntax call)
  dst = call(0)
pub fragment ByStem(place dst,syntax stem)
  expand Run(dst,{stem}_read)
"""
        app = """import lib (Run,ByStem)
%s
pub fn main() -> answer:word
  held := 23
  row_read := fn(x:word) -> value:word
    return held
  static for name in [row]
    expand %s
"""
        def result(top, arg):
            run = request('run', source=app % (top, arg), path='app.vive',
                          files={'lib.vive': lib}, entry='main')
            return run['observation']['result']

        top = 'fn row_read(x:word):word => 7'
        self.assertEqual(result(top, 'ByStem(answer,name)'), 7)
        self.assertEqual(result(top, 'Run(answer,{name}_read)'), 23)
        with self.assertRaisesRegex(Diagnostic, "pass the whole name 'row_read'"):
            result('', 'ByStem(answer,name)')

    def test_an_imported_write_respects_the_selected_field_loan(self):
        writer = """pub fragment Put(syntax dst)
  dst[0] = 7
fragment CopyByte(syntax src, syntax dst)
  dst[0] = src[0]
pub fragment Transfer(place row, syntax key)
  static for target in [second]
    expand CopyByte(row.{key},row.{target})
"""
        app = """import lib (Put, Transfer)
record Pair first second:u8[2] derive copy forget
fragment Fill(place row)
  static for key in [first]
    expand %s
pub fn run():word
  pair := Pair([1,2],[3,4])
  kept:bytes := pair.%s[..]
  expand Fill(pair)
  return word(pair.%s[0]) * 10 + word(kept[0])
"""
        def run(call, target, loan):
            source = app % (call, loan, target)
            return request("run", path="app.vive", source=source, files={"lib.vive": writer}, entry="run")

        for call, target, other, expected in [
            ("Put(row.{key})", "first", "second", 73),
            ("Transfer(row,key)", "second", "first", 11),
        ]:
            self.assertEqual(run(call, target, other)["observation"]["result"], expected)
            with self.assertRaises(Diagnostic):
                run(call, target, target)

    def test_copy_keeps_a_joined_place_in_a_default(self):
        source = """fragment Copy(place dst, syntax key, syntax prior=key)
  static for target in [dst]
    target[0] = prior[0]
pub fn run(edit Place_A:mutbytes, edit target:mutbytes)
  static for Head in [Place]
    expand Copy(target,{Head}_A)
"""
        call = dict(path="copy.vive", entry="run", inputs=["hex:aa", "hex:bbcc"])
        result = request("run", source=source, **call)
        self.assertEqual(result["observation"]["mutableBytes"], [[170], [170, 204]])
        with self.assertRaisesRegex(Diagnostic, "expected mutbytes"):
            request("run", source=source.replace("edit target:mutbytes", "target:bytes"), **call)

    def test_public_headers_take_whole_names_and_preserve_literal_braces(self):
        source = """type Lane2 = u8
pub fragment Read(place dst, syntax T, width:word=T.bit_width, tag:bytes=b"x{n}")
  dst = width +% tag.len
pub fn probe() -> dst:word
  expand Read(dst,Lane2)
"""
        def run(code):
            return request("run", path="app.vive", source=code, entry="probe")["observation"]["result"]

        self.assertEqual(run(source), 12)
        joined = source.replace("syntax T,", "syntax n, syntax T=Lane{n},").replace("dst,Lane2", "dst,2")
        with self.assertRaisesRegex(Diagnostic, "whole name input"):
            run(joined)
        self.assertEqual(run(joined.replace("pub fragment", "fragment")), 12)

    def test_public_conversion_cannot_call_a_projected_method(self):
        seller = """methods len
fn len(x:u8[2], n:word):word => 29
pub fragment Quote(syntax rows,syntax `u8`=rows.len,syntax amount=(`u8`(1)))
  return amount
"""
        buyer = """import wire (Quote)
fn price(x:word):word => 7
pub fn probe():word
  rows:u8[2] := [1,2]
  expand Quote(rows)
"""
        def run(source, provider):
            return request("run", entry="probe", path="app.vive", source=source,
                           files={"wire.vive": provider})["observation"]["result"]
        for name in ("`u8`", "f32"):
            with self.assertRaisesRegex(Diagnostic, "Public default amount"):
                run(buyer, seller.replace("`u8`", name))
        self.assertEqual(run(buyer, seller.replace("(`u8`(1))", "u8(1)")), 1)
        self.assertEqual(run(buyer, seller.replace("`u8`(1)", "`u8` + 1")), 3)
        required = seller.replace("=rows.len", "")
        self.assertEqual(run(buyer.replace("Quote(rows)", "Quote(rows,price)"), required), 7)
        self.assertEqual(run(buyer.replace("Quote(rows)", "Quote(rows,rows)"),
                             required.replace("`u8`(1)", "`u8`.len + word(`u8`[0])")), 3)

    def test_public_defaults_cannot_select_a_private_byte_layout(self):
        for operand, body, expected in [
            ("amount:word=(x.max.price.stride)", "amount", 2),
            ("amount=x.max", "word(amount.price[0])", 258),
        ]:
            source = f"""packed max price:u16be
pub fragment Read(place dst,syntax x,{operand})
  dst = {body}
pub fn probe() -> dst:word
  data:u8[2] := [1,2]
  expand Read(dst,data)
"""
            with self.assertRaisesRegex(Diagnostic, "Public default amount"):
                request("api", path="app.vive", source=source)
            private = source.replace("pub fragment", "fragment")
            result = request("run", path="app.vive", source=private, entry="probe")
            self.assertEqual(result["observation"]["result"], expected)

    def test_a_catalog_default_cannot_subtract_a_private_layout(self):
        seller = """bytefields Charge 1 fee:u8@0
pub fragment Quote(place dst,syntax book,amount:word=book::Tier-Charge.extent)
  dst = amount
"""
        buyer = """codes Book = Tier=5
import wire (Quote)
pub fn probe() -> dst:word
  expand Quote(dst,Book)
"""
        with self.assertRaisesRegex(Diagnostic, "Public default amount"):
            request("api", path="wire.vive", source=seller)
        seller = seller.replace("amount:word=book::Tier-Charge.extent",
                                "syntax tier=book::`Tier`,amount:word=(tier-1)")
        result = request("run", path="app.vive", source=buyer, entry="probe",
                         files={"wire.vive": seller})
        self.assertEqual(result["observation"]["result"], 4)

    def test_generic_type_cannot_hide_a_trailing_hyphen_in_the_closing_angle(self):
        seller = """type `Lane-` = u8
type Echo<T> = T
pub family Make
  type Small = Echo<`Lane-`>
  pub fn size():word => sizeof<Small>()
"""
        buyer = """type `Lane-` = u16
import wire (Make)
instantiate Make
pub fn probe():word => size()
"""
        def run(source):
            return request("run", entry="probe", path="app.vive", source=buyer,
                           files={"wire.vive": source})["observation"]["result"]
        self.assertEqual(run(seller), 1)
        with self.assertRaisesRegex(Diagnostic, "hyphenated type"):
            run(seller.replace("Echo<`Lane-`>", "Echo<Lane->"))

    def test_quoted_type_keeps_its_issuer_beside_a_computed_count(self):
        seller = """type `Lane-2` = u8
pub fragment Read(place dst,static n=2,x:`Lane-2`=255,grid:u8[n-1]=..0)
  dst = word(x +% 1) +% grid.len
"""
        buyer = """type `Lane-2` = u16
import wire (Read)
pub fn probe() -> dst:word
  expand Read(dst)
"""
        result = request("run", path="app.vive", source=buyer, entry="probe",
                         files={"wire.vive": seller})
        self.assertEqual(result["observation"]["result"], 1)
        for name in ("Lane-2", "Lane-{n}", "`Lane-`{n}"):
            with self.subTest(name=name):
                with self.assertRaises(Diagnostic) as error:
                    request("api", path="wire.vive", source=seller.replace("x:`Lane-2`", "x:" + name))
                self.assertEqual(error.exception.code, "S_SYNTAX")

    def test_a_static_boolean_cannot_supply_a_public_type_constructor(self):
        for ty, expected in (("u8", 0), ("u16", 256)):
            for alias, header, arg in [
                (f"true<A> = Pick<A,{ty}>", "static range=(1 == 1), x:range<u8> = ..0", ""),
                (f"true = {ty}", "syntax array, static T=(1 == 1), x:array<u8,T> = ..0", ",Pick"),
            ]:
                source = f"""record Pick<A,B> n:B derive copy forget
type {alias}
pub fragment Read(place dst, {header})
  dst = word(x.n +% 255 +% 1)
pub fn probe() -> dst:word
  expand Read(dst{arg})
"""
                with self.assertRaisesRegex(Diagnostic, "distinct name"):
                    request("api", path="app.vive", source=source)
                private = source.replace("pub fragment", "fragment")
                result = request("run", path="app.vive", source=private, entry="probe")
                self.assertEqual(result["observation"]["result"], expected)

    def test_a_static_flag_cannot_replace_a_packed_byte_format(self):
        source = """packed true part:u16be
pub fragment Read(place dst,static u16le=true,src:bytes<u16le> = "ab")
  dst = src.part[0]
pub fn probe() -> dst:word
  expand Read(dst)
"""
        with self.assertRaisesRegex(Diagnostic, "distinct name"):
            request("api", path="app.vive", source=source)
        fixed = source.replace("static u16le=true,src:bytes<u16le>", "src:bytes<true>")
        result = request("run", path="app.vive", source=fixed, entry="probe")
        self.assertEqual(result["observation"]["result"], 0x6162)

    def test_literal_type_alias_stays_distinct_from_a_syntax_input(self):
        view = 'pub import hue (Item as T, Build)'
        client = view + '\npub fn run() -> dst:word\n  expand Build(dst,u16)'
        fingerprints = []
        for ty, shown, answer in [('Item', '`T`', 0), ('T', 'T', 256)]:
            provider = f"""pub type Item = u8
pub fragment Build(place dst, syntax T, n:{ty}=255)
  dst = word(n +% 1)
"""
            fields = dict(path='app.vive', files={'hue.vive': provider})
            row, = request('signature', source=view, entry='Build', **fields)['templates']
            self.assertEqual(row['parameters'][2]['type'], shown)
            self.assertEqual(request('run', source=client, entry='run', **fields)['observation']['result'], answer)
            fingerprints.append(request('api', source=view, **fields)['fingerprint'])
        self.assertNotEqual(*fingerprints)

    def test_a_loop_does_not_rebind_an_enclosing_place_type(self):
        source = """type Lane = u16
type Other = u8
pub family Build name
  places: Lane
  places name:Other
  static for Lane in [Other]
    pub fn name(x):word => word(x +% 1)
"""
        app = "import lib (Build)\ninstantiate Build Use"
        args = dict(path="app.vive", files={"lib.vive": source}, source=app, entry="Use")
        worker = request("run", **args, inputs=[255])
        self.assertEqual(worker["observation"]["result"], 256)
        self.assertEqual(set(request("api", **args)["aliases"]), {"lib.Lane"})

    def test_family_default_width_tracks_actual_instantiations(self):
        role = """type Width = u16
places: Width
pub family Typed name
  pub fn name(x):word => word(x)
"""
        literal = role.replace("places: Width\n", "").replace("name(x)", "name(x:Width)")
        default = "pub " + literal.replace("Typed name", "Typed name U T=U").replace("x:Width", "x:T")
        files = {}
        app = "import data (Typed as Copy)\ninstantiate Copy(value_of)"
        call = dict(path="root.vive", files=files, source=app, entry="value_of")
        supplied = app.replace("value_of)", "value_of,data.Width)")
        for source, caller in ((role, app), (literal, app), (default, supplied)):
            call["source"] = caller
            files["data.vive"] = source
            old = request("api", **call)
            with self.assertRaisesRegex(Diagnostic, "outside u16"):
                request("run", **call, inputs=[70000])
            files["data.vive"] = source.replace("u16", "u32")
            self.assertNotEqual(request("api", **call)["fingerprint"], old["fingerprint"])
            self.assertEqual(request("run", **call, inputs=[70000])["observation"]["result"], 70000)

        # A template default binds before the worker introduces its type parameter.
        captured = default.replace("fn name(", "fn name<Width:integer>(")
        generic = captured.replace("x:T", "x:Width")
        use = dict(call, source=supplied + "\npub fn read(x:u16):word => value_of<u8>(x)", entry="read")
        files["data.vive"] = captured
        self.assertEqual(request("run", **use, inputs=[257])["observation"]["result"], 257)
        files["data.vive"] = generic
        with self.assertRaisesRegex(Diagnostic, "expected u8, found u16"):
            request("api", **use)

    def test_template_input_can_count_a_private_catalog(self):
        source = """codes Book_Regions = West=8 East=1
pub family Make name catalog
  pub fn name(v:u8[Book_{catalog}::*.len]):word => v[0]
"""
        files = {"lib.vive": source}
        call = dict(path="app.vive", files=files, source="""import lib (Make)
instantiate Make read Regions
pub fn main():word
  xs:u8[2] := [7,9]
  return read(xs)
""", entry="main")
        self.assertEqual(request("run", **call)["observation"]["result"], 7)
        files["lib.vive"] = source.replace("East=1", "East=1 North=9")
        with self.assertRaisesRegex(Diagnostic, "expected array<u8,3>"):
            request("run", **call)

    def test_generated_worker_selects_catalog_fields_and_prices(self):
        decl = """codes Names columns label:bytes
  First "a"
  Other "b"
table Prices
  columns extra alt:u8
  3 5
pub codes Fee = Base=1
pub family Make name key field
  pub fn name():word
    return Names::{key}.label[0] +% Prices::{field}[0] +% Fee::Base
"""
        files = {"lib.vive": decl}
        call = dict(path="app.vive", files=files, entry="main", source="""import lib (Make)
instantiate Make(read,First,extra)
pub fn main():word => read()
""")
        def result(source=call["source"]):
            return request("run", **dict(call, source=source))["observation"]["result"]

        self.assertEqual(result(), 101)
        self.assertEqual(result(call["source"].replace("First", "Other")), 102)
        self.assertEqual(result(call["source"].replace("extra", "alt")), 103)
        for changed in (decl.replace("First", "Last"), decl.replace("extra", "price")):
            files["lib.vive"] = changed
            with self.assertRaises(Diagnostic):
                request("run", **call)
        files["lib.vive"] = decl.replace("Base=1", "Base=2")
        self.assertEqual(result(), 102)

    def test_a_template_row_can_forward_an_imported_table(self):
        prices = "pub table Price_A u8 offsets End u8\n  7 8\n  9\n"
        decl = """import prices as db
pub fragment Read(place out, syntax key)
  static for source in [db.Price_{key}]
    expand Sum(out,source)
fragment Sum(place out, syntax price)
  total := 0
  for value in price.rows[0]
    total +%= value
  out = total
"""
        files = {"lib.vive": decl, "prices.vive": prices}
        app = "import lib (Read)\npub fn main() -> n:word\n  expand Read(n,A)\n"
        call = dict(path="app.vive", files=files, source=app, entry="main")
        self.assertEqual(request("run", **call)["observation"]["result"], 15)
        files["prices.vive"] = prices.replace(" offsets End u8", "")
        with self.assertRaisesRegex(Diagnostic, "table with offsets"):
            request("run", **call)

    def test_braces_preserve_a_call_qualified_by_a_syntax_input(self):
        lib = """bytefields Row 1 x:u8@0
pub fragment Write(place dst,syntax source)
  {source}.write dst Row.x 7 ?
"""
        plain = request("api", path="lib.vive", source=lib.replace("{source}", "source"))
        self.assertEqual(request("api", path="lib.vive", source=lib), plain)

    def test_statement_fragments_cannot_issue_catalog_rows(self):
        wire = "pub fragment Reply(syntax item)\n  return item\n"
        app = """import wire (Reply)
family Make(name)
  static codes Choices columns price:u8
    return 7
  pub fn {name}(i:word):word
    expand Reply(Choices::price[i])
instantiate Make(run)
"""
        result = request("run", path="app.vive", source=app, entry="run",
                         inputs=[0], files={"wire.vive": wire})
        self.assertEqual(result["observation"]["result"], 7)
        invalid = app.replace("return 7", "expand Reply(7)")
        for source in (invalid, invalid.replace("codes Choices columns price:u8", "table Choices =")):
            with self.assertRaisesRegex(Diagnostic, "write a member row"):
                request("api", path="app.vive", source=source, files={"wire.vive": wire})

    def test_forwarded_column_keeps_its_catalog(self):
        reader = """codes Rates columns fee:f32
  fee 11
pub fragment Read(place out, syntax item)
  out = item[0]
"""
        quote = """import reader (Read)
codes Rates columns fee:u8
  fee 7
pub fragment Quote(place out)
  expand Read(out,Rates::fee)
"""
        files = {"reader.vive": reader, "lib.vive": quote}
        app = "import lib (Quote)\npub fn main() -> n:word\n  expand Quote(n)"
        call = dict(path="app.vive", files=files, source=app, entry="main")
        old = request("api", **call)
        self.assertEqual(request("run", **call)["observation"]["result"], 7)
        files["reader.vive"] = reader.replace("fee:f32", "fee:u8")
        self.assertEqual(request("api", **call), old)
        files["lib.vive"] = quote.replace("fee:u8", "fee:f32")
        with self.assertRaises(Diagnostic):
            request("run", **call)

    def test_membership_and_masks_price_the_selected_catalog(self):
        provider = """codes Ink_Blue = Start=5 Stop=2
pub fragment Check(place dst, syntax kind, syntax key)
  static if %s
    dst = 1
  static else
    dst = 0
"""
        client = """import lib (Check)
codes Ink_Blue = Start=9
pub fn probe() -> dst:word
  expand Check(dst,Blue,Start)
"""
        for test in ["5 in Ink_{kind}::[{key}]", "5 in Ink_{kind}::*",
                     "maskof(Ink_Blue {key}) == 32", "(maskof(Ink_{kind}) & 32) != 0"]:
            with self.subTest(test=test):
                files = {"lib.vive": provider % test}
                call = dict(path="app.vive", source=client, files=files, entry="probe")
                self.assertEqual(request("run", **call)["observation"]["result"], 1)
                files["lib.vive"] = files["lib.vive"].replace("Start=5", "Start=6")
                self.assertEqual(request("run", **call)["observation"]["result"], 0)

    def test_a_callback_receives_each_byte_field_in_column_order(self):
        wire = "pub bytefields A 4 tag:u16le@1\npub bytefields B 4 tag:u16le@2\n"
        lib = """import wire (A as K, B as R)
fragment Give(place dst, syntax op, syntax field)
  expand op(dst,field,500 +% 13)
pub fragment Send(place data, syntax emit)
  static for layout in [K,R]
    expand Give(data,emit,{layout}.tag)
"""
        client = """import lib (Send)
fragment Write(place dst, syntax sink, n:word)
  bytes.write dst sink n ?
pub fn put(edit dst:mutbytes):word
  expand Send(dst,Write)
  return 1
"""
        for order, expected in [("[K,R]", [0, 1, 1, 2]), ("[R,K]", [0, 1, 2, 2])]:
            files = {"wire.vive": wire, "lib.vive": lib.replace("[K,R]", order)}
            call = dict(path="app.vive", source=client, files=files, entry="put")
            result = request("run", **call, inputs=["hex:00000000"])["observation"]
            self.assertEqual(result["mutableBytes"], [expected])

    def test_a_selected_row_keeps_earlier_words_from_each_iteration(self):
        lib = """bytefields Lane_A_X_1 3 tag:u8@0
bytefields Lane_B_Y_0 7 tag:u8@0
bytefields Lane_B_Y_1 8 tag:u8@0
pub fragment Add(place dst,n:word)
  dst = 10 *% dst +% n
fragment Read(place dst,syntax cells,syntax book,syntax phase)
  static for v in cells
    expand Add(dst,Lane_{book}_{v}_{phase}.extent)
pub fragment Choose(place dst)
  dst = 0
  static for n in [0,1]
    static for (code,label,live) in [(A,X,0),(B,Y,1)]
      static if live == 1
        static z := n
        expand Read(dst,[label],code,z)
"""
        app = "import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst)"
        def read(src):
            call = dict(path="app.vive", source=app, files={"lib.vive": src}, entry="probe")
            return request("run", **call)["observation"]["result"]

        self.assertEqual(read(lib), 78)
        self.assertEqual(read(lib.replace("X_1 3", "X_1 5")), 78)
        self.assertEqual(read(lib.replace("Y_0 7", "Y_0 6")), 68)

    def test_a_property_before_the_local_place_keeps_its_type(self):
        src = """pub type Local_A = u32
type Local_B = u64
record State bit_width:word derive copy forget
pub fragment Write(place dst, syntax value)
  dst = value
pub fragment Read(place dst, syntax choices)
  static for k in choices
    expand Write(dst,Local_{k}.bit_width)
    Local_{k} := State(3)
    dst +%= Local_{k}.bit_width
pub fn run() -> dst:word
  expand Read(dst,[A])
"""
        call = dict(path="app.vive")
        self.assertEqual(request("run", entry="run", **call, source=src)["observation"]["result"], 35)
        view = request("api", **call, source=src)["fingerprint"]
        self.assertEqual(request("api", **call, source=src.replace("u64", "u16"))["fingerprint"], view)
        narrow = src.replace("u32", "u16")
        self.assertEqual(request("run", entry="run", **call, source=narrow)["observation"]["result"], 19)
        self.assertNotEqual(request("api", **call, source=narrow)["fingerprint"], view)

    def test_swapping_imported_tuple_prices_changes_the_result(self):
        helper = """fragment Step(place dst, syntax rows)
  static for (left,right) in rows
    dst = word(left) *% 2 +% word(right)
pub fragment Charge(place dst, syntax rows)
  expand Step(dst,rows)
"""
        provider = """import pay (Charge)
codes Tag = A1=3 A2=7 B1=5 B2=11
pub fragment Offer(place dst, static k)
  static for i in [k]
    expand Charge(dst,[(Tag::A{i},Tag::B{i})])
"""
        files = {"pay.vive": helper, "lib.vive": provider}
        call = dict(path="app.vive", files=files, entry="run",
                    source="import lib (Offer)\npub fn run() -> dst:word\n  expand Offer(dst,2)\n")
        self.assertEqual(request("run", **call)["observation"]["result"], 25)
        files["lib.vive"] = provider.replace("A1=3", "A1=4").replace("Tag", "Fees")
        self.assertEqual(request("run", **call)["observation"]["result"], 25)
        files["lib.vive"] = provider.replace("A{i},Tag::B{i}", "B{i},Tag::A{i}")
        self.assertEqual(request("run", **call)["observation"]["result"], 29)

    def test_computed_selector_uses_the_callers_rate_and_the_receivers_price(self):
        pay = """pub codes Tag = Rate=3
pub codes Fee = low1=11 low3=31
pub fragment Charge(place dst, syntax stem, static amount)
  dst = word(amount) + word(Fee::{stem}{(amount / 2)})
"""
        lib = """import pay (Charge)
pub codes Tag = Rate=7
pub fragment Offer(place dst)
  expand Charge(dst,low,Tag::Rate)
"""
        files = {"pay.vive": pay, "lib.vive": lib}
        call = dict(path="app.vive", files=files, entry="run",
                    source="import lib (Offer)\npub fn run() -> dst:word\n  expand Offer(dst)\n")
        self.assertEqual(request("run", **call)["observation"]["result"], 38)
        files["pay.vive"] = pay.replace("Rate=3", "Rate=2").replace("low1=11", "low1=12")
        self.assertEqual(request("run", **call)["observation"]["result"], 38)
        files["lib.vive"] = lib.replace("Tag::Rate)", "pay.Tag::Rate)")
        self.assertEqual(request("run", **call)["observation"]["result"], 14)

    def test_an_indexed_table_argument_keeps_the_precision_of_its_supplier(self):
        get = """table Rates f32
  0.0
pub fragment Get(place dst, syntax value)
  dst = word(value)
"""
        lib = """import reader (Get)
table Rates f64
  16777217.0
pub fragment Read(place dst)
  expand Get(dst,(Rates[0]))
"""
        files = {"reader.vive": get, "lib.vive": lib}
        call = dict(path="app.vive", files=files, entry="run",
                    source="import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)\n")
        self.assertEqual(request("run", **call)["observation"]["result"], 16777217)
        files["lib.vive"] = lib.replace("f64", "f32")
        self.assertEqual(request("run", **call)["observation"]["result"], 16777216)

    def test_inline_type_coordinates_keep_independent_suppliers(self):
        issuer = """codes Rate columns amount:u8
  First 3
  Second 5
pub type Small = u8[Rate::First.amount]
pub family Make(base)
  static for tag shape in [(Item,base[Rate::Second.amount])]
    pub type tag = shape
"""
        buyer = """import issuer (Make,Small)
codes Rate columns amount:u8
  First 7
  Second 11
instantiate Make Small
pub fn run():word => sizeof<Item>()
"""
        call = dict(path="buyer.vive", files={"issuer.vive": issuer}, entry="run")
        self.assertEqual(request("run", source=buyer, **call)["observation"]["result"], 15)
        supplied = buyer.replace("instantiate Make Small", "instantiate Make(u8[Rate::First.amount])")
        self.assertEqual(request("run", source=supplied, **call)["observation"]["result"], 35)
        call["files"]["issuer.vive"] = issuer.replace("  Second 5\n", "")
        with self.assertRaises(Diagnostic):
            request("run", source=supplied, **call)

    def test_generic_declarations_quote_the_head_and_each_parameter(self):
        source = "type `Cell-2`<`T-`> = `T-`[2]\npub fn probe():word => sizeof<`Cell-2`<u8>>()\n"
        call = dict(path="cell.vive", entry="probe")
        self.assertEqual(request("run", source=source, **call)["observation"]["result"], 2)
        for name in ("Cell-2", "T-"):
            with self.assertRaisesRegex(Diagnostic, "hyphenated type name"):
                request("api", source=source.replace(f"`{name}`", name, 1), **call)

    def test_generated_array_keeps_its_quoted_element_and_subtracts_in_the_count(self):
        issuer = """type `Lane-2` = u8
pub family Make
  pub type Cells = `Lane-2`[5-2]
"""
        buyer = """import issuer (Make)
type `Lane-2` = u16
instantiate Make
pub fn run():word => sizeof<Cells>()
"""
        call = dict(path="buyer.vive", source=buyer, files={"issuer.vive": issuer}, entry="run")
        self.assertEqual(request("run", **call)["observation"]["result"], 3)
        call["files"]["issuer.vive"] = issuer.replace("`Lane-2`[", "Lane-2[")
        with self.assertRaises(Diagnostic):
            request("run", **call)

        with self.assertRaises(Diagnostic):
            request("api", path="issuer.vive", source="type `Lane-2` = u8\npub type Cell = Lane-2\n")

    def test_physical_host_fields_bind_their_quoted_type(self):
        source = """pub host `Box-A` item:word
pub proc inspect in value-row:`Box-A` out?:word ok = out err =
  field out value-row `Box-A`.item
  return ok
end
"""
        request("check", path="app.vive", source=source)
        with self.assertRaises(Diagnostic):
            request("check", path="app.vive", source=source.replace("`Box-A`.item", "Box-A.item"))

    def test_template_scope_keeps_physical_lender_names(self):
        source = """pub record `Box-A` item:word
opaque record Position anchored `Box-A` n:word
pub proc choose in value-row:ref<`Box-A`> gate:word found?:ref<word>@value-row ok = found err =
  locals held:Position@value-row
  pack held gate
  unpack held gate
  eq gate 0 ?
  ref.field found value-row item
  return ok
end
"""
        dormant = "pub family Make name\n  pub fn {name}(x:word):word => x\n"
        frame = request("api", path="app.vive", source=source)["functions"]
        self.assertEqual(request("api", path="app.vive", source=source + dormant)["functions"], frame)
        with self.assertRaises(Diagnostic):
            request("api", path="app.vive", source=source.replace("ref<`Box-A`>", "ref<Box-A>"))

    def test_generated_worker_path_reads_coordinates_from_both_catalogs(self):
        issuer = """codes Offer columns at:u8
  First 0
pub family Emit name book
  pub static table {name}
    row.cells[Offer::First.at][{book}::First.at].size
"""
        source = """import lib (Emit)
codes Offer columns at:u8
  First 1
record Box size:word derive copy forget
record Row cells:Box[2][2] derive copy forget
signature: row:Row
instantiate Emit(Fields,Offer)
pub fn run() -> dst:word
  static for key in Fields
    f := fn({key}):word => size
    dst = f(Row([[Box(11),Box(17)],[Box(41),Box(47)]]))
"""
        call = dict(path="app.vive", source=source, files={"lib.vive": issuer})
        self.assertEqual(request("api", **call)["tables"]["Fields"]["rows"], [["row.cells[0][1].size"]])
        self.assertEqual(request("run", entry="run", **call)["observation"]["result"], 17)

    def test_comparisons_and_shift_keep_their_own_call_operands(self):
        source = """fn select(p:bool,q:bool,n:word):word
  if p && q
    return n
  return 0
pub fn run():word
  x := 1
  y := 2
  range := 1
  return select(x<y,range<word(2),y>>(x))
"""
        call = dict(path="compare.vive", source=source, entry="run")
        self.assertEqual(request("run", **call)["observation"]["result"], 1)

    def test_repeating_a_static_integer_keeps_its_worker(self):
        source = """fn gate<T>(v:T):T => v
fn fee(v:u8):u8 => 13
bind gate<u8> fee
pub family Make(static rate=u8(7))
  pub fn issued():u16 => gate(..rate)
instantiate Make
pub fn run():word
  static n := u8(7)
  typed:u16 := gate(..n)
  bare:u16 := gate(..7)
  guard typed == issued()
  return typed.bits + bare.bits
"""
        call = dict(path="repeat.vive", source=source, entry="run")
        self.assertEqual(request("run", **call)["observation"]["result"], 20)

    def test_supplied_negative_is_a_range_bound_and_a_repeated_literal(self):
        source = """pub family Make(static n=-5)
  pub fn exact(value:range<n,n,i16>):word => word(i16(value) + 7)
  pub fn run():word
    item:i8 := .(..n)
    return exact(n) + word(i16(item) + 7) + sizeof<range<n,n,i16>>()
instantiate Make
"""
        call = dict(path="bounded.vive", source=source, entry="run")
        self.assertEqual(request("run", **call)["observation"]["result"], 6)

    def test_negative_cell_cannot_open_a_call_on_the_previous_operand(self):
        for cell in ("i8(-5)", "-5"):
            source = f"""fn sample(v:i8):i8 => v +% 10
pub family Issue(static n={cell})
  pub fn read(sample:i8):word
    items := [sample n sample(n) sample n]
    return items[0].bits + items[2].bits + items[3].bits
instantiate Issue
pub fn run():word => read(3)
"""
            call = dict(path="negative.vive", source=source, entry="run")
            self.assertEqual(request("run", **call)["observation"]["result"], 11)

    def test_bare_negative_row_supplies_a_domain_and_callable_default(self):
        source = """static for low in [-3]
  pub domain Limit = low..0
  pub fn value(x:i8=low):i8 => x +% low
pub fn run():i8 => value()
"""
        call = dict(path="negative.vive", source=source)
        self.assertEqual(request("api", **call)["domains"]["Limit"]["bounds"], [-3, -1])
        self.assertEqual(request("run", entry="run", **call)["observation"]["result"], -6)

    def test_typed_row_supplies_domain_endpoints_and_defaults(self):
        source = """static table Limits
  (word(255), i8(-128))
family Make name
  static for n low in Limits
    pub domain Limit = -n..=n
    pub type Index = range<-n,-low,i16>
    pub record Item value:u8=n bias:u8=-low derive copy forget
    pub fn {name}(extra:i16=-n):word
      item := Item()
      return word(i16(item.value) - extra) +% word(item.bias) +% [sizeof<range<-low,n,i16>>()][0]
instantiate Make total
pub fn run():word => total()
"""
        api = request("api", path="limits.vive", source=source)
        self.assertEqual(api["domains"]["Limit"]["bounds"], [-255, 255])
        self.assertEqual(api["aliases"]["Index"]["resolved"], {"kind": "range<-255,128,i16>"})
        call = dict(path="limits.vive", entry="run")
        self.assertEqual(request("run", source=source, **call)["observation"]["result"], 640)
        for invalid in ("u8(256)", "word(256)"):
            with self.subTest(invalid=invalid), self.assertRaises(Diagnostic):
                request("run", source=source.replace("word(255)", invalid), **call)

    def test_generated_tables_read_siblings_at_their_declaration(self):
        issuer = """codes Rate = At=3
pub family Make name
  pub static table Before
    Rate::At
  pub codes Rate = At=13
  pub static table After
    Rate::At
  static for n in Before
    pub type First = u8[n]
  static for n in After
    pub type {name} = u8[n]
"""
        source = """import issuer (Make)
instantiate Make(Last)
pub fn read():word => 100 * sizeof<First>() + sizeof<Last>()
"""
        call = dict(path="buyer.vive", source=source, files={"issuer.vive": issuer})
        tables = request("api", **call)["tables"]
        self.assertEqual(tables["Before"]["rows"], [["3"]])
        self.assertEqual(tables["After"]["rows"], [["13"]])
        self.assertEqual(request("run", entry="read", **call)["observation"]["result"], 313)

    def test_qualified_catalog_row_index(self):
        files = {"left.vive": "pub codes Rate columns amount:u8\n  At 3\n",
                 "right.vive": "pub codes Rate columns amount:u8\n  At 7\n",
                 "issuer.vive": """import left as Q
pub family Make(k,m=k::At)
  static for ty in [u8[k::At.amount][Q.Rate::At.amount][m.amount]]
    pub type Item = ty
"""}
        for arg, sizes in (("P.Rate", (3, 3, 3)), ("Q.Rate", (7, 3, 7)), ("Q.Rate,P.Rate::At", (7, 3, 3))):
            source = f"import issuer (Make)\nimport left as P\nimport right as Q\ninstantiate Make({arg})\n"
            with self.subTest(arg=arg):
                api = request("api", path="buyer.vive", source=source, files=files)
                item = api["aliases"]["Item"]["resolved"]
                inner = item["element"]
                self.assertEqual((inner["element"]["count"], inner["count"], item["count"]), sizes)

    def test_typed_row_indices_keep_both_issuers(self):
        issuer = """codes Rate columns amount:u8
  At 3
pub family Make other
  static width := word(Rate::At.amount)
  static for ty in [u8[width]]
    pub type Unit = ty
  pub static table Sizes =
    static depth := other::At.amount
    Shape u8[width][depth]
"""
        source = """import issuer (Make)
codes Rate columns amount:u8
  At 7
instantiate Make Rate
static for name ty in Sizes
  pub type name = ty
pub fn read():word => sizeof<Shape>() +% sizeof<Unit>()
"""
        call = dict(path="buyer.vive", source=source, files={"issuer.vive": issuer})
        self.assertEqual(request("api", **call)["tables"]["Sizes"]["rows"], [["Shape", "u8[3][7]"]])
        self.assertEqual(request("run", entry="read", **call)["observation"]["result"], 24)
        for index in ("i8(-1)", "u8(256)"):
            with self.subTest(index=index), self.assertRaises(Diagnostic):
                request("api", path="bad.vive", source=f"pub static table Bad\n  items[{index}]\n")

    def test_named_table_cannot_read_a_later_local_catalog(self):
        table = "pub static table Keys\n  Offer::First\n"
        codes = "codes Offer = First=7\n"
        for extra in ("", "static table Unused =\n  static x := 2\n  x\n"):
            with self.subTest(extra=extra):
                call = dict(path="app.vive")
                with self.assertRaises(Diagnostic):
                    request("api", **call, source=table + codes + extra)
                found = request("api", **call, source=codes + table + extra)
                self.assertEqual(found["tables"]["Keys"]["rows"], [["7"]])

    def test_imported_row_keeps_column_width_and_index(self):
        supplier = """codes Rate columns cost:u8 slot:u8
  At 255 0
pub static table Inputs
  Rate::At.cost values[Rate::At.slot]
"""
        source = """import supplier (Inputs)
codes Rate columns cost:u8 slot:u8
  At 7 1
pub fn read(x:u8) -> out:word
  values := [x,u8(9)]
  static for cost term in Inputs
    out = cost +% term
"""
        out = request("run", path="app.vive", source=source, files={"supplier.vive": supplier}, entry="read", inputs=[1])
        self.assertEqual(out["observation"]["result"], 256)

    def test_quoted_numeric_table_names_stay_distinct_on_import(self):
        for schema, access, expected in (
            ("\n  columns amount:u16\n  19", "::amount[0]", 19),
            (" f32\n  1", "[0].bits", 0x3F800000),
        ):
            with self.subTest(schema=schema):
                seller = f"pub table `Rate-2`{schema}\npub table Rate_2 u8\n  3\n"
                source = f"import seller (`Rate-2` as Price, Rate_2)\npub fn read():word => Price{access} +% Rate_2[0]\n"
                result = request("run", path="app.vive", source=source, files={"seller.vive": seller}, entry="read")
                self.assertEqual(result["observation"]["result"], expected + 3)
                with self.assertRaises(Diagnostic):
                    request("api", path="seller.vive", source=seller.replace("`Rate-2`", "Rate-2"))

    def test_indexed_column_and_local_array_keep_their_own_widths(self):
        source = """table Rates
  columns cost:u8
  255
record Box<T> value:T derive copy forget
pub fn read() -> a b:word
  Rates:u8[1] := [255]
  return word(Box(Rates[0]).value +% 1), Box(Rates::cost[0]).value +% 1
"""
        result = request("run", path="app.vive", source=source, entry="read")
        self.assertEqual(result["observation"]["result"], [0, 256])

    def test_unused_named_table_rejects_unresolved_columns(self):
        for cell in ("row[Offer::First.missing]", "Offer::price[0]"):
            source = f"""codes Offer columns price:u8
  First 3
pub static table Keys
  {cell}
"""
            with self.subTest(cell=cell), self.assertRaises(Diagnostic):
                request("api", path="app.vive", source=source)

    def test_a_forwarded_worker_role_keeps_its_issuer(self):
        sender = """pub record Box<T> size:T derive copy forget
pub record Row<T> cells:Box<T>[2] derive copy forget
pub codes At = first=0
fragment Next(place dst, syntax job, syntax row)
  expand job(dst,{row}.cells[At::first].size)
pub fragment Give(place dst, syntax job, syntax base)
  expand Next(dst,job,{base}[0])
"""
        consumer = """import lib (Give,Box,Row)
signature: rows:Row<u16>[2]
fragment Use(place dst, syntax k)
  f := fn({k} tag:u8):word => word(size -% 1)
  dst = f([Row([Box(0),Box(8)]),Row([Box(4),Box(2)])],0)
pub fragment Read(place dst)
  expand Give(dst,Use,rows)
"""
        files = {"lib.vive": sender, "helper.vive": consumer}
        call = dict(path="app.vive", files=files,
                    source="pub import lib (At)\nimport helper (Read)\npub fn run() -> dst:word\n  expand Read(dst)\n")
        self.assertEqual(request("run", entry="run", **call)["observation"]["result"], 65535)
        before = request("api", **call)["fingerprint"]
        files["lib.vive"] = sender.replace("first=0", "first=1")
        self.assertEqual(request("run", entry="run", **call)["observation"]["result"], 7)
        self.assertNotEqual(request("api", **call)["fingerprint"], before)

    def test_borrowed_signature_and_frame_counts_keep_their_slot(self):
        catalog = "family Prices name\n  pub codes name = Base=4\ninstantiate Prices Fee\n"
        for header, body in [
            ("pub signature Args(left:&u8[%s], right:&u8[%s])",
             "pub fn quote(..Args):word => 9"),
            ("pub frame Args left:&u8[%s] right:&u8[%s]",
             "pub proc quote(%Args, n?:word) ok = n err =\n  set n 9\n  return ok\nend"),
        ]:
            def slots(left, right):
                source = catalog + header % (left, right) + "\n" + body
                view = request("api", path="app.vive", source=source, entry="quote")
                if "frames" in view:
                    return view["frames"]["Args"]["slots"]
                return view["functions"][0]["frame"]

            issued = slots("Fee::Base", "5")
            self.assertEqual(issued, slots("4", "5"))
            self.assertNotEqual(issued, slots("5", "Fee::Base"))

    def test_supplied_static_selectors_quote_each_hyphenated_component(self):
        files = {"lib.vive": "pub variant `Fee-table` = Free | `unit-cost`\n"}
        source = """import lib as Q
pub family Quote(name,bank,key)
  static price := bank::{key}.mask
  pub fn name():word => price
instantiate Quote(probe,Q.`Fee-table`,`unit-cost`)
"""
        call = dict(path="app.vive", files=files, entry="probe")
        self.assertEqual(request("run", source=source, **call)["observation"]["result"], 2)
        for name in ("Fee-table", "unit-cost"):
            with self.assertRaises(Diagnostic):
                request("run", source=source.replace(f"`{name}`", name), **call)

    def test_catalog_selector_uses_a_column_and_a_static_index(self):
        source = """pub codes Rates columns fee:u8
  Day 3
  Night 9
pub fragment Quote(place out, syntax book, syntax column, static key=1)
  out = {book}::{column}[key]
"""
        files = {"lib.vive": source}
        call = dict(path="app.vive", files=files, entry="main", source="""import lib (Quote,Rates)
pub fn main() -> n:word
  expand Quote(n,Rates,fee)
""")
        self.assertEqual(request("run", **call)["observation"]["result"], 9)
        files["lib.vive"] = source.replace("fee:u8", "fee:f32")
        with self.assertRaises(Diagnostic):
            request("run", **call)

    def test_iteration_and_a_scalar_bound_can_select_different_tables(self):
        source = """import "rates.vive" as T
table T u8 offsets End u8
  4 8
fragment Iterate(place out, syntax list)
  n := 0
  for i in (list)[0]..13
    n +%= i
  for v in ((list)[0])
    n +%= v
  out = n
pub fragment Quote(place out)
  expand Iterate(out,T.rows)
"""
        rates = "pub table rows u16\n  11\n"
        files = {"lib.vive": source, "rates.vive": rates}
        call = dict(path="app.vive", files=files, entry="main", source="""import lib (Quote)
pub fn main() -> n:word
  expand Quote(n)
""")
        self.assertEqual(request("run", **call)["observation"]["result"], 35)
        for body, prices in ((source.replace(" offsets End u8", ""), rates),
                             (source, rates.replace("u16", "f32"))):
            files.update({"lib.vive": body, "rates.vive": prices})
            with self.assertRaises(Diagnostic):
                request("run", **call)

    def test_delegated_count_keeps_the_two_catalog_scopes(self):
        price = """import ink (Read, Ink_B as Other)
codes Ink_B = Tag
pub fragment Price(place out, v, syntax shade)
  expand Read(out, v, Ink_{shade}::*.len, Other::*.len)
"""
        a, b = "2*size+extra", "2*extra+size"
        helper = """pub codes Ink_B = Black White Gold
pub fragment Read(place out, v:word[%s], syntax size, syntax extra, n:word=(%s))
  out = n
"""
        files = {"price.vive": price, "ink.vive": helper % (a, a)}
        call = dict(path="main.vive", files=files, entry="answer", source="""import price (Price)
pub fn answer():word
  n := 0
  expand Price(n, [0, 0, 0, 0, 0], B)
  return n
""")
        for expr, expected in ((a, 5), (b, 7)):
            files["ink.vive"] = helper % (a, expr)
            self.assertEqual(request("run", **call)["observation"]["result"], expected)
            files["ink.vive"] = files["ink.vive"].replace("n:word=", "static n=")
            self.assertEqual(request("run", **call)["observation"]["result"], expected)
            template = request("api", path="ink.vive", source=files["ink.vive"])["templates"]["Read"]
            self.assertEqual(template["parameters"][-1]["default"], f"({expr})")
        files["ink.vive"] = helper % (b, a)
        with self.assertRaises(Diagnostic):
            request("run", **call)

    def test_nested_captures_check_the_forwarded_array(self):
        source = """type Item = word
codes Count = Single
fragment First(place out, data:View, syntax View)
  out = data[0]
fragment Sized(place out, rows, syntax T, syntax N)
  expand First out rows T[N]
pub fragment Read(place out, rows)
  expand Sized out rows Item Count::*.len
"""
        files = {"data.vive": source}
        call = dict(path="root.vive", files=files, entry="answer", source="""import data (Read)
pub fn answer():word
  n := 0
  expand Read n [7]
  return n
""")
        self.assertEqual(request("run", **call)["observation"]["result"], 7)
        for old, new in (("Single", "Single More"), ("= word", "= u8"), ("data:View", "static data")):
            files["data.vive"] = source.replace(old, new)
            with self.assertRaises(Diagnostic):
                request("run", **call)

    def test_family_reports_the_default_its_client_uses(self):
        source = """signature Header(n:word=99):word
pub family Build name
  signature Header(n:word=7):word
  pub fn name:Header => n
"""
        files = {"data.vive": source}
        app = "import data (Build)\ninstantiate Build calc\npub fn answer():word => calc()\n"
        call = dict(path="root.vive", files=files, source=app)
        shadow = source.replace("=99", "=3").replace("=> n", "=> n +% 0")
        for body, default in ((source, 7), (shadow, 7), (source.replace("=7", "=9"), 9)):
            files["data.vive"] = body
            calc, = request("api", entry="calc", **call)["functions"]
            self.assertEqual(calc["logical"]["defaults"]["n"], str(default))
            self.assertEqual(request("run", entry="answer", **call)["observation"]["result"], default)
        files["data.vive"] = source.replace("=7", "")
        with self.assertRaises(Diagnostic):
            request("run", entry="answer", **call)

    def test_client_can_splice_a_signature_issued_without_a_worker(self):
        source = """codes Fee = Base=300 Idle=2
pub family Build name
  static rate := Fee::Base
  static for suffix in [A B]
    signature {name}{suffix}(x:word=rate)
"""
        app = """import data (Build)
instantiate Build Args
pub fn read(..ArgsA):word => x
pub fn answer():word => read()
"""
        files = {"data.vive": source}
        call = dict(path="root.vive", files=files, source=app, entry="answer")
        self.assertEqual(request("run", **call)["observation"]["result"], 300)

        def default():
            reader = request("api", **dict(call, entry="read"))["functions"][0]
            return reader["logical"]["defaults"]["x"]

        self.assertEqual(default(), "300")
        files["data.vive"] = source.replace("Idle=2", "Idle=9").replace("[A B]", "[A C]")
        self.assertEqual(default(), "300")
        files["data.vive"] = source.replace("Base=300", "Base=310")
        self.assertEqual(default(), "310")
        self.assertEqual(request("run", **call)["observation"]["result"], 310)
        for old, new in (("=rate", ""), ("[A B]", "[B]")):
            files["data.vive"] = source.replace(old, new)
            with self.assertRaises(Diagnostic):
                request("run", **call)

    def test_generated_frame_slot_order_affects_a_positional_call(self):
        src = """pub family Build name
  pub frame {name} n:word x:word
    expose n x
    state ready n x
    state idle n
"""
        app = """import data (Build)
instantiate Build Counter
proc fill(%Counter.empty) -> %Counter.ready
  n = 42
  x = 3
pub fn answer():word
  let first:word
  let second:word
  invoke fill(first, second)?
  return first
"""
        call = dict(path="root.vive", files={"data.vive": src}, source=app)
        before = request("api", **call)["frames"]["Counter"]["exposed"]
        self.assertEqual(request("run", entry="answer", **call)["observation"]["result"], 42)
        call["files"]["data.vive"] = src.replace("idle n", "idle x")
        self.assertEqual(request("api", **call)["frames"]["Counter"]["exposed"], before)
        call["files"]["data.vive"] = src.replace("n:word x:word", "x:word n:word")
        self.assertEqual(request("run", entry="answer", **call)["observation"]["result"], 3)
        self.assertNotEqual(request("api", **call)["frames"]["Counter"]["exposed"], before)

    def test_generated_method_binding_selects_a_private_type(self):
        source = """type Width = word
pub family Build name
  method {name}<T>(result?:word) ok result err -
  bind {name}<Width> value
fn value():word => 42
"""
        files = {"data.vive": source}
        app = "import data (Build)\ninstantiate Build Pick\npub fn answer():word => Pick<word>()"
        call = dict(path="root.vive", files=files, source=app, entry="answer")
        self.assertEqual(request("run", **call)["observation"]["result"], 42)
        for old, new in (("Width = word", "Width = u8"), ("  bind {name}<Width> value\n", "")):
            files["data.vive"] = source.replace(old, new)
            with self.assertRaises(Diagnostic):
                request("run", **call)

    def test_generated_field_and_input_names_retain_their_placeholders(self):
        source = """pub family Build name tag
  pub record {name} {tag}_size:word derive copy forget
  pub fn read({tag}_size:word):word => {tag}_size
"""
        files = {"data.vive": source}
        call = dict(path="root.vive", files=files, entry="answer", source="""import data (Build)
instantiate Build Cell row
pub fn answer():word
  item := Cell(42)
  row_size := item.row_size
  return read(..)
""")
        self.assertEqual(request("run", **call)["observation"]["result"], 42)
        for kind in ("record", "fn"):
            files["data.vive"] = "".join(
                row.replace("{tag}_size", "tag_size") if kind in row else row
                for row in source.splitlines(True))
            with self.assertRaises(Diagnostic):
                request("run", **call)

    def test_family_exports_a_constructor_with_a_private_field_type(self):
        source = """type Width = word
pub family Build name
  pub record {name} n:Width=300 derive copy forget
"""
        files = {"data.vive": source}
        call = dict(path="root.vive", files=files, source="""import data (Build)
instantiate Build Cell
pub fn answer():word
  x := Cell()
  return word(x.n)
""")
        for default in (300, 310):
            files["data.vive"] = source.replace("=300", f"={default}")
            cell, = request("api", **call)["nominals"]
            self.assertEqual(cell["fieldDefaults"]["n"], str(default))
            self.assertEqual(request("run", entry="answer", **call)["observation"]["result"], default)
        for edit in (source.replace("=300", ""), source.replace("word", "u8")):
            files["data.vive"] = edit
            with self.assertRaises(Diagnostic):
                request("run", entry="answer", **call)

    def test_stored_worker_keeps_the_supplier_of_each_type_argument(self):
        owner = """pub type Lane = u8
interface Pick<T>
  fn get(self:&Self,x:T):T
pub fragment Build(place dst,syntax items) local f
  static for key in items
    using f:Pick<{key}> := fn => x -% 1
    dst = word(f.get(0))
"""
        client = """import owner (Build, Lane as Byte)
pub type Lane = u16
pub fn run() -> dst:word
  expand Build(dst,[Lane])
"""
        def run(source):
            call = request("run", source=source, path="main.vive",
                           files={"owner.vive": owner}, entry="run")
            return call["observation"]["result"]

        self.assertEqual(run(client), 65535)
        self.assertEqual(run(client.replace("[Lane]", "[Byte]")), 255)
        call = dict(path="main.vive", files={"owner.vive": owner})
        wide = request("api", source=client, **call)
        narrow = request("api", source=client.replace("u16", "u8"), **call)
        self.assertNotEqual(wide["fingerprint"], narrow["fingerprint"])
        with self.assertRaises(Diagnostic):
            run(client.replace("pub type Lane = u16", ""))

    def test_selected_workers_keep_their_names_and_private_types(self):
        source = """type Width = word
pub family Build name
  static for suffix T in [A Width, B u8]
    pub fn {name}{suffix}(n:T):word => word(n)
"""
        files = {"data.vive": source}
        call = dict(path="root.vive", files=files, entry="answer", source="""import data (Build)
instantiate Build calc
pub fn answer():word => calcA(300)
""")
        before = request("api", **call)["fingerprint"]
        self.assertEqual(request("run", **call)["observation"]["result"], 300)
        files["data.vive"] = source.replace("suffix T in [A Width, B u8]", "(suffix,T) in [(A,Width), (B,u32)]")
        self.assertEqual(request("api", **call)["fingerprint"], before)
        self.assertEqual(request("run", **call)["observation"]["result"], 300)
        for edit in (source.replace("A Width, ", ""), source.replace("= word", "= u8"),
                     source.replace("{name}{suffix}", "namesuffix")):
            files["data.vive"] = edit
            with self.assertRaises(Diagnostic):
                request("run", **call)

    def test_column_owner_can_share_an_import_name(self):
        files = {'data.vive': 'pub table Numbers u8\n  11 17\n'}
        args = dict(path='root.vive', files=files, entry='answer')
        for book in ['table q\n  columns cost:u8\n  6\n  9\n',
                     'codes q columns cost:u8\n  Low 6\n  High 9\n']:
            source = 'import data as q\n' + book + 'pub fn answer():word => q.Numbers[1] +% q::cost[1]\n'
            self.assertEqual(request('run', source=source, **args)['observation']['result'], 26)
            namesake = source.replace('cost', 'Numbers')
            self.assertEqual(request('run', source=namesake, **args)['observation']['result'], 26)
            with self.assertRaisesRegex(Diagnostic, 'unknown column'):
                request('run', source=source.replace('q.Numbers', 'q::Numbers'), **args)

    def test_a_missing_private_column_cannot_select_a_callers_codes(self):
        source = """import writer (Write)
codes Offsets columns at:u8
  First 1
pub fn editBytes(edit dst:mutbytes):word
  expand Write(dst)
  return 7
"""
        provider = """table Offsets
  columns at:u8
  0
pub fragment Write(place dst)
  dst.u8[@Offsets::at[0]] = 71
"""
        args = dict(path='root.vive', source=source, entry='editBytes', inputs=['hex:aabb'])
        result = request('run', files={'writer.vive': provider}, **args)
        self.assertEqual(result['observation']['mutableBytes'], [[71, 187]])
        with self.assertRaisesRegex(Diagnostic, "unknown column 'Offsets::at'"):
            request('run', files={'writer.vive': provider.replace('at:u8', 'fee:u8')}, **args)

    def test_closed_method_calls_hide_private_worker_bindings(self):
        source = """method choose<T>(read x:T, out?:word) ok = out err =
family Price name kind n
  fn name(x:kind):word => n
instantiate Price(large,word,3)
instantiate Price(small,u8,5)
bind choose<word> large
bind choose<u8> small
fn via<T>(x:T):word => choose<T>(x)
pub fn amount():word => via<word>(0) *% 10 +% via<u8>(u8(0))
"""

        def selected(text):
            return request("api", path="price.vive", source=text, entry="amount")["functions"][0]

        relay = selected(source)
        self.assertEqual(relay, selected(source.replace("large", "helper")))
        direct = source.replace("via<word>", "choose<word>").replace("via<u8>", "choose<u8>")
        self.assertEqual(relay, selected(direct))
        self.assertEqual(request("run", path="price.vive", source=source, entry="amount")["observation"]["result"], 35)

        issued = source.replace("fn via<T>(x:T):word => choose<T>(x)", """family Relay name
  fn name<T>(x:T):word => choose<T>(x)
instantiate Relay(via)""")
        self.assertEqual(relay, selected(issued))

    def test_inactive_fragment_calls_do_not_select_the_callback(self):
        fragments = """codes Fee = Low=2
fragment First(place dst,static n=Fee::Low)
  dst +%= word(n)
fragment Second(place dst)
  dst +%= 5
fragment Relay(place dst,syntax target)
  expand target(dst)
"""
        quote = """pub fragment Quote(place dst,syntax actor)
  static if false
    expand Relay(dst,actor)
pub fn read() -> dst:word
  dst = 7
  expand Quote(dst,First)
"""
        issued = """pub family Quote name supplied actor=supplied
  pub fn name() -> dst:word
    dst = 7
    static if false
      expand Relay(dst,actor)
instantiate Quote(read,First)
"""
        def inspect(source, **options):
            return request("api", path="app.vive", source=source, **options)["functions"][0]

        def imported(provider, alias):
            loop = f"static for op in [{alias}.First]\n  instantiate Quote(read,op)"
            source = f"import {provider} as {alias}\n" + fragments + issued.replace("instantiate Quote(read,First)", loop)
            return inspect(source, files={f"{provider}.vive": "pub fragment First(place dst)\n  dst = 8\n"})

        bound = imported("east", "jobs")
        self.assertEqual(bound, imported("east", "other"))
        self.assertEqual(bound, imported("west", "jobs"))

        private = quote.replace("pub fragment", "fragment")
        for body in (quote, private, issued):
            source = fragments + body
            dormant = inspect(source)
            self.assertEqual(dormant, inspect(source.replace("Relay(dst,actor)", "actor(dst)")))
            via_default = source.replace("fragment Relay(place dst,syntax target)",
                                         "pub fragment Relay(place dst,syntax actual,syntax target=actual)")
            self.assertEqual(dormant, inspect(via_default))
            self.assertEqual(dormant, inspect(source.replace("Low=2", "Low=9")))
            switched = inspect(source.replace(",First)", ",Second)"))
            self.assertEqual(dormant, switched)
            result = request("run", path="app.vive", source=source, entry="read")
            self.assertEqual(result["observation"]["result"], 7)

        relay = fragments.replace("syntax target)", "syntax supplied,syntax target=supplied)")
        for body in (quote, issued):
            active = relay + body.replace("static if false", "static if true")
            nested = active.replace("expand target(dst)", """expand End(dst,target)
fragment End(place dst,syntax leaf)
  expand leaf(dst)""")
            for source in (active, nested):
                run = request("run", path="app.vive", source=source, entry="read")
                self.assertEqual(run["observation"]["result"], 9)

    def test_hidden_group_member_cannot_shadow_a_worker_slot(self):
        for body in ("\n    n = value", "\n    get := fn():word => value\n    n = get()",
                     " ok = err =\n    set n value\n    return ok\n  end"):
            for picked, result in (("x", 7), ("y", 9)):
                owner = f"""import worker (bump)
pub frame Cell {picked}:word n:word
  expose n
proc relay(%Cell,first:word,last:word)
  invoke bump(%Cell,first,last)?
pub fn probe():word
  {picked} := 3
  n := 5
  first := 7
  last := 9
  invoke relay({picked},n,first,last)?
  return n
"""
                worker = f"""import layout (Cell)
pub family Make name value
  pub proc name(%Cell,x:word,y:word){body}
instantiate Make(bump,{picked})
"""
                reply = request("run", path="layout.vive", source=owner, entry="probe",
                                files={"worker.vive": worker})
                self.assertEqual(reply["observation"]["result"], result)

    def test_a_refused_writer_preserves_the_first_selected_edit(self):
        for operation in ("put(edit {})", "invoke put({})?"):
            for first, second, result in [("a", "b", 72), ("b", "a", 17)]:
                src = f"""fn put(edit dst:word)
  dst = 7
pub fragment Set(place a,place b,gate:word)
  {operation.format(first)}
  guard gate == 1
  {operation.format(second)}
fn change(edit x:word,edit y:word,enabled:word)
  expand Set(x,y,enabled)
pub fn probe():word
  x := 1
  y := 2
  if try change(edit x,edit y,0) return 0
  return x *% 10 +% y
"""
                reply = request("run", path="app.vive", source=src, entry="probe")
                self.assertEqual(reply["observation"]["result"], result)

    def test_fragment_values_keep_the_selected_worker_slot(self):
        src = """fragment Copy(place dst,v:word)
  dst = v
fragment Relay(place dst,syntax v,syntax action)
  expand action(dst,v)
pub family Emit name action
  pub fn name(left right:word) -> dst:word
    expand action(dst,left)
instantiate Emit(read,Copy)
"""
        for call, result in [("action(dst,left)", 1), ("Relay(dst,left,action)", 1),
                             ("action(dst,right)", 2)]:
            case = dict(path="app.vive", source=src.replace("action(dst,left)", call))
            self.assertEqual(request("run", entry="read", inputs=[1, 2], **case)["observation"]["result"], result)

    def test_private_row_copies_keep_the_original_callback_binding(self):
        def worker(name, action):
            return f"""  pub fn {name}():word
    x := 3
    expand {action}(x)
    return x
"""

        def selected(body, actor):
            source = f"""fragment Bump(place dst)
  dst +%= 1
fragment Double(place dst)
  dst *%= 2
pub family Build title actor
{body}instantiate Build(run,{actor})
"""
            return request("run", path="app.vive", source=source, entry="run")["observation"]["result"]

        copy = "  static for name _ op in [(title,0,actor)]\n" + textwrap.indent(worker("name", "op"), "  ")
        for actor, result in (("Bump", 4), ("Double", 6)):
            self.assertEqual(selected(worker("title", "actor"), actor), result)
            self.assertEqual(selected(copy, actor), result)

    def test_instantiating_a_row_tracks_the_family_behind_an_import_alias(self):
        def selection(alias, slot="left"):
            source = f"""import lib as first
import lib as second
static for left right in [({alias}.Make,first.Other)]
  static for selected in [{slot}]
    instantiate selected(run)
pub fn result():word => run()
"""
            files = {"lib.vive": """pub family Make name
  pub fn name(n:word=5):word => n
pub family Other name
  pub fn name(n:word=7):word => n
"""}
            call = dict(path="app.vive", source=source, files=files)
            value = request("run", entry="result", **call)["observation"]["result"]
            self.assertEqual(value, 5 if slot == "left" else 7)
            return request("api", **call)["functions"]

        left = selection("first")
        self.assertEqual(left, selection("second"))
        self.assertNotEqual(left, selection("first", "right"))

    def test_qualified_calls_use_the_selected_members_default(self):
        lib = "pub fn low(n:word,by:word=4):word => n + by\npub fn high(n:word,by:word=8):word => n + by\n"
        for operation in ("dst = m.{name}(1)", "invoke m.{name}(1,..,dst)?"):
            for member, result in (("low", 5), ("high", 9)):
                wire = f"import lib as m\npub fragment Pick(place dst, syntax name)\n  {operation}\n"
                source = f"import wire (Pick)\npub fn run() -> dst:word\n  expand Pick(dst, {member})\n"
                buyer = dict(path="app.vive", source=source, files={"lib.vive": lib, "wire.vive": wire})
                self.assertEqual(request("run", entry="run", **buyer)["observation"]["result"], result)

    def test_supplied_calls_keep_their_order_through_a_private_relay(self):
        source = """import lib (Apply)
record Row repr C low high:word derive copy forget
fn inc(n:word,by:word=1):word => n + by
fn twice(n:word):word => n *% 2
pub fn probe():word
  row := Row(2,5)
  expand Apply(row,low,inc,twice)
  return row.low +% row.high
"""
        head = "pub fragment Apply(syntax row, syntax key, syntax f, syntax g)\n"
        direct = head + "  row.{key} = f(g(row.{key}))\n"
        relay = ("fragment Store(syntax dst, syntax name, syntax run, x:word)\n"
                 "  dst.{name} = run(x)\n" + head + "  expand Store(row,key,f,g(row.{key}))\n")
        physical = head + "  let temp:word\n  invoke f(g(row.{key}),..,temp)?\n  row.{key} = temp\n"
        staged = relay.replace("dst.{name} = run(x)", "let temp:word\n  invoke run(x,..,temp)?\n  dst.{name} = temp")

        def check(provider, expected):
            call = dict(path="app.vive", source=source, files={"lib.vive": provider}, entry="probe")
            self.assertEqual(request("run", **call)["observation"]["result"], expected)
            return request("api", **call)

        public = check(direct, 10)
        for provider in (relay, physical, staged):
            self.assertEqual(public, check(provider, 10))
        # Changing the operation order changes the body behind the same public frame.
        self.assertEqual(public, check(direct.replace("f(g(", "g(f("), 11))

    def test_supplied_operations_can_acquire_measure_and_drop_an_owner(self):
        program = """import std.acquire (Acquire)
pub fragment Measure(place dst, syntax init, syntax pick, syntax bits)
  let item:owner
  expand Acquire(init,item,3)
  n := item.len
  drop item
  dst = 100 *% n +% pick(3,5,3) +% bits(word(8))
pub fn run() -> dst:word
  expand Measure(dst,OPS)
"""
        for ops, expected in [("owner.new,min,clz", 363), ("owner.from,min,clz", 163),
                              ("owner.new,max,clz", 365), ("owner.new,min,ctz", 306)]:
            buyer = dict(source=program.replace("OPS", ops), path="app.vive")
            self.assertEqual(request("run", entry="run", **buyer)["observation"]["result"], expected)

    def test_repeated_static_rows_keep_each_nested_fragment_call(self):
        lib = """pub fragment Append(place dst, static digit)
  dst = dst *% 10 +% word(digit)
pub fragment Twice(place dst)
  static for k in [1 0 2]
    static if k != 0
      expand Append(dst,k)
"""
        app = """import lib (Twice)
pub fn run() -> dst:word
  dst = 0
  static for j in [0 0]
    expand Twice(dst)
"""
        for op in ("static for", "static expand"):
            src = dict(path="app.vive", source=app.replace("static for", op),
                       files={"lib.vive": lib.replace("static for", op)})
            self.assertEqual(request("run", entry="run", **src)["observation"]["result"], 1212)

    def test_public_prices_and_resolved_array_counts_are_separate(self):
        lib = """pub codes Fee = Base=4
pub family Make name extra kinds
  pub record name
    data:u8[Fee::Base + extra]
    flags:u8[kinds]
    derive copy forget
"""
        app = """pub import lib (Make, Fee as Rates)
pub codes Fee = Base=1 Other=9
instantiate Make(Packet,Fee::Base,Fee::*.len)
pub fn read():word => sizeof<Packet>()
"""
        for seller, buyer in ((4, 1), (3, 2)):
            src = dict(path="app.vive",
                       source=app.replace("Base=1", f"Base={buyer}"),
                       files={"lib.vive": lib.replace("Base=4", f"Base={seller}")})
            self.assertEqual(request("run", entry="read", **src)["observation"]["result"], 7)
            facts = request("api", **src)
            packet, = facts["nominals"]
            self.assertEqual([f["ty"]["count"] for f in packet["fields"]], [5, 2])
            rates = facts["codes"]
            self.assertEqual([rates[k]["members"][0]["value"] for k in ("Rates", "Fee")], [seller, buyer])

    def test_a_selected_local_type_controls_wrapping(self):
        source = """type Id<T> = T
pub family Define name Digit
  pub fn name():word
    n:Digit[1] := [255]
    return word(n[0] +% 1)
instantiate Define probe WIDTH
"""
        for width, expected in (("u8", 0), ("u16", 256)):
            for element in ("Digit", "Id<Digit>"):
                app = source.replace("WIDTH", width).replace("Digit[1]", f"{element}[1]")
                result = request("run", path="app.vive", source=app, entry="probe")
                self.assertEqual(result["observation"]["result"], expected)

    def test_an_applied_scalar_uses_both_generated_declarations(self):
        lib = """pub family Digit name
  pub type name = u8
pub family Identity name
  pub type name<T> = T
"""
        app = """import lib (Digit,Identity)
instantiate Digit Cost
instantiate Identity Charge
pub fn read() -> dst:word
  static total := Charge<Cost>(1) +% 255
  dst = word(total)
"""
        for width, result in (("u8", 0), ("u16", 256)):
            src = dict(path="app.vive", source=app, files={"lib.vive": lib.replace("u8", width)})
            self.assertEqual(request("run", entry="read", **src)["observation"]["result"], result)
            aliases = request("api", **src)["aliases"]
            self.assertEqual(aliases["Charge"]["params"], ["T"])
            self.assertEqual(aliases["Cost"]["resolved"]["kind"], width)

    def test_a_static_choice_uses_the_bound_conversion_in_either_arm(self):
        lib = """pub codes Fee = Low=1 High=2
pub type Cost = u8
pub fragment Add(place dst, syntax T)
  static n := (if true then Fee::Low else T(Fee::High)) +% 255
  dst = word(n)
"""
        app = """import lib (Add, Cost as Small)
type Cost = u16
pub fn read():word
  a := 0
  b := 0
  expand Add(a,Small)
  expand Add(b,Cost)
  return a *% 1000 +% b
"""
        def run(seller, buyer=app):
            case = dict(path="app.vive", source=buyer, files={"lib.vive": seller}, entry="read")
            return request("run", **case)["observation"]["result"]

        # The other arm's conversion sets the width even though its amount is unused.
        self.assertEqual(run(lib), 256)
        swapped = lib.replace("true then Fee::Low else T(Fee::High)", "false then T(Fee::High) else Fee::Low")
        self.assertEqual(run(swapped), 256)
        self.assertEqual(run(lib.replace("High=2", "High=3")), 256)
        self.assertEqual(run(lib.replace("Low=1", "Low=3")), 2258)
        self.assertEqual(run(lib.replace("u8", "u16")), 256256)
        self.assertEqual(run(lib, app.replace("u16", "u8")), 0)

    def test_a_short_circuit_and_an_empty_range_skip_unselected_amounts(self):
        lib = """pub codes Fee = Low=1 High=2
pub type Cost = u16
pub fragment Read(place dst)
  static subtotal := if true then maskof(Fee,High) *% 10 +% Cost.bit_width +% Fee::Low else maskof(Missing)
  dst = word(subtotal)
  static for i in Fee::High..Fee::Low
    dst +%= i
"""
        app = "import lib (Read)\npub fn read() -> dst:word\n  expand Read(dst)"
        src = dict(path="app.vive", source=app, files={"lib.vive": lib})
        self.assertEqual(request("run", entry="read", **src)["observation"]["result"], 57)

    def test_repeated_mask_selections_preserve_the_role_and_ordered_rows(self):
        lib = """pub codes Fee = Low=1 High=2
pub fragment Sum(place dst,syntax choice)
  dst = 0
  static for item in [Low,High]
    dst = (100 *% dst) +% (TERM)
"""
        app = "import lib (Sum)\npub fn read() -> dst:word\n  expand Sum(dst,High)"
        a, b = "maskof(Fee,{choice})", "word(Fee::{item})"
        # Each row contributes two digits, so a reversal changes the result.
        forms = ((f"({a} *% 10) +% {b}", 4142), (f"({b} *% 10) +% {a}", 1424),
                 ("maskof(Fee,{choice}: " + a + " == 0, Low: true)", 202))
        for term, expected in forms:
            args = dict(path="app.vive", source=app, files={"lib.vive": lib.replace("TERM", term)})
            self.assertEqual(request("run", entry="read", **args)["observation"]["result"], expected)

    def test_private_byte_column_hides_its_helper_prices(self):
        source = """codes Tariff = Code=2 Kind=4
family Catalog(name)
  static fee := Tariff::Code % 3
  codes name columns price:u8 label:bytes
    East fee "e"
family Layout(name)
  static width := Tariff::Kind
  type name = word[width]
  static table name
    width
instantiate Catalog(Hidden)
instantiate Layout(Hidden)
pub fn probe():word => word(Hidden::label[0][0])
"""
        original = request("api", path="app.vive", source=source)["functions"]
        for n, width in ((5, 4), (5, 6)):
            call = dict(path="app.vive", source=source.replace("Code=2 Kind=4", f"Code={n} Kind={width}"))
            self.assertEqual(request("api", **call)["functions"], original)
            self.assertEqual(request("run", entry="probe", **call)["observation"]["result"], ord("e"))

    def test_an_inline_selection_keeps_its_operand_position(self):
        lib = """pub codes Fee = Low=7
fn one(x:word):word => x
pub fragment Read(place dst)
  dst = TERM
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)"
        fee, selected = "word(Fee::Low)", "one(static for n in [2] => word(n))"
        for term, expected in ((f"{fee} *% 10 +% {selected}", 72), (f"{selected} *% 10 +% {fee}", 27)):
            args = dict(path="app.vive", source=app, files={"lib.vive": lib.replace("TERM", term)})
            self.assertEqual(request("run", entry="run", **args)["observation"]["result"], expected)

    def test_imported_catalog_spelling_in_private_arguments(self):
        program = """codes Labels = First=0
fn measure(x:bytes):word => x.len
fragment Read(place dst, a, b)
  dst = 2 *% a +% b
pub fragment Get(place dst)
  text := "ok"
  expand Read(dst, {args})
"""
        app = "import lib (Get)\npub fn probe() -> dst:word\n  expand Get(dst)\n"
        for args, expected in (("measure(nameof(Labels,0)), text.len", 12),
                               ("measure(text), nameof(Labels,0).len", 9)):
            call = dict(path="app.vive", source=app, files={"lib.vive": program.format(args=args)})
            self.assertEqual(request("run", entry="probe", **call)["observation"]["result"], expected)

    def test_nested_selectors_keep_argument_order(self):
        source = """codes Fee = Extra=1
fragment Take(place dst, syntax x)
  dst = x
pub fragment Pick(place dst, syntax left, syntax right)
  expand Take(dst,(2 *% left +% right))
pub fn probe() -> dst:word
  rows:word[2] := [1,3]
  expand Pick(dst,{args})
"""
        for args, expected in (("rows[Fee::Extra],rows[0]", 7), ("rows[0],rows[Fee::Extra]", 5)):
            run = request("run", path="app.vive", source=source.format(args=args), entry="probe")
            self.assertEqual(run["observation"]["result"], expected)

    def test_editing_a_narrow_fragment_input_reaches_the_next_call(self):
        source = """codes Fee = Small=2
pub fragment Pair(place dst,x:word,y:word)
  dst = x *% 3 +% y
fragment Through(place out,a:u8,b:word)
  {edit}expand Pair(out,a,b)
pub fragment Quote(place out,syntax n,syntax other)
  expand Through(out,n,other)
pub fn probe(first:word) -> value:word
  expand Quote(value,{n},first)
"""
        for n, edit, expected in (("Fee::Small", "", 11), ("(u8(2))", "", 11),
                                  ("Fee::Small", "a = 7\n  ", 26)):
            run = request("run", path="app.vive", source=source.format(n=n, edit=edit),
                          entry="probe", inputs=[5])
            self.assertEqual(run["observation"]["result"], expected)

    def test_physical_extent_keeps_its_operand_position(self):
        source = """bytefields Wire 3 tag:u8@0
pub fragment Pick(syntax dst, syntax left, syntax right)
  int.wrap_sub dst left right
  int.and dst dst 7
pub proc probe in x:word dst?:word ok = dst err =
  expand Pick(dst,%s)
  return ok
end
"""
        for args, expected in (("Wire.extent,x", 2), ("x,Wire.extent", 6)):
            run = request("run", path="app.vive", source=source % args, entry="probe", inputs=[1])
            self.assertEqual(run["observation"]["result"], expected)

    def test_selected_primitive_read_can_refuse_before_a_write(self):
        program = """bytefields Grid 4 lo:u16le@0 hi:u16le@2
pub fragment Put(syntax data, syntax first, syntax last, syntax dst)
  %s
pub proc run in buf:mutbytes result?:word ok = result err =
  locals n:word
  expand Put(buf,Grid.lo,Grid.hi,n)
  set result n
  return ok
end
"""
        ops = ("bytes.write data first 513 ?", "bytes.read dst data last ?")
        for rows, expected in ((ops, [1, 2]), (ops[::-1], [255, 255])):
            case = dict(path="app.vive", source=program % "\n  ".join(rows))
            actual = request("run", entry="run", inputs=["hex:ffff"], **case)["observation"]
            self.assertEqual((actual["status"], actual["mutableBytes"]), ("err", [expected]))

    def test_code_column_initializer_requires_a_visible_family(self):
        plan = "pub codes Plan columns at:u8\n  First Index::High\n"
        source = """import writer as p
codes Index = High=1
codes Plan = First=1
pub fn offset():word => p.Plan::First.at
"""
        args = dict(path='root.vive', source=source, entry='offset')
        plan_with_index = 'codes Index = High=2\n' + plan
        result = request('run', files={'writer.vive': plan_with_index}, **args)
        self.assertEqual(result['observation']['result'], 2)
        with self.assertRaisesRegex(Diagnostic, "unknown code 'Index::High'"):
            request('run', files={'writer.vive': plan}, **args)

    def test_materialized_cut_uses_its_source_width(self):
        app = """import wire (Pick)
pub fn read(a:bytes<u16le>, b:bytes<u24le>) -> out:word
  expand Pick(a,b,out)
"""
        for source, value in (("left", 3), ("right", 4)):
            wire = f"""pub fragment Pick(place left,place right,place dst) local part
  part := {source}[1,1]
  dst = part.u8[0]
"""
            args = dict(path="app.vive", source=app, files={"wire.vive": wire})
            row = request("run", entry="read", inputs=["hex:010203040506"] * 2, **args)
            self.assertEqual(row["observation"]["result"], value)
            short = request("run", entry="read", inputs=["hex:01020304"] * 2, **args)
            self.assertEqual(short["observation"]["status"], "ok" if source == "left" else "err")

    def test_byte_selection_keeps_the_receiver_and_layout_inputs(self):
        app = """import wire (Read)
pub fn read(a b:bytes) -> out:word
  expand Read(a,b,out,u16le,u16be)
"""
        for tag, values in (("u16(0)", (513, 2312)), ("{layout}", (513, 2312)), ("{other}", (258, 2057))):
            for source, value in zip(("left", "right"), values):
                wire = f"""pub fragment Read(place left,place right,place dst,syntax layout,syntax other)
  dst = {source}[..].{tag}[0]
"""
                args = dict(path="app.vive", source=app, files={"wire.vive": wire})
                row = request("run", entry="read", inputs=["hex:0102", "hex:0809"], **args)
                self.assertEqual(row["observation"]["result"], value)

    def test_named_places_write_through_the_selected_receiver(self):
        app = """import wire (Choose)
pub fn put(edit a:mutbytes, edit b:mutbytes):word
  expand Choose(a,b,u16le)
  return 0
"""
        header = "pub fragment Choose(place left,place side,syntax layout,static start=0)\n"
        for owner, expected in (("left", [[1, 2], [0, 0]]), ("side", [[0, 0], [1, 2]])):
            tag = ".{layout}[@start]"
            alias = f"  place raw = {owner}\n  place slot = raw{tag}\n  slot"
            for body in ("  " + owner + tag, alias):
                wire = header + body + " = 513\n"
                args = dict(path="app.vive", source=app, files={"wire.vive": wire})
                run = request("run", entry="put", inputs=["hex:0000", "hex:0000"], **args)
                self.assertEqual(run["observation"]["mutableBytes"], expected)

    def test_packed_accesses_keep_their_selected_coordinates_in_order(self):
        app = """import wire (Write)
pub fn send(edit data:mutbytes):word
  expand Write(data,0,2,u16le)
  return 0
"""
        header = "pub fragment Write(place dst,static first,static last,syntax format)\n"
        first = "  dst.{format}[@first] = 258\n"
        for last in ("  dst.{format}[@last] = 772\n", "  x := dst.{format}[@last]\n"):
            for body, partial in ((first + last, [2, 1, 0]), (last + first, [0, 0, 0])):
                args = dict(path="app.vive", source=app, files={"wire.vive": header + body})
                row = request("run", entry="send", inputs=["hex:000000"], **args)["observation"]
                self.assertEqual((row["status"], row["mutableBytes"]), ("err", [partial]))

    def test_repeated_byte_fields_keep_each_rows_layout(self):
        wire = """type Cell = mutbytes<u16be>
pub fragment Write(place data,syntax other)
  static for (layout,i) in [(Cell,0),(other,1),(Cell,2)]
    data.{layout}[i] = 513
"""
        app = """import wire (Write)
type Cell = mutbytes<u16le>
pub fn many(edit out:mutbytes):word
  expand Write(out,Cell)
  return 0
"""
        args = dict(path="app.vive", source=app, files={"wire.vive": wire})
        run = request("run", entry="many", inputs=["hex:000000000000"], **args)
        self.assertEqual(run["observation"]["mutableBytes"], [[2, 1, 1, 2, 2, 1]])

        args["files"]["wire.vive"] = wire.replace(
            "data.{layout}[i] = 513", "row:layout := edit data[..]\n    row[i] = 513")
        borrowed = request("run", entry="many", inputs=["hex:000000000000"], **args)
        self.assertEqual(borrowed["observation"], run["observation"])
        args["source"] = app.replace("u16le", "u16be")
        changed = request("run", entry="many", inputs=["hex:000000000000"], **args)
        self.assertEqual(changed["observation"]["mutableBytes"], [[2, 1, 2, 1, 2, 1]])

    def test_workers_from_one_application_share_a_price_and_keep_distinct_rates(self):
        for left, right, a, b, expected in [
            ("Low", "High", "A", "B", 69),
            ("High", "Low", "A", "B", 78),
            ("Low", "High", "B", "A", 87),
        ]:
            source = f"""pub codes Low = N=4
pub codes High = N=5
pub codes Rates = A=1 B=3
pub fragment Read place dst syntax book
  dst = book::N
pub family Pair left right rates
  fn base():word => rates::A
  pub fn left() -> out:word
    expand Read out {left}
    out +%= base() +% rates::{a}
  pub fn right() -> out:word
    expand Read out {right}
    out +%= base() +% rates::{b}
instantiate Pair first second Rates
pub fn main():word => 10 *% first() +% second()
"""
            args = dict(path="prices.vive", source=source, entry="main")
            self.assertEqual(request("run", **args)["observation"]["result"], expected)

    def test_generated_workers_read_their_own_row(self):
        family = """pub family Make prefix
  static for key in [A B]
    static amount := Fee::{key}
    pub fn {prefix}_{key}():word => amount
instantiate Make price
"""
        direct = """static table Rows
  A Fee::A
  B Fee::B
static for key amount in Rows
  pub fn price_{key}():word => amount
"""

        later = """family Make prefix
  pub fn {prefix}_A():word => 3
  static rate := Fee::B
  pub fn {prefix}_B():word => rate
instantiate Make price
"""

        for body in (family, later, direct):
            for price in (4, 6):
                source = f"pub codes Fee = A=3 B={price}\n" + body
                for key, amount in (("A", 3), ("B", price)):
                    run = request("run", path="prices.vive", source=source, entry=f"price_{key}")
                    self.assertEqual(run["observation"]["result"], amount)

    def test_module_rows_keep_catalog_members(self):
        files = {"red.vive": "pub codes Fee = Live=3\n", "blue.vive": "pub codes Fee = Live=5\n"}
        source = """import red (Fee as Low)
import blue (Fee as High)
static for key rate in [A Low::Live, B High::Live]
  pub fn price_{key}():word => rate
"""

        def prices(text):
            return [request("run", entry="price_" + key, path="fees.vive", source=text,
                            files=files)["observation"]["result"] for key in ("A", "B")]

        self.assertEqual(prices(source), [3, 5])
        self.assertEqual(prices(source.replace("Low", "Near")), [3, 5])
        self.assertEqual(prices(source.replace("A Low::Live", "A High::Live")), [5, 5])

    def test_private_layout_extent_uses_the_declared_size(self):
        app = """import wire (Measure)
pub fn size() -> n:word
  expand Measure(n)
"""
        for name, count in (("Head", 2), ("Prefix", 2), ("Prefix", 3)):
            wire = f"""bytefields {name} {count} tag:u16le@0
pub fragment Measure(place out)
  out = {name}.extent
"""
            args = dict(path="app.vive", source=app, files={"wire.vive": wire})
            self.assertEqual(request("run", entry="size", **args)["observation"]["result"], count)

    def test_hyphenated_catalog_in_a_column_and_its_cells(self):
        data = """codes `Fee-Book` columns label:bytes
  At "x"
pub static codes Order columns bit:u8<`Fee-Book`.mask> empty:u8 seq:u8 label:bytes
  Item At `Fee-Book`::[] `Fee-Book`::At (..`Fee-Book`.label `Fee-Book`::At.label)
"""

        def cells(text):
            api = request("api", path="buyer.vive", source="pub import seller (Order)\n",
                          files={"seller.vive": text})
            return api["codes"]["Order"]["cells"]

        self.assertEqual(cells(data), [["1", "0", "0", "7878"]])
        for use in (".mask", "::[]", "::At ", ".label", "::At.label"):
            with self.subTest(use=use), self.assertRaises(Diagnostic):
                cells(data.replace("`Fee-Book`" + use, "Fee-Book" + use))

        flags = """variant Flags = Off | `in-use`
pub codes Order columns flag:u8
  Item Flags::`in-use`%s
"""
        for suffix, value in (("", "1"), (".mask", "2")):
            self.assertEqual(cells(flags % suffix), [[value]])
            with self.assertRaises(Diagnostic):
                cells((flags % suffix).replace("::`in-use`", "::in-use"))

    def test_public_catalog_reexports_keep_materialized_cells_and_supplier(self):
        data = """codes Action = A=0 B=1
pub codes Order columns op:u8<Action> text:bytes
  P0 A "ab"
  P1 B "x"
  P2 A "ab"
"""

        def policy(supplier, text):
            source = f"pub import {supplier} (Order as Plan)\n"
            files = {supplier + ".vive": text}
            return request("api", path="buyer.vive", source=source, files=files)["codes"]["Plan"]

        plan = policy("red", data)
        self.assertEqual(plan["cells"], [["0", "6162"], ["1", "78"], ["0", "6162"]])
        self.assertEqual(policy("red", data.replace("Action", "Private")), plan)
        self.assertNotEqual(policy("blue", data), plan)

    def test_imported_packet_format_names_the_owner_of_its_fields(self):
        wire = """pub packed Packet tag:u16be[1]
pub type Grid = bytes<Packet>
pub fragment Read(place src,place dst)
  dst = src.Grid.tag
"""
        app = """pub import wire (Read,Packet,Grid)
pub fn first(data:bytes) -> value:word
  expand Read(data,value)
"""
        for offset, value in ((1, 515), (2, 772)):
            args = dict(path="app.vive", source=app, files={"wire.vive": wire.replace("[1]", f"[{offset}]")})
            api = request("api", **args)
            self.assertEqual(api["aliases"]["Grid"]["resolved"]["kind"], "bytes<Packet>")
            self.assertEqual(api["packets"]["Packet"]["tag"]["offsetBytes"], offset)
            self.assertEqual(request("run", entry="first", inputs=["hex:01020304"], **args)["observation"]["result"], value)

    def test_issued_layouts_keep_their_width_through_private_aliases(self):
        wire = """pub codes Fee = At=N
pub family Make(name)
  static if Fee::At == 1
    pub type {name} = bytes<u16le>
  static if Fee::At == 2
    pub type {name} = bytes<u24be>
"""
        app = """import wire (Make)
instantiate Make(Grid)
instantiate Make(u16be)
type Wrap<T> = T
type Cell = Wrap<u16be>
type Big = bytes<u16be>
codes Cell = Idle=7
pub fn read(out:bytes):word => out.Grid[0]
pub fn via(out:bytes):word => out.Cell[0]
pub fn applied(out:Wrap<Grid>):word => out[0]
fn identity<Grid>(x:Grid):Grid
  y:Wrap<Grid> := x
  return y
pub fn unchanged():word => identity(7)
fragment Check(place raw,place value,syntax layout=Grid)
  value = raw.{layout}[0]
fn sample<Grid>(x:Grid, raw:bytes) -> value:word
  expand Check(raw,value)
pub fn lexical(raw:bytes):word => sample(7,raw)
pub fn window(out:Grid):word => out[0,1].bytes.len
pub fn ordered(out:Grid,be:word):word => out[1,1].u16(be)[0]
pub fn width(out:Grid):word => out.stride
pub fn plain(out:bytes):word
  row:bytes<u16be> := out[..]
  return row[0] +% out.Big[0] +% word(Cell::Idle)
"""
        for n, fmt, first, width, ordered in ((1, "u16le", 513, 2, 772), (2, "u24be", 66051, 3, 1029)):
            body = wire.replace("At=N", f"At={n}")
            args = dict(path="app.vive", source=app, files={"wire.vive": body})
            aliases = request("api", **args)["aliases"]
            for name in ("Grid", "u16be"):
                self.assertEqual(aliases[name]["resolved"]["kind"], f"bytes<{fmt}>")
            raw = "hex:010203040506"
            cases = [(name, [raw], first) for name in ("read", "via", "applied", "lexical")]
            cases += [("window", [raw], width), ("width", [raw], width), ("ordered", [raw, 1], ordered),
                      ("plain", [raw], 523), ("unchanged", [], 7)]
            for name, inputs, expected in cases:
                run = request("run", entry=name, inputs=inputs, **args)
                self.assertEqual(run["observation"]["result"], expected, name)

    def test_counted_worker_inputs_distinguish_equal_named_suppliers(self):
        provider = """pub codes Fee = Base=4
pub family Quote extra
  pub fn first(left middle:&u8[Fee::Base+extra], right:&u8[5]):word => 9
  pub proc second(left:&u8[5], middle right:&u8[Fee::Base+extra], n?:word) ok = n err =
    set n 9
    return ok
  end
"""
        app = """import rate (Quote)
pub codes Fee = Base=3
instantiate Quote(Fee::Base)
pub fn run():word
  x:u8[7] := ..0
  y:u8[5] := ..0
  a := first(&x,&x,&y)
  invoke second y x x b ?
  return a +% b
"""
        result = request("run", path="app.vive", source=app, files={"rate.vive": provider}, entry="run")
        self.assertEqual(result["observation"]["result"], 18)

    def test_a_count_reaches_issued_codes_directly_and_through_a_record(self):
        app = """import rate (Fee)
codes Tax = Units=3
pub record Packet data:u8[Fee::Base+Tax::Units] derive copy forget
pub proc size in out?:word ok = out err =
  locals direct indirect:word
  type.size direct u8[Fee::Base+Fee::Base]
  type.size indirect Packet
  add out direct indirect
  return ok
end
"""
        issued = "family Supply name price\n  pub codes name = Base=price\ninstantiate Supply Fee 4\n"
        def query(supplier, expected):
            case = dict(path="app.vive", source=app, files={"rate.vive": supplier})
            self.assertEqual(request("run", entry="size", inputs=[], **case)["observation"]["result"], expected)
            packet, = request("api", **case)["nominals"]
            return packet["fields"][0]["ty"]["count"]

        self.assertEqual(query(issued, 15), 7)
        self.assertEqual(query("pub codes Fee = Base=4\n", 15), 7)
        self.assertEqual(query("pub codes Fee = Base=5\n", 18), 8)

    def test_variant_type_suppliers_belong_to_the_expanded_payload_fields(self):
        source = """pub family Supply name
  pub codes name = Base=4
instantiate Supply Fee
pub type Block = u8[Fee::Base]
codes Labels = left right
places: word
pub variant Packet = Skip right=1 | A left right:{a} | B ..Labels:{b} derive copy forget
pub fn visit():word
  row := Packet.A(..0)
  return 9
"""
        for tag, a, b in (("A", "Block", "u8[4]"), ("B", "u8[4]", "Block")):
            query = dict(path="app.vive", source=source.format(a=a, b=b))
            self.assertEqual(request("run", entry="visit", **query)["observation"]["result"], 9)
            packet, = request("api", **query)["nominals"]
            self.assertEqual(packet["fieldTypes"], {f"{tag}.left": "Block", f"{tag}.right": "Block"})

    def test_inherited_counts_follow_the_slot_that_uses_the_default(self):
        source = """family Supply name
  pub codes name = Base=5
instantiate Supply Fee
places: u8[Fee::Base]
places right:u8[4]
pub signature Args(left,right)
pub fn visit(..Args):word => 9
pub variant Packet = A data | B data:u8[4] derive copy forget
pub fn inspect(row:&Packet):word => 9
pub fn local():word
  let row
  row = ..0
  small:u8[4] := ..0
  a:Packet := Packet.A(row)
  b:Packet := Packet.B(small)
  return visit(row,small) +% inspect(&a) +% inspect(&b)
"""
        result = request("run", path="app.vive", source=source, entry="local")
        self.assertEqual(result["observation"]["result"], 27)

    def test_a_named_result_infers_only_the_arguments_it_supplies(self):
        source = """pub codes Fee = Active=5 Idle=3
record Payload<V> data:V derive copy forget
variant Box<T,U> = Empty | Full v:T derive copy forget
type Out<A,B> = Box<B,Payload<A>>
fn pack<T,U>(v:T) -> item:Box<T,U>, out:word
  item = Box.Empty()
  out = sizeof<U>()
places item:Out<u8[Fee::Active],u8[Fee::Idle]>
pub fn quote():word
  x:u8[3] := ..0
  item out := pack(x)
  return out
"""
        for invocation in ("pack(x)", "pack<u8[3]>(x)"):
            body = source.replace("pack(x)", invocation)
            for fees, expected in (("Active=5 Idle=3", 5), ("Active=5 Idle=7", 5), ("Active=9 Idle=3", 9)):
                row = request("run", path="app.vive", entry="quote",
                              source=body.replace("Active=5 Idle=3", fees))
                self.assertEqual(row["observation"]["result"], expected)

    def test_an_inferred_alias_input_preserves_the_selected_public_type(self):
        provider = """family {helper} name
  codes name = Base={count}
instantiate {helper} Fee
pub variant Box<T,U> = Empty | Full value:T derive copy forget
type Body = Box<u8[3],u8[Fee::Base]>
pub type Out = Body
"""
        source = """pub import lib (Box,Out)
type Hint = Out
places row:Hint
fn make<T,U>(x:T) -> row:Box<T,U>, n:word
  row = Box.Empty()
  n = sizeof<U>()
pub fn quote():word
  x:u8[3] := ..0
  row n := make(x)
  return n
"""
        for helper, count, params in (("Prices", 5, "T,U"), ("Rates", 5, "U,T"), ("Rates", 4, "U,T")):
            case = dict(path="app.vive", source=source.replace("make<T,U>", f"make<{params}>"),
                        files={"lib.vive": provider.format(helper=helper, count=count)})
            self.assertEqual(request("run", entry="quote", **case)["observation"]["result"], count)
            args = request("api", **case)["aliases"]["Out"]["resolved"]["arguments"]
            self.assertEqual([t["count"] for t in args], [3, count])

    def test_reexported_count_roles_distinguish_equal_width_suppliers(self):
        provider = """pub codes A = Width=3
pub codes B = Width=3
pub fn width<T>():word => sizeof<T>()
"""
        catalogs = []
        for first, last in (("A", "B"), ("B", "A")):
            source = f"""import lib (width)
pub import lib ({first} as First, {last} as Last)
pub fn quote():word => width<u8[First::Width]>() +% width<u8[Last::Width]>()
"""
            case = dict(path="app.vive", source=source, files={"lib.vive": provider})
            self.assertEqual(request("run", entry="quote", inputs=[], **case)["observation"]["result"], 6)
            catalogs.append(request("api", **case)["codes"])
        self.assertNotEqual(catalogs[0]["First"], catalogs[1]["First"])
        self.assertEqual(catalogs[0]["Last"], catalogs[1]["First"])

    def test_an_exported_alias_uses_the_instantiated_integer_width(self):
        provider = """pub family Digit name T
  type name = T
"""
        for use, kind, value in (("Local", "u8", 0), ("Via", "u8", 0), ("Via", "u16", 256)):
            source = f"""import lib (Digit)
instantiate Digit Local {kind}
pub type Via = Local
pub fn probe() -> out:word
  static sum := {use}(1) +% 255
  out = word(sum)
"""
            call = dict(path="app.vive", files={"lib.vive": provider}, source=source)
            self.assertEqual(request("run", entry="probe", **call)["observation"]["result"], value)
            self.assertEqual(request("api", **call)["aliases"]["Via"]["resolved"]["kind"], kind)

    def test_a_private_alias_preserves_the_public_supplier_of_an_exported_type(self):
        provider = """pub type Left = u8[3]
pub type Right = u8[3]
pub fn width<T>():word => sizeof<T>()
"""
        grants = []
        for operand in ("Left", "Local", "Right"):
            source = f"""import lib (Left, Right, width)
type Local = Left
pub type Current = {operand}
pub fn quote():word => width<Current>()
"""
            case = dict(path="app.vive", source=source, files={"lib.vive": provider})
            self.assertEqual(request("run", entry="quote", inputs=[], **case)["observation"]["result"], 3)
            grants.append(request("api", **case)["aliases"]["Current"])
        self.assertEqual(grants[0], grants[1])
        self.assertNotEqual(grants[0], grants[2])

    def test_later_static_keeps_the_earlier_element_type_visible(self):
        header = "pub import book (Quote)\n"
        call = "pub fn test() -> dst:word\n  expand Quote(dst,[255,0],2)\n"
        fingerprints = []
        for ty, value in (("u8", 0), ("u16", 256)):
            book = f"""type K = {ty}
pub fragment Quote(place dst,rows:K[2],static K)
  dst = word(rows[0] +% 1)
"""
            q = dict(path="app.vive", files={"book.vive": book})
            fingerprints.append(request("api", source=header, **q)["fingerprint"])
            row = request("run", source=header + call, entry="test", **q)
            self.assertEqual(row["observation"]["result"], value)
        self.assertNotEqual(*fingerprints)

    def test_capture_type_reports_lexical_range_endpoints(self):
        header = "pub import book (Quote)\ntype Bound = range<0,9,u8>\n"
        use = "pub fn probe() -> dst:word\n  expand Quote(dst,[0,4])\n"
        fingerprints = []
        for limit in (3, 4):
            book = f"""type Bound = range<0,{limit},u8>
pub fragment Quote(place dst,x:array<Bound,2>)
  dst = word(x[1])
"""
            q = dict(path="app.vive", files={"book.vive": book})
            fingerprints.append(request("api", source=header, **q)["fingerprint"])
            if limit == 3:
                with self.assertRaises(Diagnostic):
                    request("run", source=header + use, entry="probe", **q)
            else:
                self.assertEqual(request("run", source=header + use, entry="probe", **q)["observation"]["result"], 4)

        self.assertNotEqual(*fingerprints)

    def test_template_types_keep_their_commas_and_lexical_counts(self):
        seller = """codes Fee = Width=2
fragment First(place dst,x:array<u8, Fee::Width + 1>)
  dst = word(x[0])
pub fn initial() -> dst:word
  expand First(dst,[u8(1),u8(0),u8(0)])
pub fragment Size(place dst,p:bool,q:bool,syntax Base,enabled:bool=true,syntax T=Base)
  if p && q && enabled
    dst = sizeof<T>()
"""
        source = """import model (initial, Size)
codes Fee = Width=3
record Pair<L,R> left:L right:R derive copy forget
pub fn quote():word
  n := 0
  dst := initial()
  expand Size(n,n<dst,dst>[0][0],array<u8,Fee::Width>,..)
  expand Size(..,true,dst<n,u8,(n > dst),Pair<u8[2],array<u8, (Fee::Width + 3)>>)
  return n *% 10 +% dst
"""
        query = dict(path="app.vive", source=source, files={"model.vive": seller}, entry="quote")
        self.assertEqual(request("run", inputs=[], **query)["observation"]["result"], 38)

    def test_fragment_captures_keep_array_counts_inside_specialized_calls(self):
        seller = """codes Fee = Width=2
fn width<T,U>():word => 0
pub fragment Count(place dst,p:bool,q:bool,value:word)
  if p && q
    dst = value
"""
        source = """import model (Count)
codes Fee = Width=3
fn width<T,U>():word => sizeof<T>() +% sizeof<U>()
pub fn quote():word
  dst := 0
  array := 1
  z := 2
  expand Count(..,array<z+1,z>(array),width<u8,array<`array`<u8,(Fee::Width - 1)>,2>>())
  n := 0
  expand Count(n,array<z,array<z+1,dst>>(1))
  expand Count(n,array<dst-z,z>(array-1),n +% 1)
  return dst +% n
"""
        query = dict(path="app.vive", source=source, files={"model.vive": seller}, entry="quote")
        self.assertEqual(request("run", inputs=[], **query)["observation"]["result"], 8)

    def test_explicit_arguments_bind_nested_counts_in_both_call_forms(self):
        generated = """family Supply name
  pub codes name = Base=3
  pub type Cell = u8[5]
instantiate Supply Fee
"""
        ordinary = "pub codes Fee = Base=3\npub type Cell = u8[5]\n"
        source = """record Box<T> item:T derive copy forget
fn width<T,U>():word => sizeof<T>() *% 10 +% sizeof<U>()
"""
        for args, expected in (("Box<u8[Fee::Base]>,Cell", 35), ("Cell,Box<u8[Fee::Base]>", 53),
                               ("Cell,Box<u8[(Fee::Base + 1)]>", 54), ("Cell,Box<u8[(3 + 4)]>", 57)):
            calls = [(generated, f"pub fn quote():word => width<{args}>()\n"),
                     (ordinary, "fn stamp<T,U>(edit n:word)\n  n = width<T,U>()\n"
                      f"pub fn quote():word\n  n := 0\n  stamp<{args}> edit n\n  return n\n"),
                     (ordinary, f"pub fn quote() -> n:word\n  invoke width<{args}> n ?\n"),
                     (ordinary, f"pub proc quote in n?:word ok = n err =\n  call width<{args}> n ?\n  return ok\nend\n")]
            for declarations, call in calls:
                case = dict(path="app.vive", source=declarations + source + call, entry="quote")
                self.assertEqual(request("run", inputs=[], **case)["observation"]["result"], expected)

    def test_published_counts_distinguish_changes_that_preserve_the_sum(self):
        array = "u8[Rate::Base+extra]"
        for body in (f"  pub fn name():word => sizeof<{array}>()\n",
                     f"  pub proc name in out?:word ok = out err =\n"
                     f"    type.size out {array}\n    return ok\n  end\n"):
            for base, units in ((4, 1), (3, 2)):
                provider = f"pub codes Rate = Base={base}\npub family Make name extra\n" + body
                app = f"import rate (Make)\npub import rate (Rate)\npub codes Tax = Units={units}\ninstantiate Make(run,Tax::Units)\n"
                case = dict(path="app.vive", source=app, files={"rate.vive": provider})
                self.assertEqual(request("run", entry="run", inputs=[], **case)["observation"]["result"], 5)
                catalogs = request("api", **case)["codes"]
                self.assertEqual([catalogs[key]["members"][0]["value"] for key in ("Rate", "Tax")], [base, units])

    def test_physical_reads_reach_their_imported_generated_types(self):
        wire = """codes Fee = Narrow=0 Wide=1
family Make name key
  static if key == 0
    pub bytefields name 4 tag:u16le@0
    pub type Lane = u8
  static if key == 1
    pub bytefields name 4 tag:u16be@0
    pub type Lane = u16
instantiate Make Packet Fee::"""
        source = """pub import wire (Lane, Packet)
pub proc run in dst:mutbytes out?:word ok = out err =
  locals n:word value:Lane
  set n 65
  int.cast value n ?
  bytes.write dst Packet.tag 513 ?
  type.size out Lane[2]
  return ok
end
"""
        approvals = []
        for layout, size, prefix in [
            (wire + "Narrow", 2, [1, 2]),
            (wire.replace("Lane = u8", "Lane = u16") + "Narrow", 4, [1, 2]),
            (wire + "Wide", 4, [2, 1]),
        ]:
            case = dict(path="app.vive", source=source, files={"wire.vive": layout + "\n"})
            actual = request("run", entry="run", inputs=["hex:ffffffff"], **case)["observation"]
            self.assertEqual(actual["result"], size)
            self.assertEqual(actual["mutableBytes"], [prefix + [255, 255]])
            api = request("api", **case)
            self.assertEqual(api["aliases"]["Lane"]["resolved"]["kind"], "u8" if size == 2 else "u16")
            approvals.append(api["byteLayouts"])
        self.assertNotEqual(approvals[1], approvals[2])

    def test_generated_code_rows_keep_the_price_when_a_loop_reads_them(self):
        provider = """pub codes Index = A=2
pub family Make(name, book)
  codes Cell columns n:u8
    First {book}::A
  static for (_,v) in Cell
    pub fn {name}(edit dst:mutbytes, i:word):word
      dst.u8[@v] = 71
      return Cell::n[i]
"""
        for book, offset in [('Index', 1), ('Issued', 2)]:
            caller = ('import writer (Make, Index as Issued)\ncodes Index = A=1\n'
                      f'instantiate Make(editBytes, {book})\n')
            obs = request('run', path='root.vive', source=caller, files={'writer.vive': provider},
                          entry='editBytes', inputs=['hex:aabbcc', 0])['observation']
            expected = [170, 187, 204]
            expected[offset] = 71
            self.assertEqual(obs, dict(status='ok', result=offset, mutableBytes=[expected]))

    def test_supplied_integer_in_data_instruction_and_expression(self):
        source = """family Make(name, static _n)
  pub record Header repr C align _n value:u8 derive copy forget
  pub static table Prices
    codes _n
  pub fn raw() -> dst:word = core
    set dst _n
    return ok
  end
  pub fn name(x:u8) -> out:word
    tabulate _n
    static for tag price in Prices
      out = price +% x
instantiate Make(read,word(4))
pub fn size():word => sizeof<Header>()
"""
        call = dict(path="app.vive", source=source)
        self.assertEqual(request("run", **call, entry="raw")["observation"]["result"], 4)
        self.assertEqual(request("run", **call, entry="read", inputs=[255])["observation"]["result"], 259)
        self.assertEqual(request("run", **call, entry="size")["observation"]["result"], 4)

    def test_one_typed_row_supplies_data_counts_and_arithmetic(self):
        for ty, result in [("u8", 256), ("word", 512)]:
            source = f"""static for n in [{ty}(255)]
  pub codes Tags = Start=n End
  pub codes Size columns count:u8
    Base n
  pub table Price
    columns fee:u8
    n
  pub fn total(x:u8):word
    guard Tags::End == 256
    guard Size::Base.count == 255
    guard Price::fee[0] == 255
    return sizeof<u8[n+1]>() +% word(n +% x)
"""
            obs = request("run", path="app.vive", source=source, entry="total", inputs=[1])["observation"]
            self.assertEqual(obs["result"], result)

    def test_a_primitive_in_a_fixed_count_must_fit_before_arithmetic(self):
        source = """pub type Block = u8[u8(255)+1]
pub fn size() -> out:word
  out = {(u8(255)+1)} +% sizeof<Block>()
"""
        self.assertEqual(request("run", path="app.vive", source=source, entry="size")["observation"]["result"], 512)
        with self.assertRaises(Diagnostic):
            request("run", path="app.vive", source=source.replace("[u8(255)+1]", "[u8(256)-1]"), entry="size")

    def test_a_byte_column_issues_the_same_literal_by_name_and_tuple(self):
        for spelling in ('"X"', r'b"\x58"', '("X" "")'):
            book = f"pub codes Fee columns label:bytes\n  At {spelling}\n"
            app = """import book (Fee)
pub static table Named
  Fee::At.label
static for (_,value) in Fee
  pub static table Issued
    value
pub fn main():word => 0
"""
            tables = request("api", path="app.vive", source=app, files={"book.vive": book})["tables"]
            self.assertEqual(tables["Named"]["rows"], [[r'b"\x58"']])
            self.assertEqual(tables["Issued"]["rows"], tables["Named"]["rows"])

    def test_a_float_column_tuple_keeps_the_width_of_its_bit_word(self):
        source = """codes Weights columns cost:f32
  At 1.4e-45
pub fn probe() -> result:word
  static for (_,bits) in Weights
    result = bits -% u8(2)
"""
        row = request("run", path="app.vive", source=source, entry="probe")
        self.assertEqual(int(row["observation"]["result"]), (1 << 64) - 1)

    def test_an_imported_column_keeps_word_width_in_a_tuple(self):
        book = "pub codes Fee columns cost:u8\n  At 255\n"
        source = """import book (Fee)
pub fn probe() -> dst:word
  static for (_,price) in Fee
    dst = price +% u8(1)
"""
        row = request("run", path="app.vive", source=source, files={"book.vive": book}, entry="probe")
        self.assertEqual(row["observation"]["result"], 256)

    def test_selected_code_dimensions_keep_the_book_and_label_in_one_row(self):
        source = """codes Left = First=1 Second=9
codes Right = First=3 Second=2
pub family Build name
  static for suffix Book member in [A Left First, B Right Second]
    pub fn {name}{suffix}(data:word[Book::{member}]):word => data[0]
"""
        files = {"data.vive": source}
        app = "import data (Build)\ninstantiate Build calc\npub fn answer():word => calcA([300])"
        call = dict(path="root.vive", files=files, source=app, entry="answer")
        before = request("api", **call)
        self.assertEqual(request("run", **call)["observation"]["result"], 300)
        files["data.vive"] = source.replace("Second=9", "Second=4")
        self.assertEqual(before, request("api", **call))
        files["data.vive"] = source.replace("First=1", "First=2")
        with self.assertRaises(Diagnostic):
            request("run", **call)

    def test_supplied_columns_set_the_capture_count_and_default(self):
        book = "pub codes Charges columns fee:u8 fee2:u8\n  Now 1 2\n  Next 4 2\n"
        source = """import retail (Charges as Rate)
codes Tax = Base=10
pub fragment Add(place dst,syntax book,static n,static tax,xs:word[n],syntax member=book::Now,static due=(member.fee + tax))
  dst = xs[0] +% due
pub fn run() -> out:word
  expand Add(out,Rate,Rate::Now.fee2,Tax::Base,[20,30])
"""
        query = dict(path="price.vive", source=source, files={"retail.vive": book})
        params = request("api", **query)["templates"]["Add"]["parameters"]
        self.assertEqual(params[-1]["default"], "(member.fee + tax)")
        self.assertEqual(request("run", entry="run", **query)["observation"]["result"], 31)
        other = dict(query, source=source.replace("[20,30])", "[20,30],Rate::Next)"))
        self.assertEqual(request("run", entry="run", **other)["observation"]["result"], 34)
        query["files"]["retail.vive"] = book.replace("Now 1 2", "Now 1 3")
        with self.assertRaisesRegex(Diagnostic, "requires 3 positional elements"):
            request("run", entry="run", **query)

    def test_explicit_labels_select_a_private_catalog_dimension(self):
        source = """codes Shape columns cells mask:u8
  First 2 1
  Second 3 2
pub family Build name key col
  pub fn name(v:word[Shape::{key}.{col}]):word => v[0]
"""
        app = """import data (Build)
instantiate Build calc First `mask`
pub fn answer():word => calc([300])
"""
        grouped = source.replace("pub fn name(v:word[Shape::{key}.{col}])",
                                 "places v:word[Shape::{key}.{col}]\n  pub fn name(v)")
        for body in (source, grouped):
            files = {"data.vive": body}
            call = dict(path="app.vive", files=files, source=app, entry="answer")
            self.assertEqual(request("run", **call)["observation"]["result"], 300)
            files["data.vive"] = body.replace("First 2 1", "First 2 3")
            with self.assertRaises(Diagnostic):
                request("run", **call)

    def test_caller_syntax_preserves_the_rest_of_a_generated_heading(self):
        source = """type Width = word
pub family Build name initial
  pub fn {name}(x:Width=initial, y:word=1):word => word(x) + y
"""
        files = {"data.vive": source}
        client = """import data (Build)
instantiate Build calc 300
pub fragment Read place out syntax task
  out = task()
pub fn answer() -> out:word
  expand Read out calc
"""
        call = dict(path="root.vive", files=files, entry="answer", source=client)
        self.assertEqual(request("run", **call)["observation"]["result"], 301)
        files["data.vive"] = source.replace("=1", "=7")
        self.assertEqual(request("run", **call)["observation"]["result"], 307)
        calc, = request("api", **dict(call, entry="calc"))["functions"]
        self.assertEqual(calc["logical"]["defaults"], {"x": "300", "y": "7"})
        for edit in (source.replace("=1", ""), source.replace("= word", "= u8")):
            files["data.vive"] = edit
            with self.assertRaises(Diagnostic):
                request("run", **call)

    def test_generated_headings_follow_namespace_defaults_until_dedent(self):
        body = """pub family Build name
  places: word
  namespace name
    places: u16
    static for suffix in [A B]
      pub fn read_{suffix} x -> y => x
  pub fn wide x -> y => x
"""
        files = {"data.vive": body}
        call = dict(path="root.vive", files=files, entry="answer", source="""import data (Build)
instantiate Build calc
pub fn answer():word => word(calc_read_A(300)) + wide(65536)
""")
        self.assertEqual(request("run", **call)["observation"]["result"], 65836)
        for old, new in (("word", "u16"), ("u16", "u8"), ("A B", "B"), ("namespace name", "namespace old")):
            files["data.vive"] = body.replace(old, new)
            with self.assertRaises(Diagnostic):
                request("run", **call)

    def test_a_fragment_input_retains_its_supplier_through_an_import_alias(self):
        seller = """pub fragment Digit(place x)
  x = x *% 10 +% 3
pub fragment Send(place dst,syntax action)
  expand action(dst)
"""
        buyer = """import seller (Send as Emit, Digit as Three)
pub fragment Digit(place x)
  x = x *% 10 +% 2
pub fn run():word
  x := 0
  expand Emit(x,Digit)
  expand Emit(x,Three)
  expand Emit(x,Digit)
  return x
"""
        src = dict(path="buyer.vive", source=buyer, files={"seller.vive": seller})
        self.assertEqual(request("run", entry="run", **src)["observation"]["result"], 232)

    def test_a_computed_fragment_name_is_bound_as_an_input(self):
        src = """fragment Write_L(place x)
  x += 3
fragment Call(place x,syntax action)
  expand action(x)
fragment Twice(place x,syntax key=L,syntax action=Write_{key})
  expand action(x)
  expand Call(x,Write_{key})
pub fragment Send(place x)
  expand Twice(x)
"""
        buyer = "import seller (Send)\npub fn run():word\n  x := 0\n  expand Send(x)\n  return x\n"
        files = {"seller.vive": src}
        out = request("run", entry="run", path="buyer.vive", source=buyer, files=files)
        self.assertEqual(out["observation"]["result"], 6)
        for target in ("Write_{key}", "`Write_`{key}"):
            with self.assertRaisesRegex(Diagnostic, "complete fragment name"):
                request("api", path="seller.vive", source=src.replace("Call(x,Write_{key})", target + "(x)"))

    def test_spliced_blocks_keep_the_callers_lexical_scope(self):
        seller = """pub fragment Wrap()
  ..body
pub fragment Pass()
  ..body
"""
        buyer = """import seller (Wrap,Pass)
pub fn run():word
  x := 0
  expand Wrap()
    static for n in [1 2]
      expand Pass()
        x = x +% n
  expand Wrap()
    static if 1 == 0
      x = 9
  return x
"""
        src = dict(path="buyer.vive", source=buyer, files={"seller.vive": seller})
        self.assertEqual(request("run", entry="run", **src)["observation"]["result"], 3)

        src["source"] = """import seller (Wrap)
pub proc run in dst?:word ok = dst err =
  expand Wrap()
    set dst 7
  return ok
end
"""
        self.assertEqual(request("run", entry="run", **src)["observation"]["result"], 7)

    def test_a_column_and_a_fragment_can_share_the_same_name(self):
        lib = """fragment Add(place dst,syntax step)
  dst = dst +% step
fragment Apply(place dst,syntax action,syntax n)
  expand action(dst,n)
pub fragment Sum(place x)
  static for lane in [2 3]
    expand Add(x,lane)
    expand Apply(x,Add,lane)
"""
        src = "import lib (Sum)\npub fn run():word\n  x := 0\n  expand Sum(x)\n  return x\n"

        for column in ("lane", "Add"):
            args = dict(path="app.vive", source=src, files={"lib.vive": lib.replace("lane", column)})
            self.assertEqual(request("run", entry="run", **args)["observation"]["result"], 10)

    def test_supplied_procedures_retain_their_issuer_at_each_call(self):
        files = {
            "one.vive": "pub fn project(n:word):word => n +% 1\n",
            "two.vive": "pub fn project(n:word):word => n +% 2\n",
            "seller.vive": """pub fragment Apply(place dst, syntax target, syntax second)
  first := target(3)
  static for selected in [target second]
    let next:word
    invoke selected(first,next)?
    first = next
  dst = first
""",
        }
        for supplier, expected in (("one", 113), ("two", 154)):
            source = f"""import seller (Apply)
import {supplier} as src
pub fn run():word
  let left right:word
  advance := fn(n:word) => n *% 2
  expand Apply(left,src.project,advance)
  expand Apply(right,advance,src.project)
  return 10 * left + right
"""
            q = dict(source=source, files=files, path="buyer.vive")
            self.assertEqual(request("run", entry="run", **q)["observation"]["result"], expected)

    def test_packed_layout_follows_the_selected_receiver(self):
        provider = """codes Fee = Extra=1
codes Tokens columns label:bytes
  Red "a0"
  Blue "b0"
record Leaf row:word derive copy forget
fn Leaf_read(c:Leaf, step:word=0):word => c.row +% step
fn pick(n:word=0):word => n
pub fragment Get(place dst,syntax format)
  rows:Leaf[2] := [Leaf(0), Leaf(1)]
  dst = word(Tokens::label[rows[pick() +% Fee::Extra].read()].{format}[0])
"""
        source = "pub import lib (Get)\npub fn probe() -> dst:word\n  expand Get(dst,u16le)\n"
        call = dict(path="app.vive", source=source, files={"lib.vive": provider})
        self.assertEqual(request("run", entry="probe", **call)["observation"]["result"], 0x3062)
        original = request("api", **call)["templates"]["Get"]
        call["files"]["lib.vive"] = provider.replace("pick", "select")
        self.assertEqual(original, request("api", **call)["templates"]["Get"])
        call["source"] = source.replace("u16le", "u16be")
        self.assertEqual(request("run", entry="probe", **call)["observation"]["result"], 0x6230)
        self.assertEqual(original, request("api", **call)["templates"]["Get"])

    def test_generated_arms_bind_supplied_and_private_destinations(self):
        provider = """fn put(edit dst:word, key:word):word
  dst = key
  return key
pub fragment Fill(place dst, syntax key)
  match 0
    static for K in [0]
      K => spare:word := put(edit dst,key:8)
    _ => let tmp:word, key:word
"""
        app = """import cells (Fill)
pub fn run():word
  out := 0
  spare := 3
  expand Fill(out,score)
  return spare +% out
"""
        result = request("run", path="app.vive", source=app, files={"cells.vive": provider}, entry="run")
        self.assertEqual(result["observation"]["result"], 11)

        clash = """pub fn run():word
  match 0
    static for key in [score]
      0 => let score:word, key:word
    _ => return 5
  return 3
"""
        with self.assertRaisesRegex(Diagnostic, "duplicate local 'score'"):
            request("check", path="app.vive", source=clash)

    def test_continued_types_bind_destinations_and_keep_argument_labels(self):
        provider = """pub fragment Make(syntax key)
  key:word[(
    2)] := [3,8]
"""
        caller = """import cells (Make)
fn read(key:word):word => key
pub fn run():word
  expand Make(source)
  static expand key in [picked]
    let spare:word[(
      2)], key:word
    key = read(key:source[1])
  return picked
"""
        reply = request("run", path="app.vive", entry="run", source=caller, files={"cells.vive": provider})
        self.assertEqual(reply["observation"], {"status": "ok", "result": 8})

    def test_indexed_updates_select_each_field_after_its_coordinate(self):
        library = """codes Fee = Extra=1
pub record Leaf x y:word derive copy forget
pub record Tree leaves:Leaf[1] derive copy forget
pub record Forest rows:Tree[1] derive copy forget
fn total(x y:word):word => x +% y
fn pick(edit count:word,n:word=3):word
  count +%= 1
  guard count == n
  return 0
pub fragment Get(place forest,place count,syntax key)
  delta := Leaf(1,2)
  forest.rows[pick(edit count,1)].leaves[pick(edit count,2)].{key} +%= total(..delta) +% pick(edit count) +% Fee::Extra
"""
        source = """pub import lib (Leaf, Tree, Forest, Get)
pub fn probe() -> calls dst:word
  forest := Forest([Tree([Leaf(2,0)])])
  count := 0
  expand Get(forest,count,{key})
  return count, forest.rows[0].leaves[0].x
"""
        def selected(text, key, value):
            call = dict(path="app.vive", source=source.format(key=key), files={"lib.vive": text})
            self.assertEqual(request("run", entry="probe", **call)["observation"]["result"], [3, value])
            return request("api", **call)["templates"]["Get"]

        original = selected(library, "x", 6)
        self.assertEqual(selected(library.replace("pick", "locate"), "x", 6), original)
        self.assertEqual(selected(library, "y", 2), original)

    def test_selected_call_binds_named_and_positional_inputs(self):
        source = """import book (Quote)
fn pick(x y:word) -> out:word
  out = x *% 10 +% y
pub fn probe() -> dst:word
  expand Quote(dst,1,2,pick)
"""
        head = "pub fragment Quote(place dst, left:word, right:word, syntax worker)\n"

        for body in ("  dst = worker(left,right)\n", "  invoke worker(left,right,dst)?\n"):
            named = body.replace("left,right", "x:left,y:right").replace(",dst)", ",out:dst)")
            for form, result in ((body, 12), (named, 12), (body.replace("left,right", "right,left"), 21)):
                call = dict(source=source, path="buyer.vive", entry="probe", files={"book.vive": head + form})
                self.assertEqual(request("run", **call)["observation"]["result"], result)

    def test_supplied_calls_override_declared_defaults(self):
        library = """codes Fee = Extra=1 Off=13 Due=14
pub fragment Apply(place dst,syntax handler)
  first := nameof(Fee, handler(b:7)).len +% handler(b:7) +% word(Fee::Extra)
  invoke handler(..,7,dst)?
  dst +%= first
"""
        for a, b in ((-2, 7), (-2, 8), (-3, 7)):
            source = f"""import lib (Apply)
pub fn choose(a:i8={a}, b:word={b}) -> out:word
  out = word(a +% 9) +% b
pub fn probe() -> dst:word
  expand Apply(dst,choose)
"""
            call = dict(path="app.vive", source=source, files={"lib.vive": library})
            result = request("run", entry="probe", **call)["observation"]["result"]
            self.assertEqual(result, 2 * (a + 16) + 4)
            worker, = request("api", entry="choose", **call)["functions"]
            self.assertEqual(worker["logical"]["defaults"], {"a": str(a), "b": str(b)})

    def test_a_generic_call_skips_the_alias_shadowed_by_its_parameter(self):
        for ty, width in (("u8", 8), ("u32", 32)):
            src = f"""family Declare name value
  type name = value
instantiate Declare T {ty}
fn width<S:integer, Item>():word => S.bit_width
family Make name
  proc name<T:integer>(dst?:word) ok = dst err =
    call width<T,T[2]> dst ?
    return ok
  end
instantiate Make show
pub fn run():word => show<u16>()
pub fn direct():word => width<T,T[2]>()
"""
            q = dict(path="app.vive", source=src)
            self.assertEqual(request("run", entry="run", **q)["observation"]["result"], 16)
            self.assertEqual(request("run", entry="direct", **q)["observation"]["result"], width)

    def test_issued_fields_keep_type_suppliers_and_counts_in_order(self):
        selections = []
        for supplier in ("one", "two"):
            source = f"""import {supplier} (Elem)
codes Count = Pair=2
pub family Make name Item
  pub record name
    items:Item[Count::Pair]
    last:Item
    derive copy forget
instantiate Make Cell Elem
pub fn run():word => sizeof<Cell>()
"""
            q = dict(path="app.vive", source=source, files={supplier + ".vive": "pub type Elem = u8\n"})
            self.assertEqual(request("run", entry="run", **q)["observation"]["result"], 3)
            cell, = request("api", **q)["nominals"]
            fields = cell["fields"]
            self.assertEqual([field["name"] for field in fields], ["items", "last"])
            self.assertEqual(fields[0]["ty"]["count"], 2)
            selections.append(cell["fieldTypes"])
        self.assertNotEqual(*selections)

    def test_physical_type_arguments_keep_suppliers_of_issued_aliases(self):
        for supplier, width in (("one", 8), ("two", 16)):
            source = f"""import {supplier} (Elem)
family Define name value
  type name = value
instantiate Define Item Elem
fn size<T:integer>():word => T.bit_width
pub proc run(result?:word) ok = result err =
  call size<Item> result ?
  return ok
end
"""
            files = {supplier + ".vive": f"pub type Elem = u{width}\n"}
            result = request("run", source=source, path="app.vive", files=files, entry="run")
            self.assertEqual(result["observation"]["result"], width)

    def test_explicit_call_types_reach_logical_and_physical_workers(self):
        worker = "pub fn size<T:integer>():word => T.bit_width\n"
        files = {
            "one.vive": worker, "two.vive": worker,
            "small.vive": "pub type Elem = u8\n",
            "wide.vive": "pub type Elem = u16\n",
            "lib.vive": """fn width<T:integer>():word => T.bit_width
pub fragment Read(place dst,syntax Item)
  dst = width<Item>()
pub family Make name target
  pub proc name(value?:word) ok = value err =
    call target value ?
    return ok
  end
""",
        }
        for supplier, target, expected in (("small", "one", 8), ("wide", "one", 16), ("small", "two", 8)):
            source = f"""import {supplier} (Elem)
import lib (Read, Make)
import {target} (size)
instantiate Make raw size<Elem>
pub fn run() -> count:word
  expand Read(count,Elem)
"""
            q = dict(path="app.vive", source=source, files=files)
            for entry in ("raw", "run"):
                self.assertEqual(request("run", entry=entry, **q)["observation"]["result"], expected)
            if target == "two":
                q["files"] = {**files, "two.vive": worker.replace("T.bit_width", "T.bit_width +% 1")}
                self.assertEqual(request("run", entry="raw", **q)["observation"]["result"], 9)
                self.assertEqual(request("run", entry="run", **q)["observation"]["result"], 8)

    def test_only_published_rows_pin_order_through_copied_defaults(self):
        lib = """fragment Add(place dst, static digit, fee:word=word({digit}))
  dst = dst *% 10 +% fee +% 1
fragment Step(place dst, static first, static enabled)
  static if enabled == 1
    static next := first
    expand Add(dst,next)
fragment Many(place dst, syntax rows)
  static for (bit,ctrl,_) in rows
    expand Step(dst,bit,ctrl)
pub fragment Choose(place dst)
  dst = 0
  expand Many(dst,ROWS)
"""
        app = "import lib (Choose)\npub fn main() -> out:word\n  expand Choose(out)\n"
        inline = lib.replace("static next := first\n    expand Add(dst,next)", "expand Add(dst,first + 0)")
        typed = "type T_0 = u8\ntype T_2 = u16\n" + lib.replace("word=word({digit})", "T_{digit}=0")
        typed = typed.replace("+% fee", "+% (word(fee -% 1) >> 15)")
        table = lib.replace("expand Many(dst,ROWS)", "expand Many(dst)")
        default = table.replace("syntax rows)", "syntax rows=`for`)")
        prices = default.replace(
            "expand Step(dst,bit,ctrl)", "static if ctrl == 1\n      dst = dst *% 10 +% word(Rate::D{bit})")
        qualified = prices.replace("word(Rate::D{bit})", "word(bit)")
        public = prices.replace("pub fragment Choose(place dst)", "pub fragment Choose(place dst,syntax pairs)")
        public = public.replace("expand Many(dst)", "expand Many(dst,pairs)")
        for form, digit in ((lib, 3), (inline, 3), (typed, 2), (default, 3), (prices, 3),
                            (qualified, 3), (public, 3)):
            caller = app
            if form == public:
                caller = app.replace("(Choose)", "(Choose,`for` as Rows)").replace("Choose(out)", "Choose(out,Rows)")
            pins = []
            for left, right, on, other, value in ((2, 0, 1, 9, 101 + 10 * digit),
                                                  (0, 2, 1, 9, 110 + digit),
                                                  (2, 0, 0, 9, 10 + digit),
                                                  (2, 0, 1, 7, 101 + 10 * digit)):
                rows = [(0, 1, 9), (0, 0, 9), (left, 1, 9), (right, on, other)]
                if form == qualified:
                    rows = [(f"Rate::D{x}", y, z) for x, y, z in rows]
                if "ROWS" in form:
                    body = form.replace("ROWS", str(rows))
                else:
                    body = "static table `for`\n" + "".join(f"  {x} {y} {z}\n" for x, y, z in rows) + form
                if form == public:
                    body = "pub " + body
                if form in (prices, qualified, public):
                    body = "codes Rate = D0=1 D2=3\n" + body
                pins.append(request("api", path="lib.vive", source=body)["fingerprint"])
                run = request("run", path="app.vive", source=caller, files={"lib.vive": body}, entry="main")
                self.assertEqual(run["observation"]["result"], value)
            self.assertEqual(len(set(pins)), 4 if form == public else 1)
            if form == public:
                replacement = app.replace("Choose(out)", "Choose(out,[(2,1,0)])")
                run = request("run", path="app.vive", source=replacement, files={"lib.vive": body}, entry="main")
                self.assertEqual(run["observation"]["result"], 3)

    def test_inferred_storage_resolves_both_parts_of_a_mixed_count(self):
        source = """import maker (Make)
instantiate Make Cell (2+2)
pub fn count():word
  token := Cell(..0)
  with move token
    return token.hidden.len
"""
        provider = """codes Local = Extra=1
pub family Make name N
  resource name hidden:u8[N+Local::Extra]
"""

        def use(expr, extra, value):
            q = dict(path="buyer.vive", source=source.replace("2+2", expr),
                     files={"maker.vive": provider.replace("Extra=1", f"Extra={extra}")}, entry="count")
            self.assertEqual(request("run", **q)["observation"]["result"], value)

        use("2+2", 1, 5)
        use("1+3", 2, 6)
        use("2+3", 1, 6)

    def test_reusing_a_supplied_type_preserves_each_arguments_binding(self):
        provider = """pub record Pair<X,Y> left:X right:Y derive copy forget
pub family Make name A B
  type Held = A
  pub record name inside:Pair<A,A> tail:B derive copy forget
"""
        source = """import maker (Make)
pub type Left = u8[2][2]
pub type Right = u8[2][2]
instantiate Make Cell {first} {second}
pub fn size():word => sizeof<Cell>()
"""

        def use(pair, first, second):
            q = dict(path="app.vive", source=source.format(first=first, second=second),
                     files={"maker.vive": provider.replace("Pair<A,A>", pair)})
            self.assertEqual(request("run", entry="size", **q)["observation"]["result"], 12)
            return next(n["fieldTypes"] for n in request("api", **q)["nominals"] if n["name"] == "Cell")

        left, right = "Left", "Right"
        base = use("Pair<A,A>", left, left)
        self.assertEqual(base, use("Pair<Held,Held>", left, left))
        first = use("Pair<Held,Held>", right, left)
        second = use("Pair<Held,Held>", left, right)
        self.assertNotEqual(base, first)
        self.assertNotEqual(base, second)
        self.assertNotEqual(first, second)

    def test_a_buyer_can_publish_inputs_without_exposing_resource_storage(self):
        supplier = """codes Local = Cost=3
pub family Make name T Count
  resource name hidden:T tail:u8[Count+Local::Cost]
"""
        source = """import maker (Make)
import color (Elem)
pub import prices (Rate)
pub type Input = Elem[2]
instantiate Make Cell Input Rate::Base
pub proc use(dst?:word) ok = dst err =
  locals token:Cell
  set dst 7
  return ok
end
"""

        def selections(buyer, seller):
            q = dict(path="buyer.vive", source=buyer, files={
                "prices.vive": "pub codes Rate = Base=2\n", "twin.vive": "pub codes Rate = Base=2\n",
                "maker.vive": seller, "color.vive": "pub type Elem = u8\n",
                "shade.vive": "pub type Elem = u8\n"})
            self.assertEqual(request("run", entry="use", **q)["observation"]["result"], 7)
            facts = request("api", **q)
            self.assertNotIn("Local", json.dumps(facts))
            return facts["aliases"]["Input"], facts["codes"]["Rate"]

        indirect = """codes Local = Cost=3
pub family Make name T Count
  type Rows = u8[Count+Local::Cost]
  record Inner tail:Rows hidden:T derive copy forget
  resource name inside:Inner
"""
        base = selections(source, supplier)
        self.assertEqual(base, selections(source, indirect))
        for seller in (supplier, indirect):
            with self.subTest(seller=seller):
                self.assertEqual(base, selections(source, seller.replace("Cost=3", "Cost=4")))
                self.assertNotEqual(base, selections(source.replace("import prices", "import twin"), seller))
                self.assertNotEqual(base, selections(source.replace("import color", "import shade"), seller))

    def test_size_queries_preserve_private_layouts_and_expose_declared_fields(self):
        source = """family Palette name
  static table {name}
    coral 1
    moss 2
instantiate Palette(Labels)
record Strip ..Labels:u8 derive copy forget
pub opaque record Hidden tile:Strip derive copy forget
pub fn size():word => sizeof<Hidden>()
pub family Query name
  pub fn {name}():word => sizeof<Hidden>()
instantiate Query(issued)
pub sealed variant Reply = Empty | Taken tile:Strip derive copy forget
pub fn accept(row:&Reply):word => 0
pub fragment Measure(place dst)
  dst = sizeof<Hidden>()
pub fn count()->out:word
  expand Measure(out)
"""

        def report(src, size):
            query = dict(path="app.vive", source=src)
            offers = []
            for name in ("count", "issued", "size"):
                self.assertEqual(request("run", entry=name, **query)["observation"]["result"], size)
                offers.append(request("api", entry=name, **query))
            return offers, request("api", entry="accept", **query)["nominals"]

        offers, reply = report(source, 2)
        self.assertNotIn("coral", json.dumps(offers))
        renamed, fields = report(source.replace("coral", "ochre"), 2)
        self.assertEqual(renamed, offers)
        self.assertNotEqual(fields, reply)
        wider, _ = report(source.replace("moss 2", "moss 2\n    gold 3"), 3)
        self.assertEqual(wider, offers)
        visible = source.replace("Hidden tile:", "Hidden read tile:")
        hidden = next(n for n in request("api", path="app.vive", source=visible)["nominals"]
                      if n["name"] == "Hidden")
        self.assertEqual(hidden["fields"][0]["name"], "tile")

    def test_spread_reads_a_whole_quoted_collection_and_field(self):
        source = """import names as source
pub record Row ..source.`Labels-Q`:u16 derive copy forget
pub fn run():word
  row := Row(13,4)
  return row.`cost-a`.bits
"""
        for labels in ("pub static table `Labels-Q`\n  `cost-a`\n  tail\n",
                       "pub variant `Labels-Q` = `cost-a` | tail\n"):
            call = dict(path="buyer.vive", files={"names.vive": labels}, entry="run")
            self.assertEqual(request("run", source=source, **call)["observation"]["result"], 13)
            with self.assertRaisesRegex(Diagnostic, "hyphenated name"):
                request("run", source=source.replace("`Labels-Q`", "Labels-Q"), **call)

    def test_spread_carries_generated_labels_into_an_ordinary_record(self):
        data = """pub family Palette name
  pub static table {name}
    red 1
    blue 2
instantiate Palette(Fields)
"""
        source = """import palette (Fields)
pub record Pixel ..Fields:u8 derive copy forget
pub record Pair a:Pixel b:Pixel derive copy forget
pub fn bytesUsed():word => sizeof<Pair>()
pub fn channels()->out:word
  out = 0
  static for name in Pixel(..)
    out +%= 1
"""

        def use(rows, count):
            query = dict(path="app.vive", source=source, files={"palette.vive": rows})
            self.assertEqual(request("run", entry="channels", **query)["observation"]["result"], count)
            self.assertEqual(request("run", entry="bytesUsed", **query)["observation"]["result"], count * 2)
            pixel = next(n for n in request("api", **query)["nominals"] if n["name"] == "Pixel")
            return [f["name"] for f in pixel["fields"]]

        self.assertEqual(use(data, 2), ["red", "blue"])
        self.assertEqual(use(data.replace("blue 2", "blue 9"), 2), ["red", "blue"])
        self.assertEqual(use(data.replace("blue 2", "blue 2\n    green 3"), 3), ["red", "blue", "green"])
        self.assertEqual(use(data.replace("red 1\n    blue 2", "blue 2\n    red 1"), 2), ["blue", "red"])

    def test_static_rows_and_record_fields_keep_distinct_generated_suppliers(self):
        body = """family Make name n
  pub static table {name}
    2
    n
family Form name col
  pub record {name} {col}:u8
instantiate Make(Fee,1)
instantiate Form(Fee,item)
pub fn price()->total:word
  total = 0
  static for x in Fee
    total = total *% 10 +% word(x)
pub fn count()->total:word
  total = 0
  static for x in Fee(..)
    total +%= 1
"""

        def observe(source, expected):
            query = dict(path="buyer.vive", source=source)
            self.assertEqual(request("run", entry="price", **query)["observation"]["result"], expected)
            self.assertEqual(request("run", entry="count", **query)["observation"]["result"], 1)
            view = request("api", **query)
            return {"price": view["tables"]["Fee"], "count": view["nominals"]}

        base = observe(body, 21)
        price = observe(body.replace("Fee,1", "Fee,3"), 23)
        fields = observe(body.replace("Fee,item", "Fee,next"), 21)
        self.assertEqual(price["count"], base["count"])
        self.assertNotEqual(price["price"], base["price"])
        self.assertEqual(fields["price"], base["price"])
        self.assertNotEqual(fields["count"], base["count"])

    def test_checked_table_rows_keep_the_supplying_catalog(self):
        files = {
            "data.vive": """codes Rate = A=8 B=9
pub static table Items =
  static a := Rate::A
  static b := Rate::B
  a 7
  b 6
  a 5
""",
            "reader.vive": """codes Rate = A=5 B=6
pub fragment Take(place dst, syntax values)
  static for (price,_) in values
    dst = dst *% 10 +% word(price)
""",
            "issuer.vive": """pub import data (Items)
import reader (Take)
pub codes Rate = A=1 B=3
pub fragment Offer(place dst, syntax rows)
  dst = 0
  expand Take(dst,rows)
""",
        }
        app = """import issuer (Offer,Items)
codes Rate = A=2 B=4
pub fn probe()->dst:word
  expand Offer(dst,Items)
"""
        override = app.replace("Offer(dst,Items)", "Offer(dst,[(Rate::B,8),(Rate::A,7)])")

        def use(source, expected):
            src = dict(source=source, path="buyer.vive", files=files)
            self.assertEqual(request("run", entry="probe", **src)["observation"]["result"], expected)

        use(app, 898)
        use(override, 42)
        use(override.replace("Rate", "Local"), 42)
        files["data.vive"] = files["data.vive"].replace("b 6", "b 5")
        use(app, 898)
        files["data.vive"] = files["data.vive"].replace("b 5\n  a", "a 5\n  b")
        use(app, 889)
        use(override, 42)

    def test_bundled_owners_share_a_checked_import_closure(self):
        with tempfile.TemporaryDirectory() as directory:
            entry = Path(directory) / 'client.vive'
            entry.write_text("""import std.owned_vector (vector_init)
import std.owned_deque (deque_init)
pub fn main():bool
  using rows := vector_init<word>(4)
  using queue := deque_init<word>(2)
  return true
""")
            outer = entry.with_name('outer.vive')
            outer.write_text('import client\npub fn run():bool => client.main()\n')
            self.assertIs(request('run', path=outer, entry='run')['observation']['result'], True)
            captured = Graph(outer, outer.read_bytes())
            self.assertTrue(captured.unchanged())
            self.assertLessEqual(set(Graph(entry, entry.read_bytes()).physical_files()),
                                 set(captured.physical_files()))

    def test_standard_name_and_local_file_select_different_inputs(self):
        fields = dict(entry='lower_bound', inputs=['span:1,3,6', 4],
                      files={'std/search.vive': 'pub fn lower_bound(data:span, key:word):word => 7\n'})
        self.assertEqual(request('run', path='std.search', **fields)['observation']['result'], 2)
        self.assertEqual(request('run', path='std/search.vive', **fields)['observation']['result'], 7)
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory)
            installed = entry_path('std.search', project)
            (project / 'std.search').touch()
            self.assertEqual(entry_path('std.search', project), installed)

    def test_collection_client_imports_share_the_checked_workers(self):
        with tempfile.TemporaryDirectory() as directory:
            client = Path(directory) / 'client.vive'
            shutil.copy(HERE.parents[2] / 'core/std/tests/queues/lib.vive', client)
            outer = client.with_name('outer.vive')
            outer.write_text('import "client.vive"\npub fn run():word\n  client.verify()\n  return 7\n')
            self.assertEqual(request('run', path=outer, entry='run')['observation']['result'], 7)

    def test_standard_import_and_quoted_namesake_keep_both_sources(self):
        with tempfile.TemporaryDirectory() as directory:
            entry = Path(directory) / 'entry.vive'
            local = entry.parent / 'std/bit_count.vive'
            local.parent.mkdir()
            named = 'import std.bit_count as bundled\n'
            quoted = 'import "std/bit_count.vive" as project\n'
            for imports in (named + quoted, quoted + named):
                entry.write_text(imports + 'pub fn run(n:word):word => '
                                 'bundled.bits_count_ones(n) + project.bits_count_ones(n)\n')
                local.write_text('pub fn bits_count_ones(n:word):word => 30\n')
                graph = Graph(entry, entry.read_bytes())
                self.assertTrue(graph.unchanged())
                self.assertEqual(graph.source_files()['std/bit_count.vive'], local.read_text())
                self.assertEqual(request('run', path=entry, entry='run', inputs=[3])['observation']['result'], 32)
                local.write_text('pub fn bits_count_ones(n:word):word => 40\n')
                self.assertFalse(graph.unchanged())

            installed = entry_path('std.bit_count', entry.parent)
            local.unlink()
            local.symlink_to(installed)
            graph = Graph(entry, entry.read_bytes())
            self.assertTrue(graph.unchanged())
            local.unlink()
            shutil.copyfile(installed, local)
            self.assertFalse(graph.unchanged())

    def test_transitive_standard_sources_survive_project_relocation(self):
        with tempfile.TemporaryDirectory() as directory:
            entry = Path(directory) / 'entry.vive'
            entry.write_text('pub import std.words (total)\n'
                             'pub import std.crc32 (crc32_ieee_update)\n')
            sources = Graph(entry, entry.read_bytes()).sources()
            moved = entry.parent / 'nested' / entry.name
            moved.parent.mkdir()
            entry.rename(moved)
            self.assertEqual(Graph(moved, moved.read_bytes()).sources(), sources)

    def test_transitive_file_import_resolves_relative_to_its_caller(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'app').mkdir()
            entry = root / 'app/entry.vive'
            entry.write_text('import "../helper.vive" (count)\npub fn go(n:word):word => count(n)\n')
            (root / 'helper.vive').write_text('import "bits.vive" (count_ones)\n'
                                              'pub fn count(n:word):word => count_ones(n)\n')
            bits = root / 'bits.vive'
            bits.write_text('pub import std.bit_count (bits_count_ones as count_ones)\n')
            call = dict(path=entry, entry='go', inputs=[3])
            self.assertEqual(request('run', **call)['observation']['result'], 2)
            graph = Graph(entry, entry.read_bytes())
            self.assertTrue(graph.unchanged())
            self.assertIn('../bits.vive', graph.sources())
            bits.write_text('pub fn count_ones(n:word):word => 30\n')
            self.assertFalse(graph.unchanged())
            self.assertEqual(request('run', **call)['observation']['result'], 30)

    def test_requested_entry_retarget_invalidates_an_equal_byte_graph(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            for name in ('first', 'second'):
                target = root / name
                target.mkdir()
                (target / 'entry.vive').write_text('pub fn run(x:bool):bool => x\n')
            alias = root / 'active'
            alias.symlink_to('first', target_is_directory=True)
            requested = alias / 'entry.vive'
            graph = Graph(requested, requested.read_bytes())
            self.assertTrue(graph.unchanged())

            replacement = root / 'next'
            replacement.symlink_to('second', target_is_directory=True)
            replacement.replace(alias)
            self.assertFalse(graph.unchanged())

    def fixture(self, root):
        root.mkdir(exist_ok=True)
        for path in (HERE/'fixtures').glob('*.vive'):
            shutil.copy(path,root/path.name)
        return root/'entry.vive'

    def test_visibility_nominality_and_loading_refusals(self):
        cases = json.loads((HERE/'lookup.json').read_text())['cases']
        for case in cases:
            with self.subTest(case=case['id']):
                with self.assertRaises(Diagnostic) as caught:
                    request('check', path=HERE/'fixtures/entry.vive', source=case['source'], files=case['files'])
                error = caught.exception
                self.assertEqual(error.code, case['diagnostic'])
                self.assertEqual(Path(error.token.source).name, case['at'])
                self.assertIn(case['mentions'], error.message)

    def test_cyclic_imports_can_forward_an_unnameable_domain(self):
        files = {
            'a.vive': """domain Hidden = 0..=9
import b (descend)
pub fn hide(n:word):Hidden => Hidden(n)
pub fn reveal(n:Hidden):word => word(n)
pub fn climb(n:word):word
  if n == 0 return 2
  return descend(n - 1)
""",
            'b.vive': """import a (climb)
pub fn descend(n:word):word
  if n == 0 return 1
  return climb(n - 1)
""",
        }
        source = """pub domain Digit = 0..=9
import a (climb, reveal, hide)
pub fn run(n:word):word
  value := hide(n)
  return climb(n) + reveal(value)
"""
        fields = dict(path='entry.vive', files=files)
        for n, value in ((0, 2), (1, 2), (2, 4), (10, None)):
            got = request('run', **fields, source=source, entry='run', inputs=[n])['observation']
            self.assertEqual(got, dict(status='err' if value is None else 'ok', result=value))
        for edit in (source.replace('a (climb', 'a (Hidden, climb'), source.replace('reveal(value)', 'reveal(Digit(5))')):
            with self.assertRaises(Diagnostic) as caught:
                request('check', **fields, source=edit)
            self.assertIn('Hidden', caught.exception.message)

    def test_alias_diamond_private_names_and_closed_api(self):
        path = HERE/'fixtures/entry.vive'
        graph = Graph(path, path.read_bytes())
        self.assertEqual(set(graph.source_files()),
                         {'entry.vive', 'units.vive', 'left.vive', 'right.vive', 'other.vive', 'std/result.vive'})
        signatures = {s['name']: s for s in request('signature', path=path)['signatures']}
        for name in ('alias', 'left.forward', 'right.forward'):
            self.assertEqual(signatures[name]['success'][0]['type'], 'Result<u.N,u.E>')
        self.assertNotIn('left.step', signatures)
        diamond = context.inspect(path, 'diamond', dependencies=True)['functions']
        twins = context.inspect(path, 'twins', dependencies=True)['functions']
        for side in ('left', 'right'):
            self.assertEqual(diamond[f'{side}.vive::forward']['calls'], ['units.vive::bump'])
            self.assertEqual(twins[f'{side}.vive::adjust']['calls'], [f'{side}.vive::step'])
        source = path.read_text().replace('as u\n', 'as q\n').replace('u.', 'q.')
        for name in ('alias', 'diamond'):
            got = request('run', path=path, source=source, entry=name, inputs=[2])
            self.assertEqual(got['observation']['result'], {'tag': 'Ok', 'payload': [3]})

    def test_signature_finds_and_expands_library_templates(self):
        files = {
            'entry.vive': 'import guide\nfn ViewFold():word => 5\n',
            'guide.vive': 'pub import std.fold (ViewFold)\npub import std.insertion_sort (SortBy)\n',
        }
        with tempfile.TemporaryDirectory() as folder:
            user = dict(path=str(Path(folder) / 'entry.vive'), files=files)
            report = request('signature', **user, entry='ViewFold')
            function, = report['signatures']
            fold, = request('signature', **user, entry='guide.ViewFold')['templates']
            self.assertEqual(function['scope'], 'local')
            self.assertEqual((fold['kind'], fold['scope']), ('family', 'imported'))
            self.assertEqual(fold['parameters'][-1], {'name': 'width', 'mode': 'syntax', 'default': '0'})
            sort, = request('signature', **user, entry='guide.SortBy')['templates']
            self.assertTrue(sort['requires_body'])
            files['entry.vive'] += f"""type Item = word
type State = word
fn combine(a b:word):word => a * 10 + b
{fold['calls'][0]['text']}
pub fn sorted():word
  rows:word[3] := [3 2 1]
  end := 3
  {sort['calls'][0]['text']}
    if prior <= item break
  return name(rows[..], 0)
"""
            self.assertEqual(request('run', **user, entry='sorted', inputs=[])['observation']['result'], 123)

    def test_template_query_uses_the_callers_scope(self):
        files = {
            'entry.vive': 'import guide\nfragment Copy x y:word\n  x = y\n',
            'guide.vive': 'import hidden\nfragment Copy out\n  out = 0\nfn keep():word => 9\n',
            'hidden.vive': 'fragment Inner x\n  x = 1\n',
        }
        with tempfile.TemporaryDirectory() as folder:
            user = dict(path=str(Path(folder) / 'entry.vive'), files=files)
            copy, = request('signature', **user)['templates']
            self.assertEqual(copy['scope'], 'local')
            self.assertEqual(copy['parameters'][1], {'name': 'y', 'type': 'word', 'mode': 'value'})
            for entry, error in [('Inner', 'S_SIGNATURE'), ('guide.keep', 'S_SIGNATURE')]:
                with self.assertRaises(Diagnostic) as refused:
                    request('signature', **user, entry=entry)
                self.assertEqual(refused.exception.code, error)

    def test_header_splice_keeps_the_declaring_scope_and_loan(self):
        files = {
            'entry.vive': 'import facade (Pair)\n',
            'facade.vive': 'import source (Both, Row)\ninstantiate Both\n',
            'source.vive': """places: u32
pub signature Row data:bytes edit part:bytes@data
pub family Both
  pub signature Pair(..left:Row, ..right:Row, count:u32=2)
""",
        }
        with tempfile.TemporaryDirectory() as folder:
            user = dict(path=str(Path(folder) / 'entry.vive'), files=files)
            pair, = request('signature', **user, entry='Pair')['templates']
            site = pair['declaration']
            self.assertEqual((Path(site['file']).name, site['line'], site['column']), ('source.vive', 4, 3))
            self.assertEqual(pair['parameters'][3], {'name': 'right.part', 'mode': 'edit', 'type': 'bytes@right.data'})
            self.assertEqual(pair['parameters'][-1]['default'], '2')
            files['entry.vive'] += f"fn count_rows({pair['calls'][0]['text']}) -> n:u32 => count\n"
            fn, = request('signature', **user, entry='count_rows')['signatures']
            self.assertEqual(fn['parameters'], pair['parameters'])

    def test_a_required_type_and_default_select_the_same_nominal(self):
        provider = """domain Small = 1..=31
pub type Y = Small
fragment Assign(place dst, syntax key, n:key, bound:word=word({key}.max))
  dst = bound +% word(n)
pub fragment Inner(place dst, place arg, syntax base, syntax T=base)
  static for kind in [T]
    expand Assign(dst,kind,arg)
"""
        client = """import lib (Inner,Y)
domain Local = 1..=31
pub fn run(x:%s) -> dst:word
  expand Inner(dst,x,Y%s)
"""
        fields = dict(path="app.vive", files={"lib.vive": provider}, entry="run", inputs=[7])
        for kind, actual in [("Y", ""), ("Local", ",Local")]:
            src = client % (kind, actual)
            self.assertEqual(request("run", source=src, **fields)["observation"]["result"], 38)
            other = "Local" if kind == "Y" else "Y"
            with self.assertRaises(Diagnostic):
                request("run", source=client % (other, actual), **fields)

    def test_shared_nominal_survives_a_same_named_generic_parameter(self):
        source = """module firm
type T = u16
signature Args(data:T)
pub fn score<T:integer>(..Args, extra:T):word => word(data +% 1) + word(extra)
pub fn test():word => score<word>(65535, 3)
"""
        def score(source):
            return request("run", path="provider.vive", source=source, entry="test")["observation"]["result"]

        self.assertEqual(score(source), 3)
        wider = source.replace("u16", "u32")
        self.assertEqual(score(wider), 65539)
        user = dict(path="provider.vive", entry="score")
        row, = request("signature", source=source, **user)["signatures"]
        self.assertEqual([p["type"] for p in row["parameters"]], ["firm.T", "T"])
        contract = request("api", source=source, **user)
        self.assertNotEqual(contract["fingerprint"], request("api", source=wider, **user)["fingerprint"])

        app = dict(path="app.vive", source="pub import firm (T, score)\n",
                   files={"firm.vive": source.replace("type T", "pub type T")}, entry="score")
        row, = request("signature", **app)["signatures"]
        self.assertEqual([p["type"] for p in row["parameters"]], ["firm.T", "T"])
        self.assertIn("firm.T", request("api", **app)["aliases"])

        dormant = source.split("pub fn")[0] + "pub signature Fixed<T:key>(..Args):word\n"
        before = request("api", path="provider.vive", source=dormant)
        after = request("api", path="provider.vive", source=dormant.replace("u16", "u32"))
        self.assertIn("firm.T", before["aliases"])
        self.assertNotEqual(before["fingerprint"], after["fingerprint"])

        opened = source.replace("type T = u16", "record T data:u16 derive copy forget")
        opened = opened.replace("Args(data:T)", "Args(row(..):T)").replace("65535, 3", ".(65535), 3")
        self.assertEqual(score(opened), 3)

    def test_scalar_byte_formats_in_imported_signatures(self):
        provider = """pub signature Row(data:bytes<u16be>)
pub signature Field(data:bytes<u16be>):word
pub fn read(..Row):word => data[0]
"""
        source = """import firm (read, Field)
pub fn first:Field => data[0]
pub fn run():word => read([1 7]) + first([3 7])
"""
        for extra in ("", "type u16be = u8\n"):
            result = request("run", path="app.vive", files={"firm.vive": provider + extra},
                             source=source, entry="run")
            self.assertEqual(result["observation"]["result"], 263 + 775)

    def test_reexported_alias_keeps_its_original_public_supplier(self):
        files = {"lib.vive": "pub type Left = u8[3]\npub type Right = u8[3]\n",
                 "relay.vive": "pub import lib (Left as Row)\n"}
        origins = []
        for module, label in [("lib", "Left"), ("relay", "Row"), ("lib", "Right")]:
            source = (f"pub import {module} ({label} as Item)\n"
                      "pub fn count():word => sizeof<Item>()\npub fn first(x:Item):u8 => x[0]\n")
            case = dict(path="app.vive", source=source, files=files)
            self.assertEqual(request("run", entry="count", **case)["observation"]["result"], 3)
            origin = request("api", **case)["typeOrigins"]["Item"]
            self.assertEqual(request("api", entry="first", **case)["typeOrigins"]["Item"], origin)
            origins.append(origin)
        self.assertEqual(origins[0], origins[1])
        self.assertNotEqual(origins[0], origins[2])

    def test_reexported_roles_use_their_own_type_parameters(self):
        fixed = """pub type Item = u8
pub fn second<U>(x:Item):Item => x
pub signature Sig<T>(x:Item):Item
signature Row(x:Item)
pub family Splice name
  pub fn name<T>(..Row):word => word(x)
pub family Build name
  pub fn name:Sig => x
"""
        app = """pub import firm (Item as T, second, Sig, Build, Splice)
instantiate Build first
instantiate Splice grouped
"""
        view = dict(path="app.vive", source=app, files={"firm.vive": fixed})
        literal = request("api", **view)
        self.assertEqual(literal["templates"]["..Sig"]["parameters"][0]["type"], "firm.Item")
        self.assertEqual(literal["aliases"]["firm.Item"], literal["aliases"]["T"])
        for entry in ("first", "grouped"):
            worker, = request("signature", entry=entry, **view)["signatures"]
            self.assertEqual(worker["parameters"][0]["type"], "firm.Item")
        selected = request("api", entry="second", **view)
        view["files"]["firm.vive"] = fixed.replace("Sig<T>(x:Item):Item", "Sig<T>(x:T):T")
        self.assertNotEqual(literal["fingerprint"], request("api", **view)["fingerprint"])
        self.assertEqual(selected, request("api", entry="second", **view))

    def test_a_captured_local_type_survives_a_matching_import_qualifier(self):
        view = dict(path="app.vive", source="""pub import hue as app (pair)
pub type T = u8
signature Part(x:T)
pub signature Sig<T>(..Part,z:app.T):word
pub family Build name
  pub fn name:Sig => word(x)
instantiate Build first
pub fn get:Sig
  return word(x +% 1) +% word(z +% 1)
""", files={"hue.vive": "pub type T = u16\npub fn pair(v:T):T => v"})
        api = request("api", **view)
        worker, = request("signature", entry="get", **view)["signatures"]
        types = [r["type"] for r in worker["parameters"]]
        issued, = request("signature", entry="first", **view)["signatures"]
        self.assertEqual([r["type"] for r in issued["parameters"]], types)
        self.assertEqual([api["aliases"][t]["resolved"]["kind"] for t in types], ["u8", "u16"])
        view["files"]["hue.vive"] = view["files"]["hue.vive"].replace("u16", "u8")
        self.assertNotEqual(api["fingerprint"], request("api", **view)["fingerprint"])
        view["source"] = view["source"].replace("as app", "as ink").replace("app.T", "ink.T")
        unshadowed = request("api", **view)
        view["files"]["old/app.vive"] = "pub type T = u32"
        view["source"] = 'import "old/app.vive" as old\n' + view["source"]
        self.assertEqual(unshadowed, request("api", **view))

    def test_three_imported_layouts_with_one_spelling_keep_their_edit_widths(self):
        app = """import mid (Store)
type Cell = bytes<u64be>
pub fn editCell(edit src:mutbytes):word
  expand Store(src,Cell)
  return 0
"""
        mid = """import last (Write)
type Cell = bytes<u32be>
pub fragment Store(place src, syntax key, syntax saved=key)
  static for localWidth in [Cell]
    expand Write(src,localWidth,saved)
"""
        last = """type Cell = bytes<u16le>
pub fragment Write(place src, syntax first, syntax second)
  src.{first}[@0] = 513
  src.{second}[@8] = 513
  src.Cell[@16] = 513
"""
        run = request("run", path="app.vive", source=app, files={"mid.vive": mid, "last.vive": last},
                      entry="editCell", inputs=["hex:" + "aa" * 24])
        expected = bytes.fromhex("00000201aaaaaaaa 0000000000000201 0102aaaaaaaaaaaa")
        self.assertEqual(bytes(run["observation"]["mutableBytes"][0]), expected)

    def test_defaults_cross_the_boundary_with_a_complete_offered_callable(self):
        provider = """fn C(x:word=4,y:word=2):word
  return x +% y
fn Cpost(x:word=3,y:word=5):word
  return x +% y
fragment Inner(place dst,syntax label,syntax bundle)
  dst = {label}(..bundle)
pub fragment Give(place dst,syntax F,syntax group)
  expand F(dst,C,group)
"""
        reader = """signature Args(x:word)
pub fragment Read(place dst,syntax label,syntax bundle)
  dst = {label}(..bundle)
pub fn probe(..arg:Args) -> dst:word
  expand Give(dst,Read,arg)
"""
        # A missing group field takes y from the callable. An unknown
        # callback can append a suffix, and a known helper can read C
        # privately. Neither case adds a promise for that use of y.
        private = provider.replace("expand F(", "expand Inner(")
        suffix = reader.replace("{label}(", "{label}post(")
        for src, callback, expected in ((provider, reader, 13), (provider, suffix, 16), (private, reader, 13)):
            for same in (False, True):
                files = {} if same else {"issuer.vive": src}
                body = (src if same else "import issuer (Give)\n") + callback
                got = request("run", path="app.vive", files=files, source=body, entry="probe", inputs=[11])
                self.assertEqual(got["observation"]["result"], expected)

    def test_escaped_static_names_leave_built_in_operations_intact(self):
        source = """pub fn run() -> dst:word
  static `add` := 2
  static `max` := 5
  add dst 1 `add`
  return dst +% max(dst, `max`)
"""
        run = request("run", path="probe.vive", source=source, entry="run")
        self.assertEqual(run["observation"]["result"], 8)

    def test_escaped_statement_names_leave_commands_and_caller_locals_intact(self):
        lib = """pub fragment Set(place dst,static `guard`)
  static `amount` := `guard`
  `val` := amount
  if true then guard `val` == 3
  dst = `val`
"""
        for arg, expected in ((3, 12), (4, None)):
            app = f"""import lib (Set)
pub fn run() -> dst:word
  static `static` := 2
  static amount := `static`
  val := 7
  expand Set(dst,{arg})
  return dst +% `amount` +% val
"""
            result = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="run")
            self.assertEqual(result["observation"]["result"], expected)

    def test_named_byte_fields_bind_the_default_and_each_checked_use(self):
        wire = "pub bytefields A 4 tag:u16le@0\npub bytefields B 4 tag:u16be@2\n"
        writer = """pub import wire (A as Packet)
pub fragment Stamp(place dst, syntax first, syntax slot=first)
  bytes.write(dst,slot,513)?
"""
        buyer = """pub import wire (B as Packet)
import writer as W (Stamp)
pub fn put(edit dst:mutbytes):word
  expand Stamp(dst,W.Packet.tag)
  expand Stamp(dst,W.Packet.tag,Packet.tag)
  expand Stamp(dst,W.Packet.tag)
  return 1
"""
        def review(layouts):
            return request("api", path="writer.vive", source=writer, files={"wire.vive": layouts})

        definition = review(wire)
        slot = definition["templates"]["Stamp"]["parameters"][2]
        self.assertEqual(slot["mode"], "syntax")
        self.assertNotEqual(definition["fingerprint"], review(wire.replace("u16le", "u16be"))["fingerprint"])
        self.assertEqual(definition["fingerprint"], review(wire.replace("u16be", "u16le"))["fingerprint"])

        case = dict(path="app.vive", source=buyer, files={"wire.vive": wire, "writer.vive": writer})
        packet, = request("api", **case)["byteLayouts"]
        tag, = packet["fields"]
        self.assertEqual((packet["name"], tag["offsetBytes"], tag["layout"]), ("Packet", 2, "u16be"))
        result = request("run", entry="put", inputs=["hex:ffffffff"], **case)
        self.assertEqual(result["observation"]["mutableBytes"], [[1, 2, 2, 1]])

    def test_a_caller_column_and_an_argument_select_an_imported_layout(self):
        lib = """pub type Extra_k = bytes<u16be>
type Late_k = bytes<u16be>
pub fragment Write(place dst, syntax key, static armed)
  static for slot in [0, 2]
    static if armed == 1
      dst.E{key}[@{slot}] = 513
"""
        relay = """pub import lib (Write,Extra_k)
pub fragment Edit(place data, syntax tail, syntax part, static armed=1)
  expand Write(data,{tail}_{part},armed)
"""
        client = """pub import limits (Edit,Extra_k)
pub fn probe(edit raw:mutbytes):word
  static for suffix in [xtra]
    expand Edit(raw,suffix,k)
  return 0
"""
        def read(source, app=client):
            call = dict(path="app.vive", source=app, files={"lib.vive": source, "limits.vive": relay})
            pin = request("api", **call)["aliases"]["Extra_k"]["resolved"]["kind"]
            return pin, request("run", entry="probe", inputs=["hex:22334455"], **call)["observation"]["mutableBytes"]

        changed = lib.replace("Extra_k = bytes<u16be>", "Extra_k = bytes<u16le>")
        old, original = read(lib)
        new, edited = read(changed)
        self.assertEqual((original, edited), ([[2, 1, 2, 1]], [[1, 2, 1, 2]]))
        self.assertEqual((old, new), ("bytes<u16be>", "bytes<u16le>"))
        self.assertEqual(read(lib.replace("Late_k = bytes<u16be>", "Late_k = bytes<u16le>")), (old, original))
        off = client.replace("suffix,k)", "suffix,k,0)")
        self.assertEqual(read(lib, off), (old, [[34, 51, 68, 85]]))
        self.assertEqual(read(changed, off), (new, [[34, 51, 68, 85]]))

    def test_name_parts_outside_interpolations_stay_literal(self):
        source = """record Row fieldA Afield AA:word
pub fn run():word
  row:Row := ..0
  static for field in [A]
    row.field{field} = 1
    row.{field}field = 2
    row.{field}{field} = 3
  return 100 * row.fieldA + 10 * row.Afield + row.AA
"""
        run = request("run", path="app.vive", source=source, entry="run")
        self.assertEqual(run["observation"]["result"], 123)

    def test_quoted_and_plain_operands_share_one_binding(self):
        provider = """pub family Seed(rows)
  static for n in `rows`
    codes Base = First=n
pub fragment Add(place dst, static `base`)
  static for cell in [1 2]
    static{cell}:word := base
    cell{cell}:word := static{cell} + `cell`
    dst +%= cell{cell}
"""
        source = """import lib (Add, Seed)
instantiate Seed([4])
pub fn run():word
  static cell := Base::First
  static `true` := 5
  acc := 0
  expand Add(acc, `cell`)
  return acc + word(true) + `true`
"""
        run = request("run", path="app.vive", source=source, files={"lib.vive": provider}, entry="run")
        self.assertEqual(run["observation"]["result"], 17)

    def test_generated_worker_keeps_the_callers_selected_roles(self):
        source = """import factory (Pick)
type T = u16
signature Read(data:T):word
instantiate Pick Read
pub fn test():word => pick<word>(65535)
"""
        factory = """type T = u32
pub family Pick Name
  pub fn pick<T:integer>:Name => word(data +% 1)
"""
        call = dict(path="app.vive", source=source, files={"factory.vive": factory})
        self.assertEqual(request("run", entry="test", **call)["observation"]["result"], 0)
        row, = request("signature", entry="pick", **call)["signatures"]
        self.assertEqual(row["parameters"][0]["type"], "app.T")

    def test_worker_label_keeps_the_public_input_that_supplied_it(self):
        provider = """fragment Bind(place dst, syntax a, syntax b)
  work := fn({a}:word):word => a *% 100 +% b
  dst = work(3)
pub fragment Pick(place dst, syntax left, syntax right)
  expand Bind(dst,left,right)
"""
        source = """import lib (Pick)
pub fn probe():word
  item := 11
  dst := 0
  expand Pick(dst,item,item)
  return dst
"""
        for key, result in (("a", 311), ("b", 1103)):
            files = {"lib.vive": provider.replace("{a}", "{" + key + "}")}
            call = dict(path="app.vive", source=source, files=files)
            self.assertEqual(request("run", entry="probe", **call)["observation"]["result"], result)
            before = request("api", **call)["fingerprint"]
            files["lib.vive"] = files["lib.vive"].replace("work", "helper")
            self.assertEqual(request("api", **call)["fingerprint"], before)

    def test_supplied_worker_and_signature_preserve_the_public_frame(self):
        provider = """pub fragment Make(syntax target, syntax contract)
  target := fn(..contract):word => word(n +% 1)
"""
        client = """import lib (Make)
pub signature Args(n:u8)
pub fn run():word
  expand Make(step,Args)
  return step(255)
"""
        call = dict(path="app.vive", source=client, files={"lib.vive": provider})

        def signature():
            return request("api", **call)["templates"]["..Args"]

        first = signature()
        call["source"] = client.replace("n:u8", "n:u16")
        self.assertNotEqual(signature(), first)
        self.assertEqual(request("run", entry="run", **call)["observation"]["result"], 256)
        call["source"] = client
        call["files"]["lib.vive"] = provider.replace("..contract", "..contract, spare:word=5")
        self.assertEqual(signature(), first)
        call["source"] = client.replace("step(255)", "step(255,7)")
        self.assertEqual(request("run", entry="run", **call)["observation"]["result"], 0)
        call["files"]["lib.vive"] = provider
        with self.assertRaises(Diagnostic):
            request("run", entry="run", **call)

    def test_a_generated_signature_keeps_its_literal_types(self):
        factory = """pub family Pick
  signature Read(data:T):word
  pub fn pick<T:integer>:Read => word(data +% 1)
"""
        source = """import factory (Pick)
type T = u16
instantiate Pick
pub fn test():word => pick<word>(65535)
"""
        call = dict(path="app.vive", source=source, files={"factory.vive": factory})
        for sig in (factory, factory.replace("signature Read", "pub signature Read")):
            call["files"]["factory.vive"] = sig
            with self.assertRaisesRegex(Diagnostic, "signature Args<T>"):
                request("run", entry="test", **call)
            call["files"]["factory.vive"] = "type T = u16\n" + sig
            self.assertEqual(request("run", entry="test", **call)["observation"]["result"], 0)
            typed = sig.replace("Read(data:T)", "Read<T:integer>(data:T)").replace("pick<T:integer>", "pick")
            for extra in ("", "type T = u16\n"):
                call["files"]["factory.vive"] = extra + typed
                self.assertEqual(request("run", entry="test", **call)["observation"]["result"], 65536)

    def test_explicit_shared_variables_ignore_new_type_declarations(self):
        provider = """signature<T> edit: dst:T
pub signature Pair<T>(x:T, dst)
pub fn update<T:integer>(..Pair):T
  dst = dst +% x
  return dst
"""
        source = """import firm (Pair, update)
pub fn run():word
  x:u16 := 255
  return word(update(1, edit x))
"""
        fields = dict(path="client.vive", source=source, files={"firm.vive": provider})
        for extra in ("", "type T = u8\n"):
            fields["files"]["firm.vive"] = provider + extra
            self.assertEqual(request("run", entry="run", **fields)["observation"]["result"], 256)
            pair, = request("signature", entry="Pair", **fields)["templates"]
            self.assertEqual(pair["type_params"], ["T"])
            self.assertIn({"form": "splice", "text": "..Pair"}, pair["calls"])

    def test_a_shared_array_cursor_keeps_the_prefix_role(self):
        src = """places<T> cur:array<array<T,2>,prefix>
fn last<T:integer>(x:T) -> n:T
  let cur
  xs:T[2] := [x,x]
  array.open cur xs
  using cur
  prefix.take cur n ?
pub fn run():word => word(last<u16>(256))
"""
        for extra in ("", "type prefix = u8\n"):
            result = request("run", path="cursor.vive", source=src + extra, entry="run")
            self.assertEqual(result["observation"]["result"], 256)

    def test_unannotated_fields_select_the_declared_type_or_parameter(self):
        code = """type T = u8
places<T>: T
record Pair<T> left right derive copy forget
pub fn run():word => sizeof<Pair<u16>>()
"""
        for src, size in ((code, 4), (code.replace("places<T>", "places"), 2)):
            result = request("run", path="pair.vive", source=src, entry="run")
            self.assertEqual(result["observation"]["result"], size)
        with self.assertRaisesRegex(Diagnostic, "q.Missing"):
            request("check", path="pair.vive", source=code + "places unused:q.Missing[]\n")

    def test_a_fragment_receives_the_callers_type_explicitly(self):
        provider = "pub fragment Width(place out)\n  out = sizeof<T>()\n"
        source = """import firm (Width)
pub fn width<T:integer>():word
  let n:word
  expand Width(n)
  return n
pub fn run():word => width<u16>()
"""
        fields = dict(path="app.vive", source=source, files={"firm.vive": provider})
        with self.assertRaisesRegex(Diagnostic, "defining scope"):
            request("run", entry="run", **fields)
        fields["files"]["firm.vive"] += "type T = u8\n"
        self.assertEqual(request("run", entry="run", **fields)["observation"]["result"], 1)
        fields["source"] = source.replace("Width(n)", "Width(n,T)")
        fields["files"]["firm.vive"] = fields["files"]["firm.vive"].replace("place out)", "place out, syntax T)")
        self.assertEqual(request("run", entry="run", **fields)["observation"]["result"], 2)

    def test_an_inherited_parameter_binds_an_exit_added_by_the_consumer(self):
        fields = dict(path="app.vive", files={"owner.vive": "pub family Build\n  signature Row<T>(x:T)\n"},
                      source="""import owner (Build)
instantiate Build
type T = u8
pub fn echo:Row:T => x
pub fn run():word => word(echo<u16>(256))
""")
        self.assertEqual(request("run", entry="run", **fields)["observation"]["result"], 256)

    def test_local_signature_preserves_the_enclosing_parameters_and_bounds(self):
        code = """type T = u8
signature Step<T:integer>(x:T):T
pub fn next<T:integer>():word
  f := fn:Step => x +% 1
  return word(f(255))
pub fn run():word => next<u16>()
"""
        fields = dict(path="app.vive", source=code, entry="run")
        self.assertEqual(request("run", **fields)["observation"]["result"], 256)
        fields["source"] = code.replace("Step<T:integer>", "Step<T:float>")
        with self.assertRaisesRegex(Diagnostic, "enclosing procedure"):
            request("run", **fields)

    def test_added_interface_inputs_and_refusals_keep_their_own_binder(self):
        source = """type T = u16
signature Read(x:T) -> n:word
record Cell value:word derive copy forget
interface Reader<T>(self:&Self, limit:T)
  fn read:Read ! cause:T
impl Reader<word> for Cell
  read = worker
fn worker(self:&Cell, limit:word, x:u16) -> n:word ! cause:word => limit +% word(x +% 1)
pub fn test():word
  c := Cell(0)
  return Reader.read(&c,65536,65535)
"""
        run = request("run", path="root.vive", source=source, entry="test")
        self.assertEqual(run["observation"]["result"], 65536)
        generic = "signature Receiver<Self>(self:&Self)\n" + source.replace(
            "Read(x:T)", "Read<T>(x:T)").replace("self:&Self, limit:T", "..Receiver, limit:T").replace(
            "x:u16", "x:word")
        run = request("run", path="root.vive", source=generic, entry="test")
        self.assertEqual(run["observation"]["result"], 131072)
        with self.assertRaisesRegex(Diagnostic, "interface method"):
            request("check", path="root.vive", source=generic.replace("Read<T>", "Read<T:integer>"))

    def test_adding_a_signature_cannot_reinterpret_an_open_record(self):
        types = """pub record Inner n:word derive copy forget
pub record Cell n:word inner:Inner derive copy forget
"""
        code = """import defs (Cell, Inner)
fn read(row(..):Cell):word => row.inner.n
pub fn main():word
  part := Inner(2)
  cell := Cell(7, part)
  return read(cell)
"""
        user = dict(path="entry.vive", files={"defs.vive": types})
        splice = code.replace("row(..):Cell", "..row:Cell")
        with self.assertRaisesRegex(Diagnostic, "unknown signature 'Cell'"):
            request("check", source=splice, **user)
        for declaration in ("", "pub signature Cell(inner:Cell)\n"):
            user["files"]["defs.vive"] = types + declaration
            result = request("run", source=code, entry="main", **user)
            self.assertEqual(result["observation"]["result"], 2)
        self.assertEqual(request("run", source=splice, entry="main", **user)["observation"]["result"], 7)

    def test_imported_header_keeps_its_grouped_loan(self):
        source = "signature Pair(left right:bytes)\npub signature Tail(..row:Pair):bytes@row.right\n"
        user = dict(path="entry.vive", source="import provider as p\n", files={"provider.vive": source})
        tail, = request("signature", **user, entry="p.Tail")["templates"]
        self.assertEqual(tail["success"][0]["type"], "bytes@row.right")
        user["source"] += tail["calls"][0]["text"] + " => row.right[1..]\n"
        worker, = request("signature", **user, entry="worker")["signatures"]
        self.assertEqual(worker["frame"], tail["frame"])
        user["source"] = user["source"].replace("row.right", "row.left")
        with self.assertRaisesRegex(Diagnostic, "must derive from"):
            request("check", **user)

    def test_check_and_signature_share_logical_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root/'types.vive').write_text('pub host Sample value:word\n')
            path = root/'read.vive'
            path.write_text('import types (Sample)\n# A borrowed application record\n'
                            'fn read_sample(view s:Sample) -> y:word => s.value\n')
            sig = request('signature', path=str(path))
            self.assertIn('read_sample', [s['name'] for s in sig['signatures']])
            self.assertEqual(request('check', path=str(path))['core_admission'], 'checked')

    def test_signature_call_forms_resolve_in_the_callers_scope(self):
        entry = HERE / 'fixtures/entry.vive'
        report = request('signature', path=str(entry))
        names = {s['name']: s for s in report['signatures']}
        self.assertNotIn('u.step', names)
        self.assertNotIn('units.bump', names)
        self.assertEqual(names['u.bump']['declaration'], names['again.bump']['declaration'])
        row = names['again.bump']
        result = row['success'][0]['type']
        self.assertEqual(result, 'Result<u.N,u.E>')
        self.assertEqual(names['converted']['parameters'][0]['type'], 'Wide')
        arg = row['parameters'][0]['type']
        call = row['calls'][0]['text']
        self.assertIn('again.bump(n)', call)
        source = entry.read_text() + f'\npub fn generated(n:{arg}):{result}\n  {call}\n  return result\n'
        got = request('run', path=entry, source=source, entry='generated', inputs=[7])
        self.assertEqual(got['observation']['result'], {'tag': 'Err', 'payload': [0]})

    def test_signature_templates_publish_imported_results_on_both_edges(self):
        files = {
            'provider.vive': """places: word
pub proc update(second?, edit counter, first?) -> first second ! first
  if counter == 0
    fail 99
  counter = counter +% 1
  return counter, 3
""",
            'bridge.vive': """import provider
places: word
pub proc forward(second?, edit counter, first?) -> first second ! first
  TODO
""",
            'entry.vive': """import bridge
pub fn run(x:word):word
  counter := x
  TODO
  return first *% 10 +% second +% counter
  refused:
  return first
""",
        }
        with tempfile.TemporaryDirectory() as directory:
            for caller, target, form in [('bridge.vive', 'provider.update', 'assignment'),
                                         ('entry.vive', 'bridge.forward', 'explicit')]:
                report = request('signature', path=str(Path(directory) / caller), files=files, entry=target)
                sig, = report['signatures']
                self.assertEqual(sig['parameters'][0]['mode'], 'edit')
                template = next(c['text'] for c in sig['calls'] if c['form'] == form)
                files[caller] = files[caller].replace('TODO', template)
            for x, value in [(4, 58), (0, 99)]:
                result = request('run', path=str(Path(directory) / 'entry.vive'),
                                 files=files, entry='run', inputs=[x])
                self.assertEqual(result['observation']['result'], value)

    def test_private_dependency_edit_changes_execution_and_snapshot(self):
        with tempfile.TemporaryDirectory() as directory:
            entry = self.fixture(Path(directory))
            old = request('api', path=entry)
            graph = Graph(entry, entry.read_bytes())
            self.assertTrue(graph.unchanged())
            dependency = entry.with_name('units.vive')
            dependency.write_text(dependency.read_text().replace('n + 1', 'n + 2'))
            self.assertFalse(graph.unchanged())
            self.assertEqual(request('api', path=entry), old)
            self.assertIn('n + 1', graph.source_files()['units.vive'])
            self.assertIn('n + 2', Graph(entry, entry.read_bytes()).source_files()['units.vive'])
            got = request('run', path=entry, entry='diamond', inputs=[0])
            self.assertEqual(got['observation']['result'], {'tag': 'Ok', 'payload': [2]})

    def test_emitted_columns_keep_both_declarations_with_a_shared_name(self):
        source = """codes Rate columns fee:u8
  First 3
table Rate
  columns base:u16
  7
pub fn total(i:word):word => Rate::base[i] +% Rate::fee[i]
"""
        core = request("emit-core-export", path="rates.vive", source=source, entry="total")
        got = request("run", path="out.vive", source=core["core"], entry=core["core_entry"], inputs=[0])
        self.assertEqual(got["observation"]["result"], 10)
        caller = 'import "out.vive" (total)\npub fn main():word => total(0)\n'
        got = request("run", path="caller.vive", source=caller, files={"out.vive": core["core"]})
        self.assertEqual(got["observation"]["result"], 10)

    def test_unused_imported_alias_cannot_count_a_byte_format_as_its_parameter(self):
        files = {"codec.vive": "type Hidden<u16le> = bytes<u16le>\npub fn answer():word => 7"}
        source = """pub import codec (answer)
type Cell = bytes<u16le>
pub fn read(p:bytes):word => p.Cell[0]
"""
        with self.assertRaisesRegex(Diagnostic, "erases parameter 'u16le'") as caught:
            request("api", path="app.vive", source=source, files=files)
        self.assertEqual(Path(caught.exception.record()["source"]).name, "codec.vive")

    def test_emitted_generics_keep_shadowed_imports(self):
        files = {"hue.vive": "pub type Item = u8"}
        source = """pub import hue (Item as T)
record Box<A,B> tag:A amount:B derive copy forget
type Small<T> = Box<T,hue.Item>
pub fn add<T>(x:Small<T>, y:hue.Item):word => word(x.amount +% 1) +% word(y +% 1)
pub fn run():word => add<u16>(.(256,255),255)
"""
        view = dict(path="app.vive", source=source, files=files, entry="run")
        core = request("emit-core-export", **view)
        got = request("run", path="printed.vive", files=files, source=core["core"], entry=core["core_entry"])
        self.assertEqual(got["observation"]["result"], 0)

    def test_emitted_import_keeps_the_dependency_location(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry = self.fixture(root / 'input')
            report = request('emit-core-export', path=entry, entry='narrowed', outputDir=str(root))
            self.assertTrue(any(Path(row['source']) == entry for row in report['mappings']))
            client = root / 'emitted.vive'
            client.write_text(report['core'])
            request('check', path=client)
            units = entry.with_name('units.vive')
            units.write_text(units.read_text().replace('N(Small(n))', 'N(Small(n)) typo()'))
            with self.assertRaises(Diagnostic) as caught:
                request('check', path=client)
            token = caught.exception.token
            self.assertEqual((Path(token.source), token.text), (units, 'typo'))
            self.assertIn('narrow(', units.read_text().splitlines()[token.line - 1])

    def test_failed_receiver_lookup_uses_names_from_the_call_site(self):
        files = {
            'model.vive': 'pub record Item n:word derive copy forget',
            'broken.vive': """import model (Item as Crate)
pub fn use():word
  x := Crate(12)
  return x.size()
""",
            'root.vive': 'pub import broken (use)\nimport model (Item as Shelf)',
        }
        for op, path in [('parse', 'broken.vive'), ('check', 'root.vive')]:
            with self.subTest(op=op), self.assertRaises(Diagnostic) as caught:
                request(op, path=path, files=files)
            error = caught.exception
            self.assertEqual((error.code, Path(error.token.source).name, error.token.line, error.token.column),
                             ('S_CALL', 'broken.vive', 4, 12))
            self.assertIn("selected for Crate", error.message)

    def test_diagnostic_like_filename_preserves_the_authored_token(self):
        for path in ('S_NAME.vive', 'demo:3:4: S_bad.vive'):
            with self.subTest(path=path):
                with self.assertRaises(Diagnostic) as caught:
                    request('check', path=path, source='module demo\npub fn f():word => 1 typo()')
                problem = caught.exception
                self.assertEqual((problem.code, Path(problem.token.source).name, problem.token.line, problem.token.text),
                                 ('S_SYNTAX', path, 2, 'typo'))

    def test_nested_import_checks_the_module_behind_a_symlink(self):
        with tempfile.TemporaryDirectory() as directory:
            parent = Path(directory)
            root = parent/'project'
            (root/'pkg').mkdir(parents=True)
            selected = root/'pkg/types.vive'
            provider = parent/'shared.vive'
            provider.write_text('module pkg.types\npub domain N = 0..=7\n')
            selected.symlink_to(provider)
            entry = root/'entry.vive'
            entry.write_text('import pkg.types as t\npub fn run(n:t.N):t.N => n\n')
            self.assertEqual(request('run', path=entry, entry='run', inputs=[7])['observation']['result'], 7)
            graph = Graph(entry, entry.read_bytes())
            selected.unlink()
            selected.write_text('module wrong\npub domain N = 0..=7\n')
            self.assertFalse(graph.unchanged())
            with self.assertRaises(Diagnostic) as caught:
                request('check', path=entry)
            self.assertEqual(caught.exception.code, 'S_IMPORT')
            self.assertIn('pkg.types', caught.exception.message)

    def test_import_chain_and_direct_import_agree_on_shared_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry = root / 'entry.vive'
            for count in (31, 32):
                leaf = f'm{count-1}'
                for i in range(count-1):
                    (root/f'm{i}.vive').write_text(
                        f'pub import m{i+1} (Digit)\npub fn read():Digit => m{i+1}.read()\n' + ' ' * 10000)
                (root/f'{leaf}.vive').write_text('pub domain Digit = 0..=9\npub fn read():Digit => 7\n' + ' ' * 70000)
                for imports in (f'import {leaf}\nimport m0', f'import m0\nimport {leaf}'):
                    entry.write_text(f'{imports}\npub fn run():{leaf}.Digit => m0.read()\n')
                    self.assertEqual(len(Graph(entry, entry.read_bytes()).source_files()), count+1)
                    result = request('run', path=entry, entry='run', inputs=[])
                    self.assertEqual(result['observation']['result'], 7)


if __name__=='__main__':unittest.main()
