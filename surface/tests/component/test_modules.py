"""Independent visibility corpus and filesystem/dependency holdouts."""
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, request
from surface.tools import context
from surface.tools.authored_source import Graph
from surface.tools.native_frontend import entry_path


HERE = Path(__file__).resolve().parents[1] / 'modules'


class Modules(unittest.TestCase):
    def test_worker_defaults_follow_a_forwarded_name_and_a_complete_heading(self):
        provider = """signature: lane:u8 spare:u8
pub fragment Use(place dst, syntax next, syntax item=lane)
  expand next(dst,item)
pub fragment SendHead(place dst, syntax next, syntax intro=fn(lane):word)
  static for lane in [spare]
    expand next(dst,intro)
pub fragment Head(place dst, syntax intro=fn(lane):word)
  step := intro => word(lane +% 1)
  dst = step(255)?
"""
        caller = """import widths (Use, Head, SendHead)
signature: lane:u16
fragment Next(place dst, syntax name)
  step := fn({name}):word => word({name} +% 1)
  dst = step(255)?
fragment Receive(place dst, syntax header)
  step := {header} => word(lane +% 1)
  dst = step(255)?
pub fn probe(lane:word):word
  x := 0
  y := 0
  z := 0
  w := 0
  expand Use(x,Next)
  expand Use(y,Next,lane)
  expand Head(z)
  expand SendHead(w,Receive)
  return x * 4 + y + z * 2 + lane + w
"""
        reports = []
        for source, expected in [(provider, 261), (provider.replace('spare:u8', 'spare:u16'), 261),
                                 (provider.replace('lane:u8', 'lane:u16'), 2053)]:
            result = request('run', path='main.vive', files={'widths.vive': source}, source=caller,
                             entry='probe', inputs=[5])
            self.assertEqual(result['observation']['result'], expected)
            reports.append(request('api', path='widths.vive', source=source)['templates'])
        self.assertEqual(reports[0], reports[1])
        for name in ('Use', 'Head', 'SendHead'):
            self.assertNotEqual(reports[0][name], reports[2][name])

    def test_worker_role_selected_from_a_collection_keeps_its_origin(self):
        reader = """signature: lane_b:u32
pub fragment Read(place dst, syntax keys)
  static for key in keys
    step := fn({key}):word => word({key} -% 1)
    dst = step(0)?
"""
        provider = """import reader (Read)
signature: lane_a:u8 lane_b:u8
static table Keys
  lane_b
pub fragment Fixed(place dst)
  expand Read(dst,Keys)
pub fragment Choose(place dst, syntax job, syntax tag=a, syntax roles=[lane_{tag}])
  expand job(dst,roles)
"""
        caller = """import lib (Fixed,Choose)
import reader (Read)
pub fn probe():word
  x := 0
  y := 0
  expand Fixed(x)
  expand Choose(y,Read,b)
  return x + y
"""
        reports = []
        for lib, helper, expected in [(provider, reader, 510), (provider, reader.replace('u32', 'u64'), 510),
                                      (provider.replace('lane_b:u8', 'lane_b:u16'), reader, 131070)]:
            files = {'reader.vive': helper}
            reports.append(request('api', path='lib.vive', files=files, source=lib)['templates'])
            files['lib.vive'] = lib
            run = request('run', path='main.vive', files=files, source=caller, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
        self.assertEqual(reports[0], reports[1])
        for name in ('Fixed', 'Choose'):
            self.assertNotEqual(reports[0][name], reports[2][name])

    def test_worker_roles_follow_the_same_binding_through_a_list(self):
        helper = """signature: part:u16 lane:u64
fragment Read(place dst,syntax key)
  value := fn({key}):word => word({key} -% 1)
  dst = value(0)?
  static for item in [key]
    next := fn({item}):word => word({item} -% 1)
    dst +%= next(0)?
pub fragment Pick(place dst,syntax rows)
  static for {part} in rows
    expand Read(dst,part)
"""
        provider = """import pick (Pick)
signature: lane:u8
pub fragment Send(place dst)
  expand Pick(dst,[lane])
"""
        client = """import lib (Send)
pub fn probe() -> dst:word
  expand Send(dst)
"""
        def observe(lib, pick, value):
            files = {'pick.vive': pick, 'lib.vive': lib}
            run = request('run', path='main.vive', files=files, source=client, entry='probe')
            self.assertEqual(run['observation']['result'], 2 * value)
            return request('api', path='lib.vive', source=lib, files={'pick.vive': pick})['templates']['Send']

        for part, role, private, value in [('part', 'u16', 'u8', 65535), ('{part}', 'u8', 'u16', 255)]:
            pick = helper.replace('expand Read(dst,part)', f'expand Read(dst,{part})')
            old = observe(provider, pick, value)
            self.assertNotEqual(observe(provider.replace(role, 'u32'), pick.replace(role, 'u32'), 4294967295), old)
            self.assertEqual(observe(provider.replace(private, 'u32'), pick.replace(private, 'u32'), value), old)
            self.assertEqual(observe(provider, pick.replace('u64', 'u32'), value), old)

    def test_vector_registers_leave_private_byte_layouts_out_of_the_offer(self):
        source = """type Other = bytes<u16le>
asm fragment Advance(stride=32)
  add x13, x13, #{stride}
pub asm fragment Load width cell
  static lanes := 16 / width
  ld2 {v18.{lanes}{cell}, v19.{lanes}{cell}}, [x13]
  expand Advance
"""
        def promise(text):
            return request('api', path='lib.vive', source=text)['fingerprint']

        base = promise(source)
        self.assertEqual(base, promise(source.replace('u16le', 'u64be')))
        self.assertNotEqual(base, promise(source.replace('stride=32', 'stride=64')))

    def test_inline_rows_keep_the_dispatcher_and_operand_together(self):
        issuer = """import shop (Relay)
asm fragment Fee(price=7)
  movq ${price}, %[width]
asm fragment Bill(item)
  expand item
pub asm fragment Send
  expand Relay(Bill,Fee)
"""
        shop = """asm fragment Fee(price=9)
  movq ${price}, %[width]
asm fragment Bill(item)
  nop
pub asm fragment Relay(job,entry,rows=[(job,entry),(Bill,Fee)])
  static for (left,right) in rows
    static for (action,price) in [(left,right),(Bill,right)]
      expand action(price)
"""
        def promise(a, b):
            return request('api', path='lib.vive', source=a, files={'shop.vive': b})['fingerprint']

        base = promise(issuer, shop)
        self.assertNotEqual(base, promise(issuer.replace('price=7', 'price=8'), shop))
        self.assertEqual(base, promise(issuer, shop.replace('price=9', 'price=10')))

    def test_helper_prices_follow_a_continued_statement_selector(self):
        issuer = """codes Fee = a=1 b=2 spare=3
fragment Add(place dst, syntax key)
  dst +%= word(Fee::{key})
pub fragment Total(place dst)
  dst = 0
  static for k
      in
      [a,b]
    expand Add(dst,k)
"""
        app = "import lib (Total)\npub fn run() -> dst:word\n  expand Total(dst)"
        def observe(lib, total, caller=app):
            run = request("run", path="app.vive", source=caller, files={"lib.vive": lib}, entry="run")
            self.assertEqual(run["observation"]["result"], total)
            return request("api", path="lib.vive", source=lib)["templates"]["Total"]

        pin = observe(issuer, 3)
        self.assertNotEqual(pin, observe(issuer.replace("b=2", "b=7"), 8))
        self.assertEqual(pin, observe(issuer.replace("spare=3", "spare=7"), 3))

        supplied = issuer.replace("[a,b]", "{xs}").replace("Total(place dst)", "Total(place dst,syntax xs=[a,b])")
        self.assertEqual(observe(supplied, 3), observe(supplied.replace("\n      in\n      ", " in "), 3))
        block = "pub fragment Total(syntax xs)\n  static for k in {xs}\n    ..body\n"
        caller = app.replace("expand Total(dst)", "dst = 0\n  expand Total([a,b])\n    dst +%= 1")
        wrapped = block.replace("in {xs}", "in\n    {xs}")
        self.assertEqual(observe(block, 2, caller), observe(wrapped, 2, caller))
        paired = block.replace("for k", "for (k, n)")
        caller = caller.replace("[a,b]", "[(a,1),(b,2)]")
        wrapped = paired.replace(" in {xs}", "\n    in\n    {xs}")
        self.assertEqual(observe(paired, 2, caller), observe(wrapped, 2, caller))

        alternatives = ("pub fragment Total(place dst,syntax name=k,syntax sep=in,syntax xs=[a b])\n"
                        "  static for left {name} {sep}\n    {xs}\n    dst +%= 3\n")
        caller = app.replace("expand Total(dst)", "dst = 1\n  expand Total(dst)\n  dst +%= 2")
        pin = observe(alternatives, 6, caller)
        joined = alternatives.replace("{sep}\n    {xs}", "{sep} {xs}")
        self.assertNotEqual(pin, observe(joined, 6, caller))
        observe(alternatives, 1, caller.replace("Total(dst)", "Total(dst,in,[a],return)"))

    def test_fixed_helper_argument_keeps_selected_catalog_and_member(self):
        issuer = """codes East = At=1 Spare=4
codes Fee = East_Lane=7 Other=8
fragment Pay(place dst,syntax area)
  dst.u8[word(area::At)] = word(Fee::{area}_Lane)
pub fragment Use(place dst)
  expand Pay(dst,`East`)
"""
        client = """import "issuer.vive" (Use)
codes East = At=0
codes Fee = East_Lane=3
pub fn run(edit dst:mutbytes)
  expand Use(dst)
"""
        def observe(src, expected):
            result = request("run", source=client, path="main.vive", files={"issuer.vive": src},
                             entry="run", inputs=["hex:0000"])
            self.assertEqual(result["observation"]["mutableBytes"], [expected])
            return request("api", source=src, path="issuer.vive")["templates"]["Use"]

        pin = observe(issuer, [0, 7])
        self.assertNotEqual(pin, observe(issuer.replace("At=1", "At=0"), [7, 0]))
        self.assertNotEqual(pin, observe(issuer.replace("Lane=7", "Lane=2"), [0, 2]))
        self.assertEqual(pin, observe(issuer.replace("Spare=4", "Spare=5"), [0, 7]))

    def test_literal_and_selected_catalogs_survive_a_list_relay(self):
        provider = """codes Sale = Fee=7
codes bill = Fee=11
codes Future = Fee=61
fragment Relay(place dst, syntax render, syntax price, syntax pick, syntax pair=(dst,price,pick))
  expand render pair
pub fragment Send(place out, syntax render)
  static for bill in [Sale]
    expand Relay(out,render,`bill`,{bill})
"""
        caller = """import lib (Send)
fragment Total(place dst, syntax rate, syntax pick)
  dst = word(rate::Fee) +% word(pick::Fee)
pub fn test() -> dst:word
  expand Send(dst,Total)
"""
        def observe(lib, total):
            run = request('run', path='main.vive', files={'lib.vive': lib}, source=caller, entry='test')
            self.assertEqual(run['observation']['result'], total)
            return request('api', path='lib.vive', source=lib)['templates']['Send']

        report = observe(provider, 18)
        for price in (7, 11):
            self.assertNotEqual(report, observe(provider.replace(f'Fee={price}', f'Fee={price + 1}'), 19))
        self.assertEqual(report, observe(provider.replace('Fee=61', 'Fee=62'), 18))

    def test_worker_role_follows_an_exact_column_before_a_marked_input(self):
        code = """signature: sale:u8 price:u16 spare:u64
fragment Relay(place dst, syntax INPUT)
  static for role in [INPUT]
    step := fn({role}):word => word({role} -% 1)
    dst = step(0)?
pub fragment Use(place dst, syntax DEFAULT=spare)
  static for FIELD in [price]
    expand Relay(dst,OPERAND)
"""
        buyer = "import lib (Use)\npub fn probe() -> dst:word\n  expand Use(dst)\n"
        def observe(lib, value):
            run = request('run', path='main.vive', source=buyer, files={'lib.vive': lib}, entry='probe')
            self.assertEqual(run['observation']['result'], value)
            return request('api', path='lib.vive', source=lib)['templates']['Use']

        for default, field, operand, parameter, width, total in [
            ('{sale}', 'sale', 'sale', '{key}', 'u16', 65535),
            ('{sale}', '{sale}', 'sale', 'key', 'u8', 255),
            ('`sale`', '{sale}', '`sale`', 'key', 'u64', str(2**64 - 1)),
        ]:
            src = code.replace('DEFAULT', default).replace('FIELD', field)
            src = src.replace('OPERAND', operand).replace('INPUT', parameter)
            self.assertNotEqual(observe(src, total), observe(src.replace(width, 'u32'), 4294967295))

    def test_selected_operand_keeps_its_worker_settings(self):
        selector = """signature: lane:u16
pub fragment Pick(place dst, syntax job, syntax first, syntax rows=[(first,lane)])
  static for (COLUMN,other) in rows
    expand job(dst,OPERAND)
"""
        provider = """import select (Pick)
signature: lane:u8
pub fragment Send(place dst, syntax job)
  expand Pick(dst,job,lane)
"""
        caller = """import lib (Send)
fragment Take(place dst, syntax term)
  BODY
pub fn probe() -> dst:word
  expand Send(dst,Take)
"""
        def observe(lib, pick, source, expected):
            files = {'select.vive': pick}
            report = request('api', path='lib.vive', files=files, source=lib)['templates']['Send']
            files['lib.vive'] = lib
            run = request('run', path='main.vive', files=files, source=source, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            return report

        renamed = """signature: lane:u16
fragment Relay(place dst,syntax job,syntax key)
  expand job(dst,fn({key}):word)
pub fragment Pick(place dst,syntax job,syntax name,syntax first,syntax rows=[first])
  static for {name} in rows
    expand Relay(dst,job,`role`)
"""
        sender = provider.replace("syntax job)", "syntax job,syntax name)").replace(
            "Pick(dst,job,lane)", "Pick(dst,job,{name},lane)")
        consumer = caller.replace("Send(dst,Take)", "Send(dst,Take,`role`)").replace(
            "BODY", "step := {term} => word(lane -% 1)\n  dst = step(0)?")
        pin = observe(sender, renamed, consumer, 255)
        self.assertEqual(pin, observe(sender, renamed.replace("u16", "u32"), consumer, 255))
        self.assertNotEqual(pin, observe(sender.replace("u8", "u32"), renamed, consumer, 4294967295))

        split = """import select (Pick)
signature: lane:u8
pub fragment Send(place dst, syntax job, syntax bonus=1)
  dst = 0
  expand Pick(dst,job,`role`,lane)
  dst = dst +% bonus
"""
        pick = renamed.replace("for {name} in rows\n    expand Relay(dst,job,`role`)",
                               "for name in [{first},lane]\n    static for {name} in [other]\n      expand Relay(dst,job,{role})")
        app = caller.replace("BODY", "step := {term} => word(lane -% 1)\n  delta := step(0)?\n  dst = dst +% delta")
        pin = observe(split, pick, app, 255 + 65535 + 1)
        self.assertNotEqual(pin, observe(split.replace("u8", "u32"), pick, app, 2**32 + 65535))
        self.assertNotEqual(pin, observe(split, pick.replace("u16", "u32"), app, 255 + 2**32))

        # The caller can enable Pick. Only Pick's second row uses a lane.
        gated = split.replace("syntax bonus", "syntax flag=0, syntax bonus").replace(
            "  expand Pick", "  static for {value} in [{flag}]\n    static if {value} == 1\n      expand Pick")
        fixed = pick.replace("syntax rows", "static index=1,syntax rows")
        fixed = fixed.replace("for name in", "for i,name in").replace(
            "      expand Relay", "      static if i == index\n        expand Relay")
        enabled = app.replace("Send(dst,Take)", "Send(dst,Take,1)")
        pin = observe(gated, fixed, enabled, 65536)
        self.assertEqual(pin, observe(gated.replace("u8", "u32"), fixed, enabled, 65536))
        self.assertNotEqual(pin, observe(gated, fixed.replace("u16", "u32"), enabled, 2**32))

        read = 'step := fn({term}):word => word({term} -% 1)\n  dst = step(0)?'
        for column, operand, body in [
            ('part', '`part`', read),
            ('{part}', '{part}', read),
            ('part', '[part]', 'static for name in term\n    step := fn({name}):word => word({name} -% 1)\n    dst = step(0)?'),
            ('part', 'fn({part}):word', 'step := {term} => word(lane -% 1)\n  dst = step(0)?'),
        ]:
            source = caller.replace('BODY', body)
            choose = selector.replace('COLUMN', column).replace('OPERAND', operand)
            base = observe(provider, choose, source, 255)
            self.assertEqual(base, observe(provider, choose.replace('u16', 'u64'), source, 255))
            self.assertNotEqual(base, observe(provider.replace('u8', 'u32'), choose, source, 4294967295))

        for column, operand, body in [
            ('{part}', 'part', read),
            ('part', 'fn(part):word', 'step := {term} => word(part -% 1)\n  dst = step(0)?'),
        ]:
            pick = selector.replace('COLUMN', column).replace('OPERAND', operand)
            source = caller.replace('syntax term', 'syntax {term}').replace('BODY', body)
            self.assertNotEqual(observe(provider, pick.replace('lane:u16', 'lane:u16 part:u8'), source, 255),
                                observe(provider, pick.replace('lane:u16', 'lane:u16 part:u16'), source, 65535))

    def test_supplied_layout_defaults_keep_the_order_of_identical_names(self):
        lib = """import wire (Relay)
type Cell = u16
pub fragment Entry(place out)
  expand Relay(Cell,out)
"""
        wire = """type Cell = u32
fragment Take(place dst, syntax head)
  f := {head} => 2 *% word(x -% 1) +% word(y -% 1)
  dst = f(0,0)?
fragment Read(syntax first, syntax second, place dst, syntax a={first}, syntax b={second})
  ACTION
pub fragment Relay(syntax mid, place dst)
  expand Read(ARGS,dst)
"""
        app = "import lib (Entry)\npub fn probe() -> out:word\n  expand Entry(out)\n"

        def observe(action, args, value):
            files = {"wire.vive": wire.replace("ACTION", action).replace("ARGS", args)}
            api = request("api", path="lib.vive", source=lib, files=files)
            run = request("run", path="main.vive", source=app, files={**files, "lib.vive": lib},
                          entry="probe")
            self.assertEqual(run["observation"]["result"], value)
            return api["templates"]["Entry"]

        short, long = 2**16 - 1, 2**32 - 1
        for action, left, right in [
            ("dst = 10 *% {a}.bit_width +% {b}.bit_width", 192, 336),
            ("expand Take(dst,fn(x:{a},y:{b}):word)", 2 * short + long, 2 * long + short),
        ]:
            self.assertNotEqual(observe(action, "mid,Cell", left), observe(action, "Cell,mid", right))

    def test_a_private_bare_column_does_not_supply_a_quoted_literal(self):
        issuer = """codes Index = Row=2 K=3
bytefields Book2 5 tag:u8@0
bytefields Book3 7 tag:u8@0
fragment Choose(place dst,syntax F,syntax K)
  static for K in [Row]
    expand Next(dst,F,`K`)
fragment Next(place dst,syntax F,syntax member)
  expand F(dst,Book{(Index::{member})})
pub fragment Offer(place dst,syntax F)
  expand Choose(dst,F,`First`)
"""
        caller = "import owner (Offer)\nfragment Read(place dst,syntax B)\n  dst = {B}.extent\npub fn run() -> dst:word\n  expand Offer(dst,Read)"
        for name, result in [("`K`", 7), ("K", 5)]:
            source = issuer.replace("`K`", name)
            run = request("run", path="app.vive", source=caller, entry="run", files={"owner.vive": source})
            self.assertEqual(run["observation"]["result"], result)
            before = request("api", path="owner.vive", source=source)["fingerprint"]
            after = request("api", path="owner.vive", source=source.replace("Book2 5", "Book2 6"))["fingerprint"]
            self.assertEqual(before == after, result == 7)

    def test_an_open_inner_row_selects_the_computed_worker(self):
        issuer = """fn Rate3(fee:word=7):word => fee
pub fragment Give(place dst,syntax F,syntax rows)
  static for n in [0]
    static for n in rows
      expand F(dst,Rate{(n+2)})
"""
        caller = """import owner (Give)
fragment Read(place dst,syntax worker)
  dst = {worker}()
pub fn run() -> dst:word
  expand Give(dst,Read,[1])
"""
        approvals = []
        for fee in (7, 4):
            source = issuer.replace("fee:word=7", f"fee:word={fee}")
            run = request("run", path="client.vive", source=caller, files={"owner.vive": source}, entry="run")
            self.assertEqual(run["observation"]["result"], fee)
            approvals.append(request("api", path="owner.vive", source=source)["fingerprint"])
        self.assertNotEqual(*approvals)

    def test_a_nested_formula_keeps_its_issued_column(self):
        provider = """codes Fee = Left=1 Other=2
codes Book_1 = X=4
codes Book_2 = X=7
fragment Select(place dst,syntax book)
  dst = word({book}::X)
fragment Price(place dst,syntax part)
  expand Select(dst,Book_{(Fee::{part})})
fragment Choose(place dst,syntax T)
  static for T in [Left]
    expand Price(dst,T)
pub fragment Give(place dst,syntax opt)
  static for {`T`} in [Other]
    expand Choose(dst,opt)
"""
        buyer = """import lib (Give)
pub fn main() -> dst:word
  expand Give(dst,`T`)
"""
        prices = []
        for value in (7, 6):
            source = provider.replace("X=7", f"X={value}")
            result = request("run", path="app.vive", source=buyer, files={"lib.vive": source}, entry="main")
            self.assertEqual(result["observation"]["result"], value)
            prices.append(request("api", path="lib.vive", source=source)["templates"]["Give"])
        self.assertNotEqual(*prices)

    def test_a_marked_component_reaches_a_computed_name_beside_a_fixed_peer(self):
        provider = """codes Fee = First=1 Left=2
bytefields Book_12 4 tag:u8@0
bytefields Book_22 6 tag:u8@0
fragment Via(place dst,syntax {tag},syntax peer)
  static for (tag,peer) in [(Left,Left)]
    expand Next(dst,{tag},peer)
pub fragment Give(place dst,syntax T,syntax U)
  static for (T,U) in [(Left,Left)]
    expand Via(dst,T,U)
"""
        client = """import lib (Give)
fragment Echo(place dst,syntax T,syntax U)
  expand Give(dst,{T},{U})
pub fn run() -> dst:word
  static for {`tag`} in [First]
    expand Echo(dst,`tag`,Left)
"""
        name = "Book_{(Fee::{part}*10+Fee::{peer})}.extent"
        for inputs, body in (("", name), (",n:word=" + name, "n")):
            source = provider + f"fragment Next(place dst,syntax part,syntax peer{inputs})\n  dst = {body}\n"
            grants = []
            for size in (4, 9):
                lib = source.replace("Book_12 4", f"Book_12 {size}")
                run = request("run", path="app.vive", source=client, files={"lib.vive": lib}, entry="run")
                self.assertEqual(run["observation"]["result"], size)
                grants.append(request("api", path="lib.vive", source=lib)["fingerprint"])
            self.assertNotEqual(*grants)

    def test_a_formula_reads_the_selected_hole_beside_a_whole_name(self):
        provider = """codes Fee = First=1 Left=2
codes Cost_1 = N=21
codes Cost_2 = N=22
bytefields Book_1 7 tag:u8@0
bytefields Book_2 4 tag:u8@0
fragment Next(place dst,syntax F,syntax part)
  expand F(dst,Book_{(Fee::{part})})
  dst = dst +% word(Cost_{(Fee::{part})}::N)
pub fragment Give(place dst,syntax F,syntax T)
  static for T in [Left]
    expand Next(dst,F,T)
"""
        client = """import lib (Give)
fragment Read(place dst,syntax book)
  dst = {book}.extent
pub fn run() -> dst:word
  static for {`T`} in [First]
    expand Give(dst,Read,`T`)
"""

        def review(lib, app, want):
            run = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="run")
            self.assertEqual(run["observation"]["result"], want)
            return request("api", path="lib.vive", source=lib)["fingerprint"]

        grant = review(provider, client, 28)
        self.assertNotEqual(grant, review(provider.replace("7 tag", "8 tag"), client, 29))
        self.assertNotEqual(grant, review(provider.replace("N=21", "N=31"), client, 38))

        relayed = provider.replace("expand Next(dst,F,T)", "expand Via(dst,F,T)") + """fragment Via(place dst,syntax F,syntax {tag})
  static for tag in [Left]
    expand Next(dst,F,{tag})
"""
        caller = client.partition("pub fn run()")[0] + """fragment Echo(place dst,syntax T)
  expand Give(dst,Read,{T})
pub fn run() -> dst:word
  static for {`tag`} in [First]
    expand Echo(dst,`tag`)
"""
        grant = review(relayed, caller, 28)
        self.assertNotEqual(grant, review(relayed.replace("7 tag", "8 tag"), caller, 29))
        self.assertNotEqual(grant, review(relayed.replace("N=21", "N=31"), caller, 38))

        fixed = provider.replace("pub fragment Give", "fragment Enter").replace("for T", "for {T}")
        fixed += "pub fragment Give(place dst,syntax F)\n  expand Enter(dst,F,First)\n"
        direct = client.partition("  static for")[0] + "  expand Give(dst,Read)\n"
        grant = review(fixed, direct, 28)
        self.assertEqual(grant, review(fixed.replace("4 tag", "5 tag"), direct, 28))

        table = """codes Fee = First=1 Left=2
table Book_1 f32
  16777217.0
table Book_2 u8
  4
fragment Select(place dst,syntax part)
  dst = word(Book_{(Fee::{part})}[0])
fragment Relay(place dst,syntax key)
  expand Select(dst,
    key)
pub fragment Give(place dst,syntax T)
  static for T in [Left]
    expand Relay(dst,T)
"""
        column = table.replace("Book_1 f32", "Book_1\n  columns fee:f32")
        column = column.replace("syntax part)", "syntax part,syntax item=Book_{(Fee::{part})}::fee)")
        column = column.replace("Book_{(Fee::{part})}[0]", "{item}[0]")
        buyer = client.replace("Give(dst,Read,", "Give(dst,")
        for lib in (table, column):
            grant = review(lib, buyer, 16777216)
            self.assertNotEqual(grant, review(lib.replace("f32", "f64"), buyer, 16777217))
            self.assertEqual(grant, review(lib.replace("16777217.0", "16777218.0"), buyer, 16777218))

    def test_a_column_can_read_the_same_code_in_three_supplying_files(self):
        owner = """import relay (Step)
codes Low_Cost = Value=22
pub fragment Give(place dst,syntax x,syntax y,syntax z)
  expand Forward(dst,x,y,z)
fragment Forward(place dst,static key,syntax y,syntax z)
  expand Step(dst,key,y,z)
"""
        relay = """import inner (Read)
codes Low_Cost = Value=31
pub fragment Step(place dst,syntax x,static key,syntax z)
  expand Read(dst,x,key,z)
"""
        inner = """codes Low_Cost = Value=44
pub fragment Read(place dst,syntax x,syntax y,static key,syntax cells=[key,y,x])
  tally:word := 0
  static for cell in cells
    tally = tally +% word({cell}_Cost::Value)
  dst = tally
"""
        app = """import owner (Give)
codes Keys = Low=1
pub fn run() -> dst:word
  expand Give(dst,nameof(Keys,1),nameof(Keys,1),nameof(Keys,1))
"""
        omitted = relay.replace("Read(dst,x,key,z)", "Read(dst,x,key)")
        fixed = inner.replace("static key,", "syntax key=Low,")
        unused = fixed.replace("[key,y,x]", "[y,x]")
        local = unused.replace("dst = tally", "dst = tally +% word({key}_Cost::Value)")
        literal = fixed.replace("[key,y,x]", "[Low,y,x]")
        split = inner.replace("cells=[key,y,x]", "cells=[y,key],syntax rest=[x]")
        split = split.replace("  dst = tally", """  static for cell in rest
    tally = tally +% word({cell}_Cost::Value)
  dst = tally""")
        guarded = inner.replace("[key,y,x]", "[(1,key),(2,y),(3,x)]")
        guarded = guarded.replace("cell in cells\n    tally", "(i,cell) in cells\n    static if i == 2\n      tally")
        for reader in (fixed, literal, unused):
            before = request("api", path="inner.vive", source=reader)
            after = request("api", path="inner.vive", source=reader.replace("Value=44", "Value=45"))
            self.assertEqual(before["fingerprint"] != after["fingerprint"], reader != unused)
        prices = {"owner.vive": 22, "relay.vive": 31, "inner.vive": 44}
        for step, reader in ((relay, inner), (relay, split), (relay, guarded), (omitted, fixed),
                             (omitted, literal), (omitted, local), (omitted, unused)):
            active = {"relay.vive"} if reader == guarded else set(prices)
            if reader == unused:
                active.remove("inner.vive")
            total = sum(prices[file] for file in active)
            files = {"owner.vive": owner, "relay.vive": step, "inner.vive": reader}
            initial = request("api", path="owner.vive", source=owner, files=files)["fingerprint"]
            for name, value in prices.items():
                selected = name in active
                edited = files[name].replace(f"Value={value}", f"Value={value + 1}")
                changed = {**files, name: edited}
                run = request("run", path="app.vive", source=app, files=changed, entry="run")
                self.assertEqual(run["observation"]["result"], total + int(selected))
                approval = request("api", path="owner.vive", source=changed["owner.vive"], files=changed)
                self.assertEqual(initial != approval["fingerprint"], selected)

    def test_a_renamed_static_capture_keeps_its_origin_in_a_list(self):
        owner = """codes Low_Cost = Value=22
pub fragment Give(place dst,syntax choice)
  expand Forward(dst,choice)
fragment Forward(place dst,static key)
  expand Get(dst,key)
fragment Get(place dst,syntax tag,syntax cells=[tag])
  static for cell in cells
    dst=word({cell}_Cost::Value)
"""
        app = """import owner (Give)
codes Keys = Low=1
pub fn run() -> dst:word
  expand Give(dst,nameof(Keys,1))
"""
        forwarded = owner.replace(",syntax cells=[tag])", """)
  expand Use(dst,[tag])
fragment Use(place dst,syntax cells)""")
        for template in (owner, forwarded):
            approvals = []
            for n in (22, 89):
                source = template.replace("Value=22", f"Value={n}")
                run = request("run", path="app.vive", source=app, files={"owner.vive": source}, entry="run")
                self.assertEqual(run["observation"]["result"], n)
                approvals.append(request("api", path="owner.vive", source=source)["fingerprint"])
            self.assertNotEqual(*approvals)

    def test_a_static_name_offered_by_a_helper_keeps_its_capturing_file(self):
        owner = """import relay (Pass)
codes Names = Book=1
bytefields Book3 7 tag:u8@0
pub fragment Get(place dst,syntax F,static prefix=nameof(Names,1))
  expand Pass(dst,F,prefix)
"""
        relay = """bytefields Book3 5 tag:u8@0
pub fragment Pass(place dst,syntax F,syntax key)
  expand F(dst,{key}{(1+2)})
"""
        app = """import owner (Get)
codes Keys = Book=1
fragment Reader(place dst,syntax B)
  dst = {B}.extent
pub fn run() -> dst:word
  expand Get(dst,Reader,nameof(Keys,1))
"""

        def observe(lib, helper, extent):
            files = {"relay.vive": helper}
            api = request("api", source=lib, path="owner.vive", files=files)
            run = request("run", path="app.vive", source=app, files={"owner.vive": lib, **files}, entry="run")
            self.assertEqual(run["observation"]["result"], extent)
            return api["fingerprint"]

        before = observe(owner, relay, 7)
        self.assertEqual(before, observe(owner, relay.replace("Book3 5", "Book3 6"), 7))
        self.assertNotEqual(before, observe(owner.replace("Book3 7", "Book3 4"), relay, 4))

        owner = owner.replace("static prefix", "syntax prefix").replace("Book3", "Book_Tag")
        relay = """bytefields Book_Tag 5 tag:u8@0
pub fragment Pass(place dst,syntax F,static key)
  expand Send(dst,F,[{key}_Tag])
fragment Send(place dst,syntax F,syntax names)
  static for name in names
    expand F(dst,name)
"""
        before = observe(owner, relay, 5)
        self.assertEqual(before, observe(owner.replace("Book_Tag 7", "Book_Tag 4"), relay, 5))
        self.assertNotEqual(before, observe(owner, relay.replace("Book_Tag 5", "Book_Tag 6"), 6))

    def test_computed_names_passed_whole_to_an_open_callback(self):
        provider = """codes Index = i=2 Spare=7
codes Fee3 = Total=7
type Rate3 = u16
bytefields BookX3 4 tag:u8@0
bytefields BookY4 5 tag:u8@0
bytefields BookY3 4 tag:u8@0
bytefields BookX1 4 tag:u8@0
fragment Forward(place dst,syntax F,syntax rate,syntax i)
  static for (side,i) in [(X,1),(Y,2)]
    expand F(dst,Fee{(1)+Index::i},rate,Book{side}{(i+2)})
pub fragment Offer(place dst,syntax F,syntax n)
  expand Forward(dst,F,Rate{(n+2)},Spare)
"""
        caller = """import owner (Offer)
fragment Read(place dst,syntax fee,syntax rate,syntax book)
  dst = dst +% word({fee}::Total) +% sizeof<{rate}>() +% {book}.extent
pub fn run() -> dst:word
  dst = 0
  expand Offer(dst,Read,1)
"""

        def observe(source, value):
            options = dict(path="client.vive", files={"owner.vive": source})
            result = request("run", source=caller, entry="run", **options)["observation"]
            self.assertEqual(result["result"], value)
            return request("api", source="pub import owner (Offer)", **options)["fingerprint"]

        before = observe(provider, 27)
        for old, new, result in (("Total=7", "Total=8", 29), ("u16", "u32", 31), ("BookX3 4", "BookX3 7", 30)):
            self.assertNotEqual(before, observe(provider.replace(old, new), result))
        for unused in ("BookY3", "BookX1"):
            self.assertEqual(before, observe(provider.replace(f"{unused} 4", f"{unused} 7"), 27))

    def test_an_open_worker_input_reviews_the_column_that_fills_it(self):
        provider = """pub record Cell value:word derive copy forget
pub record Pair left:Cell right:Cell derive copy forget
signature: part.right.value:Pair
signature: spare.left.value:Pair
fragment Relay(place dst,syntax apply,syntax role)
  expand apply(dst,fn({role}):word)
pub fragment Give(place dst,syntax apply,syntax `key`=Other,syntax name=Open)
  static for spareColumn in [spare]
    static for {name} in [part]
      expand apply(dst,fn({`key`}):word)
"""
        client = """import lib (Give,Cell,Pair)
fragment Use(place dst,syntax heading)
  worker := {heading}
    value = 9
    return word(0)
  pair := Pair(Cell(1),Cell(2))
  done := worker(edit pair)?
  dst = pair.left.value *% 10 +% pair.right.value +% done
pub fn run() -> result:word
  expand Give(result,Use,{Open})
"""
        def report(source):
            return request("api", path="lib.vive", source=source)["templates"]["Give"]

        def run(source, app):
            return request("run", path="app.vive", source=app, files={"lib.vive": source},
                           entry="run")["observation"]["result"]

        relay = provider.replace("apply(dst,fn({`key`}):word)", "Relay(dst,apply,`key`)")
        bare = relay.replace("`key`", "key")
        marked = relay.replace("`key`", "{key}")
        peer = relay.replace("for {name}", "for `key`").replace("apply,`key`)", "apply,{key})")
        forwarded = peer.replace("pub fragment Give(", """  expand Ignore(..)
fragment Ignore(place dst,syntax apply,syntax role)
  dst = dst +% 0
pub fragment Give(""")
        suffix = relay.replace("syntax `key`", "syntax {key}").replace("for {name}", "for key")
        suffix = suffix.replace("fn({role})", "fn({role}_Tag)").replace("part.right", "part_Tag.right")
        joined = provider.replace("fn({`key`})", "fn(role_`key`)").replace(" part.right", " role_part.right")
        quote = suffix.replace("Relay(dst,apply,`key`)", "apply(dst,fn(`key`_Tag):word)")
        fixed = provider.replace("pub fragment Give(", "fragment Inner(").replace("{name}", "{Open}") + """
pub fragment Give(place dst, syntax apply, syntax ignored)
  expand Inner(dst,apply,{Open})
"""
        # The bare operand in Relay still carries a protected selection.
        selected = provider.split("pub fragment Give")[0].replace("fn({role})", "fn(role)")
        selected += """pub fragment Give(place dst,syntax apply,syntax ignored,syntax key=`spare`)
  static for {key} in [part]
    expand Relay(dst,apply,{key})
"""
        bare_peer = provider.partition("pub fragment Give")[0] + """\
pub fragment Give(place dst,syntax apply,syntax {`key`}=Other)
  static for key in [part]
    static for {key} in [spare]
      expand Relay(dst,apply,`key`)
"""
        forms = {
            "direct": provider, "relay": relay, "bare": bare, "marked": marked, "selected": selected,
            "joined": joined, "peer": peer, "suffix": suffix, "quote": quote, "fixed": fixed,
            "bare peer": bare_peer, "forwarded peer": forwarded,
        }
        named = provider.replace("syntax `key`=Other,syntax name=Open", "syntax name")
        repeated = named.partition("pub fragment Give")[0] + """\
pub fragment Give(place dst,syntax apply,syntax {`key`})
  static for {`key`} in [first]
    static for {`key`} in [last]
      expand Relay(dst,apply,`key`)
"""
        cases = [(form, source, "{Open}") for form, source in forms.items()]
        quoted = peer.replace("apply,{key})", "apply,`key`)").replace("fn({role})", "fn({role}_tail)")
        quoted = quoted.replace("part.right", "part_tail.right").replace("spare.left", "spare_tail.left")
        cases.append(("quoted suffix", quoted, "{Open}"))
        cases += [
            ("named", named, "`key`"),
            ("named relay", named.replace("apply(dst,fn({`key`}):word)", "Relay(dst,apply,`key`)"), "`key`"),
            ("literal", repeated.replace("syntax role", "syntax {role}").replace("[first]", "[part]"), "`key`"),
            ("hole", repeated.replace("[last]", "[part]"), "{`key`}"),
        ]
        roles = provider.partition("fragment Relay")[0]
        indexed = roles + """\
pub fragment Give(place dst,syntax apply,syntax {idx}=2,syntax key=base)
  static for idx,key in [part,part]
    static if {idx} == 2
      expand apply(dst,fn({key}):word)
"""
        renamed = roles + """\
pub fragment Give(place dst,syntax apply,syntax key=base,syntax choice=base,syntax intro=fn({key}):word)
  static for {idx},key in [part]
    static for choice in [1]
      static if {idx} == 1
        expand apply(dst,intro)
"""
        private = renamed.replace("pub fragment Give", "fragment Invoke") + """\
pub fragment Give(place dst,syntax apply,syntax unused)
  expand Invoke(dst,apply,{key},{idx})
"""
        capture = roles + """\
pub fragment Give(place dst,syntax apply,syntax unused,syntax intro=fn({dst}):word)
  static for {dst} in [first]
    expand apply(dst,intro)
"""
        parts = roles.replace("part.right", "spare_a.right").replace("spare.left", "spare_b.left") + """\
pub fragment Give(place dst,syntax apply,syntax bonus)
  static for key in [spare]
    static for kind in [a]
      expand apply(dst,fn({key}_{kind}):word)
"""
        prior = roles.replace("part.right", "spare_a.right") + """\
pub fragment Give(place dst,syntax apply,syntax prefix={prior},syntax suffix=b,syntax flag=0)
  static for {prior} in [spare]
    static for key in [{prefix}]
      static for kind in [{suffix}]
        static if {flag} == 1
          expand apply(dst,fn({key}_{kind}):word)
"""
        cases += [
            ("quoted offer", roles + """\
pub fragment Give(place dst,syntax apply,syntax key=base)
  static for key in [part]
    static for `key` in [spare]
      expand apply(dst,fn({`base`}):word)
""", "{`base`}"),
            ("guarded offer", roles + """\
pub fragment Give(place dst,syntax apply,syntax key=base)
  static for key in [part]
    static if 1 == 0
      expand apply(dst,fn(spare):word)
    static else
      static for `key` in [spare]
        expand apply(dst,fn({`base`}):word)
""", "{`base`}"),
            ("indexed offer", roles + """\
pub fragment Give(place dst,syntax apply,syntax key=base)
  static for idx,key in [spare,part]
    static if idx == 1
      static for `key` in [spare]
        expand apply(dst,fn({`base`}):word)
""", "{`base`}"),
            ("independent index input", indexed, "2"),
            ("independent singleton index", indexed.replace("[part,part]", "[part]"), "2"),
            ("later column names the ordinal", renamed, "{key},{idx}"),
            ("helper selects the first column", private, "{Open}"),
            ("callback names the ordinal", private.replace("{idx}", "{Use}")
             .replace("apply,{key},{Use})", "apply,{key},{apply})"), "{Open}"),
            ("composed ordinal", renamed.replace("{idx} == 1", "{idx}0 == 10"), "{key},{idx}"),
            ("tuple names the ordinal", renamed.replace("choice=base", "choice=(a,b)")
             .replace("in [1]", "in [(0,1)]"), "{key},(v,{idx})"),
            ("tuple supplies the role", roles + """\
pub fragment Give(place dst,syntax apply,syntax fields,syntax key=base,syntax intro=fn({key}):word)
  static for fields in [(other,part)]
    expand apply(dst,intro)
""", "(v,key),{key}"),
            ("tuple supplies an input name", roles + """\
pub fragment Give(place dst,syntax apply,syntax fields,syntax key=base)
  static for fields in [(part,other)]
    expand apply(dst,fn(key):word)
""", "(key,v),{key}"),
            ("tuple supplies a role prefix", roles.replace("part.right", "spare_tag.right") + """\
pub fragment Give(place dst,syntax apply,syntax fields,syntax key=base)
  static for fields in [(spare,other)]
    expand apply(dst,fn({key}_tag):word)
""", "(key,v),{key}"),
            ("omitted role prefix", parts.replace("syntax bonus)", "syntax bonus,syntax prefix=spare)")
             .replace("[spare]", "[{prefix}]"), "0"),
            ("default prefix and supplied suffix", parts.replace("syntax bonus)", "syntax prior=spare,syntax prefix=prior,syntax suffix=b)")
             .replace("[spare]", "[{prefix}]").replace("[a]", "[{suffix}]").replace("spare_b.left", "spare.left"), "..,a"),
            ("default filled by an earlier column", prior, "..,a,1"),
            ("input filled by an earlier column", prior.replace("prefix={prior}", "prefix"), "{prior},a,1"),
            ("copied input names a column", prior.replace("syntax prefix={prior}", "syntax prior=spare,syntax prefix=prior")
             .replace("for {prior} in [spare]", "for prior in [first]")
             .replace("spare_a.right", "first_a.right").replace("spare.left", "spare_a.left"), "..,a,1"),
            ("outer input names a later cell", roles.replace("part.right", "first_b.right") + """\
signature edit: other_a.left.value:Pair
pub fragment Give(place dst,syntax apply,syntax prior,syntax arg=other)
  static for offset,prior in [first]
    static for i,key in [{arg},left]
      static for j,kind in [a,b]
        static if i == j
          expand apply(dst,fn({key}_{kind}):word)
""", "left"),
            ("protected cells share a tuple field", roles.replace("part.right", "first_a.right") + """\
pub fragment Give(place dst,syntax apply,syntax prior,syntax arg,syntax peer)
  static for (peer,prior) in [other first]
    static for i,key in [{arg},{`left`}]
      static if i == 0
        expand apply(dst,fn({key}_a):word)
""", "`left`,{`left`},blank"),
            ("private tuple and joined name", roles.replace("part.right", "xfirst_tag.right") + """\
fragment Work(place dst,syntax job,syntax fields,syntax part=base)
  static for fields in [(first,other)]
    expand job(dst,fn(x{part}_tag):word)
pub fragment Give(place dst,syntax job,syntax extra)
  expand Work(dst,job,(part,x),{part})
""", "{Open}"),
            ("correlated columns", parts.split("pub fragment Give")[0] + """\
signature edit: other_b.left.value:Pair
fragment Relay(place dst,syntax apply,syntax key,syntax kind)
  expand apply(dst,fn({key}_{kind}):word)
pub fragment Give(place dst,syntax apply,syntax flag)
  static gate := flag
  static if gate == 1
    static for i,key in [other,spare]
      static for j,kind in [b,a]
        static if i == j
          expand Relay(dst,apply,{key},{kind})
""", "1"),
            ("two fixed columns name the role", parts + "  dst = dst +% bonus\n", "0"),
            ("a guarded two-part role", parts.replace("      expand", "      static if {bonus} == 0\n        expand"), "0"),
            ("captured place role", roles.replace("part.right", "dst.right") + """\
pub fragment Give(place dst,syntax apply,syntax unused)
  static for `dst` in [spare]
    expand apply(dst,fn({dst}):word)
""", "{Open}"),
            ("capture before a marked column", capture.replace("part.right", "dst.right"), "{Open}"),
            ("marked column in a capture default", capture.replace("part.right", "first_tag.right")
             .replace("fn({dst})", "fn({dst}_tag)"), "{Open}"),
            ("required tuple", renamed.replace("syntax key=base,syntax choice=base", "syntax choice,syntax key=base")
             .replace("in [1]", "in [(1,0)]"), "({idx},v),{key}"),
            ("caller names the ordinal", roles + """\
pub fragment Give(place dst,syntax apply,syntax idx=2,syntax key=base,syntax head=fn({key}):word)
  static for idx,key in [spare,part]
    static if idx == 1
      expand apply(dst,head)
""", "idx,{key}"),
            ("tuple peer in default", roles + """\
pub fragment Give(place dst,syntax apply,syntax outer=base,syntax `inner`=base,syntax head=fn({inner}):word)
  static for (outer,inner) in [(part,spare)]
    expand apply(dst,head)
""", "outer,{outer}"),
            ("earlier column in default", roles + """\
pub fragment Give(place dst,syntax apply,syntax outer=base,syntax `inner`=base,syntax head=fn({inner}):word)
  static for outer in [part]
    static for inner in [spare]
      expand apply(dst,head)
""", "outer,{outer}"),
            ("separate tuple columns", roles + """\
pub fragment Give(place dst,syntax apply,syntax `key`=base)
  static for `key` in [other]
    static for (key,`key`) in [(spare,part)]
      expand apply(dst,fn({key}):word)
""", "{base}"),
            ("later bare cell", roles + """\
signature edit: other.left.value:Pair
pub fragment Give(place dst,syntax apply,syntax key=base)
  static for key in [part]
    static for pick in [`other`,middle]
      expand apply(dst,fn({pick}):word)
""", "middle"),
            ("forwarded default", roles + """\
pub fragment Give(place dst,syntax apply,syntax key=base,syntax heading=fn({key}):word)
  static for {key} in [middle]
    static for {`key`} in [part]
      expand apply(dst,heading)
""", "{`key`}"),
        ]
        for form, readonly, argument in cases:
            with self.subTest(form=form):
                app = client.replace("{Open}", argument)
                edit = readonly.replace("signature: ", "signature edit: ", 1)
                swap = edit.replace(".right.", ".left.")
                with self.assertRaisesRegex(Diagnostic, "assignment requires an edit"):
                    run(readonly, app)
                self.assertEqual((run(edit, app), run(swap, app)), (19, 92))
                active = report(edit)
                self.assertNotEqual(report(readonly), active)
                self.assertNotEqual(report(swap), active)
                self.assertEqual(report(edit.replace("signature: spare", "signature edit: spare")), active)

        # The caller supplies a name through a fragment with no roles of its own.
        receiver = roles.replace("signature: part.", "signature edit: part_a.")
        receiver = receiver.replace("spare.left", "left_b.left")
        receiver += client.partition("\n")[2].partition("pub fn")[0] + """\
pub fragment Give(place dst, syntax arg, syntax enabled=0, syntax blocked=0)
  static for i,key in [{arg},left]
    static for j,kind in [a,b]
      static live := {enabled} == 1
      static stopped := {blocked} == 1
      static if j == i && i == 0 && live && !stopped
        expand Use(dst,fn({key}_{kind}):word)
"""
        caller = """import lib (Give)
fragment Route(place dst)
  dst = 0
  expand Give(dst,part,1)
pub fn run() -> result:word
  expand Route(result)
"""
        moved = receiver.replace("part_a.right", "part_a.left")
        self.assertEqual((run(receiver, caller), run(moved, caller)), (19, 92))
        self.assertNotEqual(report(receiver), report(moved))
        self.assertEqual(report(receiver), report(receiver.replace("left_b.left", "left_b.right")))
        inactive = receiver.replace("{blocked}", "{enabled}")
        self.assertEqual(run(inactive, caller), 0)
        self.assertEqual(report(inactive), report(moved.replace("{blocked}", "{enabled}")))

        prefixed = forwarded.replace("fn({role})", "fn(pre_{role})").replace("signature: ", "signature edit: pre_")
        ambient = client.replace("  expand Give", "  static for key in [spare]\n    expand Give").replace("{Open}", "key")
        swap = prefixed.replace("pre_spare.left", "pre_spare.right")
        self.assertEqual((run(prefixed, ambient), run(swap, ambient)), (92, 19))
        self.assertNotEqual(report(prefixed), report(swap))

        for binder, column, operand in (("idx", "{`choice`}", "`choice`"), ("`idx`", "idx", "{idx}")):
            with self.subTest(ordinal=binder):
                edit = indexed.replace("signature: part", "signature edit: part")
                edit = edit.replace("syntax {idx}", "syntax " + binder).replace("for idx,", "for " + binder + ",")
                edit = edit.replace("[part,part]", "[part]")
                app = client.replace("  expand Give", "  static for " + column + " in [2]\n    expand Give")
                app = app.replace("{Open}", operand + ",{key}")
                swap = edit.replace("part.right", "part.left")
                self.assertEqual((run(edit, app), run(swap, app)), (19, 92))
                self.assertNotEqual(report(edit), report(swap))

        # A bare public label can expose the caller's marked index.
        ambient = client.replace("  expand Give", "  result = 0\n  static for {idx} in [2]\n    expand Give")
        ambient = ambient.replace("{Open}", "idx")
        offered = roles.replace("signature: part", "signature edit: part") + """\
pub fragment Give(place dst,syntax apply,syntax choice=Open)
  static for idx,key in [part,part]
    static for choice in [1]
      static if {idx} == 2
        expand apply(dst,fn({key}):word)
"""
        for selected in (offered, offered.replace("choice", "{choice}")):
            swap = selected.replace("part.right", "part.left")
            self.assertEqual((run(selected, ambient), run(swap, ambient)), (19, 92))
            self.assertNotEqual(report(selected), report(swap))
        hidden = offered.replace("for choice", "for {choice}")
        self.assertEqual(run(hidden, ambient), 0)
        self.assertEqual(report(hidden), report(hidden.replace("part.right", "part.left")))

        for dormant, argument in (
            (private.replace("apply,{key},{idx})", "apply,{key},gate)"), "{Open}"),
            (renamed.replace("in [1]", "in [0,1]").replace("{idx} == 1", "{idx} == 2"), "{key},{idx}"),
            (indexed.replace("syntax {idx}", "syntax `idx`"), "2,{key}"),
        ):
            app = client.replace("  expand Give", "  result = 0\n  expand Give").replace("{Open}", argument)
            self.assertEqual(run(dormant, app), 0)
            self.assertEqual(report(dormant), report(dormant.replace("signature: part", "signature edit: part")))

    def test_an_indexed_worker_opening_uses_the_formal_coordinate(self):
        lib = """record Item size:word derive copy forget
signature: rows:Item[2]
fragment Use(place dst,syntax head)
  step := {head} => size
  dst = step([Item(3),Item(8)],1)?
pub fragment Read(place dst)
  expand Use(dst,fn(rows[which](size),which:word):word)
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  which := 0\n  expand Read(dst)\n"
        fields = dict(path="app.vive", source=app, entry="run")
        self.assertEqual(request("run", files={"lib.vive": lib}, **fields)["observation"]["result"], 8)
        with self.assertRaisesRegex(Diagnostic, "fragment needs an input for 'which'"):
            request("run", files={"lib.vive": lib.replace(",which:word", ",other:word")}, **fields)

    def test_a_supplied_worker_opening_keeps_the_roles_of_its_operands(self):
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)\n"

        def review(source, expected):
            run = request("run", path="app.vive", source=app, files={"lib.vive": source}, entry="run")
            self.assertEqual(run["observation"]["result"], expected)
            return request("api", path="lib.vive", source=source)["templates"]

        for operand in ("owner.size", "owner(size)", "owner=V::a", "owner:u16=V::a", "fn(owner=V::a):word"):
            ty, name, arg = ("u16", "owner", "0") if "=" in operand else ("Box<u16>", "size", "Box(0)")
            head = "{key}" if operand.startswith("fn") else "fn({key}):word"
            if operand == "owner(size)":
                head, arg = "fn({key} tag:u8):word", "Box(0),0"
            source = ("record Box<T> size:T derive copy forget\ncodes V = a=3\n"
                      f"signature: owner:{ty} a:u16\nfragment Use(place dst,syntax key)\n"
                      f"  f := {head} => word({name} -% 1)\n  dst = f({arg})?\n"
                      f"pub fragment Give(place dst,syntax job)\n  expand job(dst,{operand})\n"
                      "pub fragment Read(place dst)\n  expand Give(dst,Use)\n")
            with self.subTest(operand=operand):
                old = review(source, 65535)
                self.assertEqual(old, review(source.replace("a:u16", "a:u32"), 65535))
                typed = ":u16" in operand
                new = review(source.replace("u16", "u32", 1), 65535 if typed else 4294967295)
                for entry in ("Give", "Read"):
                    self.assertEqual(old[entry] == new[entry], typed)
                idle = source.replace("  expand job", "  dst = 73\n  static if 1 == 0\n    expand job")
                skipped = review(idle, 73)
                self.assertEqual(skipped, review(idle.replace("u16", "u32", 1), 73))
                self.assertEqual(skipped, review(idle.replace("a=3", "a=4"), 73))

        indexed = ("record Box<T> size:T derive copy forget\nsignature: rows:Box<u16>[1]\n"
                   "fragment Open(place dst,syntax next,syntax path)\n  expand next(dst,{path}(size))\n"
                   "pub fragment Give(place dst,syntax job)\n  expand Open(dst,job,rows[0])\n"
                   "fragment Use(place dst,syntax key)\n  f := fn({key}):word => word(size -% 1)\n"
                   "  dst = f([Box(0)])?\npub fragment Read(place dst)\n  expand Give(dst,Use)\n")
        self.assertNotEqual(review(indexed, 65535)["Give"],
                            review(indexed.replace("u16", "u32"), 4294967295)["Give"])

    def test_supplied_worker_input_lists_keep_their_group_types(self):
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)\n"
        source = ("signature: left:u16 right:u16\nfragment Use(place dst,syntax inputs)\n"
                  "  f := fn {inputs}:word => word(left -% 1) +% word(right -% 1)\n"
                  "  dst = f(0,0)?\npub fragment Send(place dst,syntax job)\n"
                  "  expand job(dst,(left right))\npub fragment Read(place dst)\n"
                  "  expand Send(dst,Use)\n")

        def review(src, expected):
            result = request("run", path="app.vive", source=app, files={"lib.vive": src}, entry="run")
            self.assertEqual(result["observation"]["result"], expected)
            return request("api", path="lib.vive", source=src)["templates"]

        narrow, wide = 2**16 - 1, 2**32 - 1
        for group, inherited in (("left right", 2), ("left,right", 2), ("left right:u16", 0), ("&left right:u16", 1)):
            text = source.replace("(left right)", "(" + group + ")")
            old = review(text, 2 * narrow)
            for i, key in enumerate(("left:u16", "right:u16")):
                typed = i >= inherited
                after = text.replace(key, key.replace("u16", "u32"), 1)
                new = review(after, narrow + (narrow if typed else wide))
                for name in ("Send", "Read"):
                    self.assertEqual(old[name] == new[name], typed)

        expr = ("signature: left:u16 right:u16\nfragment Use(place dst,syntax value)\n  dst = {value}\n"
                "pub fragment Send(place dst,syntax job)\n  left:word := 2\n  right:word := 3\n"
                "  expand job(dst,(left & right))\npub fragment Read(place dst)\n  expand Send(dst,Use)\n")
        self.assertEqual(review(expr, 2), review(expr.replace("u16", "u32"), 2))

    def test_a_forwarded_worker_array_name_keeps_its_issuer(self):
        roles = "signature: rows:Row<u16>[2]\n"
        sender = ("pub record Box<T> size:T derive copy forget\n"
                  "pub record Row<T> cells:Box<T>[2] derive copy forget\ncodes At = first=0\n" + roles +
                  "fragment Next(place dst,syntax job,syntax row)\n"
                  "  expand job(dst,{row}.cells[At::first].size)\n"
                  "pub fragment Give(place dst,syntax job,syntax base)\n  expand Next(dst,job,{base}[0])\n")
        reader = ("import lib (Give,Box,Row)\n" + roles + "fragment Use(place dst,syntax k)\n"
                  "  f := fn({k} tag:u8):word => word(size -% 1)\n"
                  "  dst = f([Row([Box(0),Box(8)]),Row([Box(4),Box(2)])],0)?\n"
                  "pub fragment Read(place dst)\n  expand Give(dst,Use,rows)\n")

        def report(lib, source, expected=65535):
            app = "import helper (Read)\npub fn run() -> dst:word\n  expand Read(dst)\n"
            run = request("run", path="app.vive", source=app, entry="run",
                          files={"lib.vive": lib, "helper.vive": source})
            self.assertEqual(run["observation"]["result"], expected)
            return request("api", path="helper.vive", source=source, files={"lib.vive": lib})["templates"]["Read"]

        path = sender.replace("{row}.cells[At::first]", "{row}").replace("{base}[0]", "{base}[0].cells[At::first]")
        head = path.replace("{row}.size", "fn({row}.size tag:u8):word")
        for lib, use in ((sender, reader), (sender.replace("{base}", "base"), reader), (path, reader),
                         (head, reader.replace("fn({k} tag:u8):word", "{k}"))):
            old = report(lib, use)
            self.assertEqual(old, report(lib.replace("u16", "u32"), use))
            self.assertNotEqual(old, report(lib, use.replace("u16", "u32"), 4294967295))
            self.assertNotEqual(old, report(lib.replace("first=0", "first=1"), use, 7))

        send = ("signature: left:u16\npub fragment Give(place dst,syntax job,syntax key)\n"
                "  expand job(dst,&{key})\n")
        read = ("import lib (Give)\nsignature: left:u16\nfragment Use(place dst,syntax input)\n"
                "  f := fn({input} right:u8):word => word(left -% 1)\n  dst = f(0,0)?\n"
                "pub fragment Read(place dst)\n  expand Give(dst,Use,left)\n")
        old = report(send, read)
        self.assertEqual(old, report(send.replace("u16", "u32"), read))
        self.assertNotEqual(old, report(send, read.replace("u16", "u32"), 4294967295))

    def test_a_quoted_column_preserves_the_supplied_worker_edit_permission(self):
        library = """pub fragment Give(place dst,syntax job,syntax kind)
  expand job(dst,fn({kind}):word)
"""
        app = """import lib (Give)
record Cell value:word derive copy forget
record Pair a:Cell b:Cell derive copy forget
signature: T.a.value:Pair
signature edit: Left.b.value:Pair
fragment Use(place dst,syntax head)
  step := {head}
    value = 9
    return word(0)
  pair := Pair(Cell(7),Cell(17))
  done := step(edit pair)?
  dst = pair.a.value *% 100 +% pair.b.value +% done
pub fn run() -> dst:word
  static for `T` in [Left]
    expand Give(dst,Use,T)
"""
        def run(source):
            return request("run", path="app.vive", source=source, files={"lib.vive": library},
                           entry="run")["observation"]["result"]

        with self.assertRaisesRegex(Diagnostic, "assignment requires an edit"):
            run(app)
        self.assertEqual(run(app.replace("signature: T", "signature edit: T")), 917)
        self.assertEqual(run(app.replace("Use,T)", "Use,{T})")), 709)

    def test_supplied_heading_distinguishes_a_quoted_piece_from_a_column(self):
        wire = """pub fragment Take(place dst, syntax head)
  step := {head} => word(src -% 1)
  dst = step(0)?
"""
        app = "import lib (Give)\npub fn probe() -> dst:word\n  expand Give(dst)\n"

        def observe(base, lane):
            lib = f"""import wire (Take)
type Price_Base_Base = u{base}
type Price_Base_Lane = u{lane}
pub fragment Give(place dst, syntax `T`=Base)
  static for T in [Lane]
    expand Take(dst,fn(src:Price_`T`_`T`):word)
"""
            files = {"wire.vive": wire, "lib.vive": lib}
            run = request("run", path="main.vive", source=app, files=files, entry="probe")
            self.assertEqual(run["observation"]["result"], 2**base - 1)
            return request("api", path="lib.vive", source=lib, files={"wire.vive": wire})

        original = observe(16, 8)
        self.assertEqual(original, observe(16, 32))
        self.assertNotEqual(original, observe(32, 8))

    def test_issued_field_opening_keeps_its_type_before_a_typed_input(self):
        provider = """pub record Box<T> size:T derive copy forget
signature: owner:Box<u16>
pub fragment Give(place dst,syntax job,syntax term=fn(owner(size) tag:u8):word)
  expand job(dst,term)
"""
        client = """import lib (Box,Give)
fragment Take(place dst,syntax head)
  f := {head} => word(size -% 1)
  dst = f(Box(0),0)?
pub fn run() -> dst:word
  expand Give(dst,Take)
"""
        grants = []
        for width in (16, 32):
            source = provider.replace("Box<u16>", f"Box<u{width}>")
            run = request("run", path="app.vive", source=client, files={"lib.vive": source}, entry="run")
            self.assertEqual(run["observation"]["result"], 2**width - 1)
            grants.append(request("api", path="lib.vive", source=source)["fingerprint"])
        self.assertNotEqual(*grants)

        untyped = "signature: `view`:u16 tag:u16\n" + provider.replace("tag:u8", "view tag")
        changed = untyped.replace("`view`:u16", "`view`:u8")
        caller = client.replace("Box(0),0", "Box(0),300")
        run = request("run", path="app.vive", source=caller, files={"lib.vive": changed}, entry="run")
        self.assertEqual(run["observation"]["result"], 65535)
        self.assertEqual(request("api", path="lib.vive", source=untyped)["fingerprint"],
                         request("api", path="lib.vive", source=changed)["fingerprint"])

    def test_review_keeps_the_edit_issued_to_an_open_worker(self):
        records = """pub record Cell work:word derive copy forget
pub record Holder aa:Cell bb:Cell derive copy forget
"""
        lib = records + """signature edit: base.aa.work:Holder
signature edit: part.bb.work:Holder
signature edit: first.aa.work:Holder
signature edit: lane.bb.work:Holder
fragment Work(place dst,syntax job,syntax part,syntax term=fn({part}):word,syntax quote=fn(`part`):word)
  static for OUTER in [first]
    static for INNER
      expand job(dst,HEADING)
pub fragment Give(place dst,syntax job)
  expand Work(dst,job,base)
"""
        app = """import lib (Cell,Holder,Give)
signature edit: lane.aa.work:Holder
fragment Take(place dst,syntax head)
  f := {head}
    work = 9
    return word(0)
  owner := Holder(Cell(7),Cell(17))
  done := f(edit owner)?
  dst = dst +% owner.aa.work *% 100 +% owner.bb.work +% done
pub fn run() -> dst:word
  dst = 0
  expand Give(dst,Take)
"""

        files = {}

        def run(src, caller=app):
            return request("run", path="app.vive", source=caller, files={**files, "lib.vive": src},
                           entry="run")["observation"]["result"]

        def pin(src):
            return request("api", path="lib.vive", source=src, files=files)["fingerprint"]

        move = {"base.aa": "base.bb", "lane.bb": "lane.aa", "part.bb": "part.aa", "first.aa": "first.bb"}
        for outer, inner, heading, active, dormant, before, after in (
                ("part", "part in [first,lane]", "fn({base}):word", "lane.bb", "base.aa", 1626, 1834),
                ("part", "{part} in [first,lane]", "fn({base}):word", "lane.bb", "base.aa", 1626, 1834),
                ("part", "(other,{part}) in [(first,first),(first,lane)]", "fn({base}):word",
                 "lane.bb", "base.aa", 1626, 1834),
                ("{part}", "part in [lane]", "fn({base}):word", "first.aa", "lane.bb", 917, 709),
                ("part", "`part` in [first,{`part`}]", "fn({`part`}):word", "part.bb", "lane.bb", 1626, 1834),
                ("{part}", "part in [lane]", "term", "base.aa", "lane.bb", 917, 709),
                ("part", "`part` in [lane]", "quote", "part.bb", "base.aa", 709, 917)):
            src = lib.replace("OUTER", outer).replace("INNER", inner).replace("HEADING", heading)
            changed = src.replace(active, move[active])
            self.assertEqual((run(src), run(changed)), (before, after))
            self.assertNotEqual(pin(src), pin(changed))
            self.assertEqual(pin(src), pin(src.replace(dormant, move[dormant])))
            with self.assertRaisesRegex(Diagnostic, "assignment requires an edit"):
                run(src.replace("edit: " + active, ": " + active))

        picker = records + """signature edit: lane.aa.work:Holder

pub fragment Pick(place dst,syntax job,syntax `role`,syntax supplied)
  static for {`role`} in [{supplied}]
    expand job(dst,fn({`role`}):word)
"""
        supplier = """pub import picker (Cell,Holder)
import picker (Pick)
signature edit: lane.bb.work:Holder
pub fragment Give(place dst,syntax job,syntax arg)
  expand Pick(dst,job,{arg},lane)
"""
        relay = records + """signature edit: lane.aa.work:Holder other.bb.work:Holder
fragment Relay(place dst,syntax job,syntax slot)
  expand job(dst,fn({slot}):word)
pub fragment Pick(place dst,syntax job,syntax name,syntax supplied)
  static for name in [{supplied}]
    static for {name} in [other]
      expand Relay(dst,job,{role})
"""
        fixed = supplier.replace(",syntax arg", "").replace("{arg}", "`role`")
        offered = app.replace("Give(dst,Take)", "Give(dst,Take,`role`)")
        default = relay.replace("syntax slot)", "syntax slot,syntax term=fn({slot}):word)")
        default = default.replace("expand job(dst,fn({slot}):word)", "expand job(dst,term)")
        forwarded = default.replace("  expand job(dst,term)", """  expand Pass(dst,job,term)
fragment Pass(place dst,syntax job,syntax next)
  expand job(dst,next)""")
        unused = fixed.replace("syntax job)", "syntax job,syntax ignored)")
        bare = relay.replace("fn({slot})", "fn(slot)")
        for src, helper, caller in ((supplier, picker, offered), (fixed, relay, app),
                                    (fixed, bare, app), (fixed, default, app), (fixed, forwarded, app),
                                    (unused, forwarded, offered)):
            files["picker.vive"] = helper
            prior = pin(src)
            changed = src.replace("lane.bb", "lane.aa")
            self.assertEqual((run(src, caller), run(changed, caller)), (709, 917))
            self.assertNotEqual(prior, pin(changed))
            files["picker.vive"] = helper.replace("lane.aa", "lane.bb").replace("other.bb", "other.aa")
            self.assertEqual(prior, pin(src))

        two = forwarded.replace("[{supplied}]", "[{supplied},lane]")
        two = two.replace("  expand job(dst,next)", "  static for slot in [other]\n    expand job(dst,next)")
        files["picker.vive"] = two
        prior = pin(fixed)
        self.assertEqual(run(fixed), 1626)
        self.assertNotEqual(prior, pin(fixed.replace("lane.bb", "lane.aa")))
        files["picker.vive"] = two.replace("lane.aa", "lane.bb")
        self.assertEqual(run(fixed), 1418)
        self.assertNotEqual(prior, pin(fixed))

        guarded = two.replace("for name in", "for i,name in")
        guarded = guarded.replace("      expand Relay", "      static if i == 2\n        expand Relay")
        files["picker.vive"] = guarded
        self.assertEqual(run(fixed), 0)
        prior = pin(fixed)
        files["picker.vive"] = guarded.replace("other.bb", "other.aa").replace("lane.aa", "lane.bb")
        self.assertEqual(prior, pin(fixed.replace("lane.bb", "lane.aa")))

        repeated = guarded.replace("[{supplied},lane]", "[{supplied},lane,lane]")
        repeated = repeated.replace("{name} in [other]", "{name} in [extra,extra]")
        files["picker.vive"] = repeated
        prior = pin(fixed)
        self.assertEqual(run(fixed), 1834)
        files["picker.vive"] = repeated.replace("lane.aa", "lane.bb")
        self.assertEqual(run(fixed), 1418)
        self.assertNotEqual(prior, pin(fixed))

        suffix = relay.replace("fn({slot})", "fn({slot}_post)")
        files["picker.vive"] = suffix.replace("lane.aa", "lane_post.aa").replace("other.bb", "other_post.bb")
        chosen = fixed.replace("lane.bb", "lane_post.bb")
        changed = chosen.replace("lane_post.bb", "lane_post.aa")
        self.assertEqual((run(chosen), run(changed)), (709, 917))
        self.assertNotEqual(pin(chosen), pin(changed))

        client = app.replace("  expand Give(dst,Take)", "  static for `slot` in [lane]\n    expand Give(dst,Take)")
        ambient = default.replace("lane.aa", "pre_lane.aa").replace("fn({slot})", "fn(pre_{`slot`})")
        files["picker.vive"] = ambient
        before = pin(fixed)
        self.assertEqual(run(fixed, client), 917)
        files["picker.vive"] = ambient.replace("pre_lane.aa", "pre_lane.bb")
        self.assertEqual(run(fixed, client), 709)
        self.assertNotEqual(before, pin(fixed))

        receiver = app.split("pub fn run()")[0].replace("import lib", "import picker")
        receiver = receiver.replace("lane.aa", "pre_q.bb") + """pub fragment Read(place dst)
  static for {slot} in [q]
    expand Give(dst,Take)
"""
        outside = """import picker (Cell,Holder)
import lib (Read)
signature edit: pre_q.aa.work:Holder
pub fn run() -> dst:word
  dst = 0
  expand Read(dst)
"""
        heading = """pub fragment Give(place dst,syntax job,syntax term=fn(pre_{slot}):word)
  expand job(dst,term)
"""
        direct = receiver.replace("  static for {slot} in [q]\n  ", "")
        keyed = """pub fragment Give(place dst,syntax job,syntax `suffix`)
  expand job(dst,fn(pre_`suffix`):word)
"""
        supplied = """pub fragment Give(place dst,syntax job,syntax slot)
  expand job(dst,fn(pre_{slot}):word)
"""
        choice = direct.replace("Read(place dst)", "Read(place dst,syntax slot=q)")
        choice = choice.replace("Give(dst,Take)", "Give(dst,Take,slot)")
        tagged = heading.replace("fn(", "fn(val tag_{slot}:u8,")
        pair = receiver.replace("f(edit owner)", "f(0,edit owner)")
        mode = "signature: tag_q:u8\n" + tagged.replace("val tag_{slot}:u8", "{mode} tag_{slot}")
        issued = pair.replace("{slot} in [q]", "({mode},{slot}) in [(val,q)]")
        captured = heading.replace("dst", "pre_q").replace("pre_{slot}", "pre_q")
        for offer, reader in ((heading, receiver), (heading.replace("pre_{slot}", "pre_q"), direct),
                              (captured, direct.replace("dst", "pre_q")), (supplied, choice),
                              (tagged, pair), (tagged.replace(":u8,", ":u8 "), pair), (mode, issued),
                              (keyed, receiver.replace("Give(dst,Take)", "Give(dst,Take,{slot})"))):
            changed = reader.replace("pre_q.bb", "pre_q.aa")
            files["picker.vive"] = records + offer
            self.assertEqual((run(reader, outside), run(changed, outside)), (709, 917))
            self.assertNotEqual(pin(reader), pin(changed))
            with self.assertRaisesRegex(Diagnostic, "assignment requires an edit"):
                run(reader.replace("signature edit:", "signature:"), outside)
            files["picker.vive"] = records + "signature edit: pre_q.aa.work:Holder\n" + offer
            self.assertEqual(run(reader, outside), 917)
            self.assertEqual(pin(reader), pin(changed))

        partial = issued.replace("Read(place dst)", "Read(place dst,syntax how)").replace("[(val,q)]", "[({how},q)]")
        caller = outside.replace("Read(dst)", "Read(dst,view)")
        files["picker.vive"] = records + "signature edit: pre_r.aa.work:Holder\n" + mode
        changed = partial.replace("pre_q.bb", "pre_q.aa")
        self.assertEqual((run(partial, caller), run(changed, caller)), (709, 917))
        before = pin(partial)
        self.assertNotEqual(before, pin(changed))
        files["picker.vive"] = files["picker.vive"].replace("pre_r.aa", "pre_r.bb")
        self.assertEqual(before, pin(partial))

        term = heading.replace("syntax term", "syntax slot,syntax term").replace("{slot}", "{`slot`}")
        scoped = outside.replace("  expand Read(dst)", "  static for `slot` in [q,r]\n    expand Read(dst)")
        mixed = direct.replace("Give(dst,Take)", "Give(dst,Take,prior)")
        listed = receiver.replace("Read(place dst)", "Read(place dst,syntax keys)").replace("in [q]", "in keys")
        supplied = outside.replace("Read(dst)", "Read(dst,[q,r])")
        for offer, reader, caller in ((term, mixed, scoped), (heading, listed, supplied)):
            files["picker.vive"] = records + "signature edit: pre_r.aa.work:Holder\n" + offer
            reader = reader.replace("pre_q.bb.work:Holder", "pre_q.bb.work:Holder pre_r.bb.work:Holder")
            changed = reader.replace("pre_q.bb", "pre_q.aa")
            self.assertEqual((run(reader, caller), run(changed, caller)), (1626, 1834))
            self.assertNotEqual(pin(reader), pin(changed))
            self.assertEqual(pin(reader), pin(reader.replace("pre_r.bb", "pre_r.aa")))

        files["picker.vive"] = records + heading.replace("syntax term", "syntax slot=s,syntax term")
        reader = listed.replace("syntax keys)", "syntax keys=[q],syntax which=r)")
        reader = reader.replace("Give(dst,Take)", "Give(dst,Take,{which})").replace("pre_q.bb", "pre_s.bb")
        caller = outside.replace("Read(dst)", "Read(dst,[q],s)")
        changed = reader.replace("pre_s.bb", "pre_s.aa")
        self.assertEqual((run(reader, caller), run(changed, caller)), (709, 917))
        self.assertNotEqual(pin(reader), pin(changed))

        tags = "signature: tag_one:u16 tag_two:u16\n" + heading.replace("fn(", "fn(tag_{kind},")
        files["picker.vive"] = records + tags
        nested = listed.replace("    expand Give", "    static for {kind} in [one]\n      expand Give")
        nested = nested.replace("f(edit owner)", "f(300,edit owner)")
        caller = outside.replace("Read(dst)", "Read(dst,[q])")
        renamed = nested.replace("syntax keys)", "syntax keys,syntax kind=info)")
        ambient = caller.replace("  expand Read", "  static for kind in [two]\n    expand Read")
        fixed_name = renamed.replace("pub fragment Read(", "fragment Rows(") + """pub fragment Read(place dst,syntax keys)
  expand Rows(dst,keys,kind)
"""
        fixed_pin = pin(fixed_name)
        before, open_pin = pin(nested), pin(renamed)
        self.assertEqual((run(nested, caller), run(renamed, ambient)), (709, 709))
        files["picker.vive"] = records + tags.replace("tag_two:u16", "tag_two:u8")
        self.assertEqual(before, pin(nested))
        self.assertNotEqual(open_pin, pin(renamed))
        self.assertEqual(run(fixed_name, ambient), 709)
        self.assertEqual(fixed_pin, pin(fixed_name))
        with self.assertRaisesRegex(Diagnostic, "outside u8"):
            run(renamed, ambient)
        files["picker.vive"] = records + tags.replace("tag_one:u16", "tag_one:u8")
        self.assertNotEqual(before, pin(nested))
        with self.assertRaisesRegex(Diagnostic, "outside u8"):
            run(nested, caller)

        explicit = "val tag_{slot} other:u8,edit pre_{slot}.bb.work:Holder"
        files["picker.vive"] = records + heading.replace("pre_{slot}", explicit)
        reader = receiver.replace("signature edit:", "signature: tag_q:u16\nsignature edit:")
        reader = reader.replace("f(edit owner)", "f(0,0,edit owner)")
        changed = reader.replace("pre_q.bb", "pre_q.aa").replace("tag_q:u16", "tag_q:u32")
        self.assertEqual((run(reader, outside), run(changed, outside)), (709, 709))
        self.assertEqual(pin(reader), pin(changed))

    def test_an_open_quoted_input_survives_a_forwarded_worker_name(self):
        sender = """signature: pre_q_tail:u16
pub fragment Send(place dst,syntax job,syntax `slot`)
  expand job(dst,pre_{slot}_tail)
"""
        lib = """import sender (Send)
signature: pre_q_tail:u16
fragment Take(place dst,syntax key)
  step := fn({key}):word => word(pre_q_tail -% 1)
  dst = step(0)?
pub fragment Read(place dst,syntax arg)
  expand Send(dst,Take,arg)
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,q)\n"

        def inspect(source, receiver, expected):
            files = {"sender.vive": source}
            run = request("run", path="app.vive", source=app, files={**files, "lib.vive": receiver}, entry="run")
            self.assertEqual(run["observation"]["result"], expected)
            return request("api", path="lib.vive", source=receiver, files=files)["templates"]["Read"]

        pin = inspect(sender, lib, 65535)
        self.assertNotEqual(pin, inspect(sender.replace("u16", "u32"), lib, 4294967295))
        self.assertEqual(pin, inspect(sender, lib.replace("u16", "u32"), 65535))

    def test_quoted_column_and_earlier_input_supply_distinct_worker_roles(self):
        library = """signature: base:u16 lane:u8
fragment Relay(place dst,syntax job,syntax first,syntax second)
  expand job(dst,fn({first},{second}):word)
pub fragment Give(place dst,syntax job,syntax `part`=base)
  static for `part` in [lane]
    expand CALL
"""
        app = """import lib (Give)
fragment Take(place dst,syntax head)
  step := {head} => 2 *% word(base -% 1) +% word(lane -% 1)
  dst = step(0,0)?
pub fn run() -> dst:word
  expand Give(dst,Take)
"""
        for call in ("job(dst,fn({part},`part`):word)", "job(dst,fn({part},{`part`}):word)",
                     "Relay(dst,job,{part},{`part`})"):
            src = library.replace("CALL", call)
            run = request("run", path="main.vive", source=app, files={"lib.vive": src}, entry="run")
            self.assertEqual(run["observation"]["result"], 2 * 65535 + 255)
            template = request("api", path="lib.vive", source=src)["templates"]
            for width in ("u16", "u8"):
                changed = src.replace(width, "u32")
                self.assertNotEqual(template, request("api", path="lib.vive", source=changed)["templates"])

    def test_supplied_heading_distinguishes_two_annotations_of_the_same_name(self):
        wire = """pub fragment Take(place dst, syntax head)
  step := {head} => word(left -% 1) +% word(right -% 1)
  dst = step(0,0)?
"""
        app = "import lib (Give)\npub fn probe() -> dst:word\n  expand Give(dst)\n"
        heading = "fn(left:T, right:{T}):word"
        for default in (False, True):
            inputs = ", syntax intro=" + heading if default else ""
            operand = "intro" if default else heading

            def observe(base, lane):
                lib = f"""import wire (Take)
type Base = u{base}
type Lane = u{lane}
pub fragment Give(place dst, syntax T=Base{inputs})
  static for {{T}} in [Lane]
    expand Take(dst,{operand})
"""
                files = {"wire.vive": wire, "lib.vive": lib}
                run = request("run", path="main.vive", source=app, files=files, entry="probe")
                self.assertEqual(run["observation"]["result"], 2**base + 2**(base if default else lane) - 2)
                return request("api", path="lib.vive", source=lib, files={"wire.vive": wire})["aliases"]

            current = observe(16, 8)
            self.assertNotEqual(current, observe(32, 8))
            self.assertEqual(current == observe(16, 32), default)

    def test_supplied_heading_distinguishes_an_earlier_input_from_a_column(self):
        source = """import wire (Take)
signature: part:u32 prior:u16 lane:u8
pub fragment Choose(place dst, FORMALS)
  static for part in [lane]
    expand Take(dst,intro)
"""
        take = """pub fragment Take(place dst, syntax head)
  step := {head} => word(NAME -% 1)
  dst = step(0)?
"""
        client = "import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst)\n"
        for formals, operand, role, bits in [
            ('syntax part=prior, syntax intro=fn(part):word', 'intro', 'prior', 16),
            ('syntax intro=fn(part):word, syntax part=prior', 'intro', 'part', 32),
            ('syntax part=prior, syntax intro=fn({part}):word', 'intro', 'prior', 16),
            ('syntax part=prior', 'fn({part}):word', 'lane', 8),
            ('syntax part=prior', 'fn(part):word', 'lane', 8),
            ('syntax part=`prior`', 'fn(part):word', 'lane', 8),
            ('syntax part=`prior`, syntax intro=fn(part):word', 'intro', 'prior', 16),
            ('syntax `part`=prior, syntax intro=fn({part}):word', 'intro', 'prior', 16),
        ]:
            lib = source.replace('intro', operand).replace('FORMALS', formals)
            wire = {'wire.vive': take.replace('NAME', role)}
            def observe(width):
                code = lib.replace(f'{role}:u{bits}', f'{role}:u{width}')
                run = request('run', path='main.vive', source=client, files={**wire, 'lib.vive': code}, entry='probe')
                self.assertEqual(int(run['observation']['result']), 2**width - 1)
                return request('api', path='lib.vive', source=code, files=wire)['templates']['Choose']
            self.assertNotEqual(observe(bits), observe(64))

    def test_fragment_reports_the_setting_used_by_a_literal_worker_input(self):
        provider = """signature: lane:u8 spare:u8
pub fragment Use(place dst, syntax lane)
  next := fn(lane):word => word(lane +% 1)
  dst = next(255)?
"""
        caller = """import model (Use)
signature: lane:u32
pub fn probe():word
  dst := 0
  expand Use(dst, 5)
  return dst
"""
        reports = []
        for source, expected in [(provider, 0), (provider.replace('spare:u8', 'spare:u16'), 0),
                                 (provider.replace('lane:u8', 'lane:u16'), 256)]:
            run = request('run', path='main.vive', source=caller, files={'model.vive': source}, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            reports.append(request('api', path='model.vive', source=source)['fingerprint'])
        self.assertEqual(reports[0], reports[1])
        self.assertNotEqual(reports[0], reports[2])

    def test_renamed_generic_reports_the_width_required_by_a_private_callee(self):
        provider = 'fn inspect<T:integer>(x:T):word => T.is_signed\npub fn visit<I:integer>(x:I):word => inspect(x)?'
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

    def test_api_tracks_a_changed_private_receiver_on_the_same_method(self):
        model = """record Left item:word
record Right item:word
pub method pick<P,Q> in result?:word ok result err -
fn value():word => 7
bind pick<Left,word> value
bind pick<Right,u32> value
pub fn visit<T>():word => pick<Left,T>()?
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
        caller = dict(path='caller.vive', source='import model (visit)\npub fn f():word => visit<word>()?')
        request('check', files={'model.vive': model}, **caller)
        with self.assertRaisesRegex(Diagnostic, 'no implementation'):
            request('check', files={'model.vive': model.replace('Left,T', 'Right,T')}, **caller)

    def test_slice_worker_reports_selections_through_generic_helpers(self):
        model = """extern c fn host() -> out:word = query
fn foreign():word => host()?
fn pair<P,Q>():word => 2
bind pair<u32,word> foreign
fn step<P,Q>():word => pair<P,Q>()?
pub fn visit<A>(edit left right:mutslice<word>) -> out:word => step<word,A>()?
"""
        caller = """import model (visit)
fn worker() -> out:word
  using data:buffer<word> := ..0
  split.call(visit<word>, data, 0, out)?
pub fn answer():word !{spawn}
  scope
    h := spawn worker()?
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
fn innerA<T>(n:T):word => compare(n)?
bind innerA<i8> small
fn innerB<T>(n:T):word => compare(n)?
bind innerB<word> big
fn outerA<T>(n:T):word => {left}(n)?
bind outerA<i8> small
fn outerB<T>(n:T):word => {right}(n)?
bind outerB<word> big
pub fn visit<T>(n:T):word => outerA(n)? +% outerB(n)?
"""
        def query(source):
            return request('api', path='model.vive', source=source, entry='visit')

        model = template.format(left='innerB', right='innerA')
        changed = template.format(left='innerA', right='innerB')
        before = query(model)
        self.assertEqual(before, query(model.replace('outerA', 'z').replace('innerB', 'a')))
        self.assertNotIn('outer', json.dumps(before))
        self.assertNotEqual(before['fingerprint'], query(changed)['fingerprint'])
        caller = dict(path='main.vive', source='import model (visit)\npub fn main():word => visit(i8(0))?')
        self.assertEqual(request('run', files={'model.vive': model}, **caller)['observation']['result'], 20)
        with self.assertRaisesRegex(Diagnostic, 'outside i8'):
            request('check', files={'model.vive': changed}, **caller)

    def test_unsafe_override_does_not_hide_new_exclusions_on_the_default(self):
        model = """extern c threadsafe fn query() -> out:word = first
extern c fn other() -> out:word = second
fn foreign():word => other()?
fn read<T>():word => query()?
bind read<u32> foreign
pub fn visit<A>():word => read<A>()?
pub fn plain():word => query()?
"""
        changed = model.replace('threadsafe ', '')
        for entry, call in [('visit', 'visit<word>'), ('plain', 'plain')]:
            before = request('api', path='model.vive', source=model, entry=entry)
            after = request('api', path='model.vive', source=changed, entry=entry)
            self.assertNotEqual(before['fingerprint'], after['fingerprint'])
            caller = f"""import model ({entry})
pub fn answer():word !{{spawn}}
  scope
    h := spawn {call}()?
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
fn foreign():word => host()?
fn pick<T>():word => 1
bind pick<u32> foreign
fn via<P>():word => pick<P>()?
pub fn visit<A,B>():word !{{spawn}}
  scope
    h := spawn via<{first}>()?
    x := await h
    y := via<{last}>()?
    return x +% y
"""
        model = template.format(first='A', last='B')
        changed = template.format(first='B', last='A')
        before = request('api', path='model.vive', source=model, entry='visit')
        after = request('api', path='model.vive', source=changed, entry='visit')
        self.assertNotEqual(before['fingerprint'], after['fingerprint'])
        buyer = 'import model (visit)\npub fn answer():word !{spawn} => visit<word,u32>()?'
        fields = dict(path='main.vive', source=buyer, entry='answer')
        request('check', files={'model.vive': model}, **fields)
        with self.assertRaisesRegex(Diagnostic, 'threadsafe'):
            request('check', files={'model.vive': changed}, **fields)

    def test_key_supplies_order_through_a_private_helper(self):
        head = 'fn ordered<O:ord>(v:O):word => 0\npub fn visit<K:key>(x:K):word => '
        self.assertEqual(request('api', path='model.vive', source=head + '0'),
                         request('api', path='model.vive', source=head + 'ordered(x)?'))

    def test_signature_keeps_declared_bounds_while_a_body_is_unfinished(self):
        fields = dict(path='draft.vive', source='pub fn cast<X:integer,Y:float>(x:X):Y => missing(x)?')
        sig, = request('signature', entry='cast', **fields)['signatures']
        self.assertEqual(sig['type_bounds'], {'X': 'integer', 'Y': 'float'})

    def test_imported_value_helpers_preserve_local_frame_names(self):
        fields = dict(path='root.vive', files={
            'helpers.vive': 'pub fn identity(b:bool):bool => b',
        }, source="""import helpers
pub fn surface_link_0(n:word) -> value:word => 42
pub fn run(flag:bool):bool => helpers.identity(flag)?
""")
        run = request("run", **fields, entry="run", inputs=[True])["observation"]
        self.assertEqual(run, {"status": "ok", "result": True})
        frame = request("run", **fields, entry="surface_link_0", inputs=[1])["observation"]
        self.assertEqual(frame, {"status": "ok", "result": 42})

    def test_match_returns_the_selected_imported_outcome(self):
        source = """import units as u
fn twice [trap](x:u.N):u.N => x + x
pub fn run(n:u.N):u.N
  match u.bump(n)?
    Ok(next) => return twice(next)?
    Err(_) => return 0
"""
        for n, expected in [(2, {'status': 'ok', 'result': 6}), (3, {'status': 'trap'}),
                            (7, {'status': 'ok', 'result': 0})]:
            with self.subTest(n=n):
                result = request('run', path=HERE/'fixtures/entry.vive', source=source, entry='run', inputs=[n])
                self.assertEqual(result['observation'], expected)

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
pub import right (State as B, step as second)
frame Local x:word
""")
        self.assertEqual(set(request("api", **view)["frames"]), {"A", "B"})
        second = request("api", **view, entry="second")
        self.assertEqual(set(second["frames"]), {"B"})
        self.assertIn("%B.live", second["functions"][0]["frame"])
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
pub fn run(x:bool):bool !{spawn} => h.maybe(x)?
pub fn copy(x:word) -> y:word => x
""")
        rows = {s['name']: s for s in request('signature', **fields)['signatures']}
        self.assertEqual(set(rows), {'run', 'h.maybe', 'p.inc', 'copy'})
        self.assertEqual(rows['h.maybe']['effects'], ['spawn'])
        self.assertEqual(request('signature', **fields, entry='h.maybe')['signatures'], [rows['h.maybe']])

    def test_context_and_run_read_the_same_unsaved_entry_and_import(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'app.vive'
            path.write_text('pub fn old():word => 1')
            files = {'app.vive': 'import helper (value)\npub fn edited():word => value()?',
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
        source = 'import std.bit_count (bits_count_ones)\npub fn run(n:word):word => bits_count_ones(n)?'
        named = request('run', path='entry.vive', source=source, entry='run', **fields)
        self.assertEqual(named['observation']['result'], 2)
        sibling = source.replace('std.bit_count', '"bit_count.vive"')
        edited = request('run', path='std.utf8', source=sibling, entry='run', **fields)
        self.assertEqual(edited['observation']['result'], 2)
        quoted = source.replace('std.bit_count', '"std/bit_count.vive"')
        local = request('run', path='entry.vive', source=quoted, entry='run', **fields)
        self.assertEqual(local['observation']['result'], 30)

    def test_reexported_receiver_keeps_methods_and_their_hidden_result_types(self):
        files = {'model.vive': """domain Count = 0..=9
pub record Item n:word derive copy forget
pub fn Item_count(self:&Item):Count => Count(self.n)?
fn Item_private(self:&Item):word => 12
""", 'facade.vive': 'pub import model (Item as Cell)\npub fn answer():word => 1'}
        client = 'import facade (Cell)\npub fn main():word\n  x := Cell(12)\n  return word(x.count()?)'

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
        files['mid.vive'] = 'import data as old\npub fn make(n:word):old.Item => old.make(n)?'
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
        moved = {path.replace('/types.vive', '/rows.vive'): text.replace('/types.vive', '/rows.vive')
                 for path, text in files.items()}
        self.assertEqual(request('api', path='root.vive', files=moved, source=exports), api)

        files['a/types.vive'] = files['a/types.vive'].replace('module types', 'module z')
        source = 'import a\nimport "b/types.vive" as aa\nimport "b/types.vive" as z'
        row, = request('signature', path='root.vive', files=files, source=source, entry='a.make')['signatures']
        self.assertEqual(row['success'][0]['type'], 'a.model.Item')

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
        self.assertEqual(before['tables'], {
            'Keys': {'length': 2, 'columns': 2},
            'Price::value': {'type': 'f32', 'length': 1},
            'Price::count': {'type': 'u16', 'length': 1},
            'text': {'type': 'u8', 'length': 2, 'offsets': {'type': 'u16', 'length': 3}},
        })
        selected = request('api', entry='read', **query)
        files['data.vive'] += '  ""\n'
        after = request('api', **query)
        self.assertNotEqual(before['fingerprint'], after['fingerprint'])
        self.assertEqual(after['tables']['text']['offsets']['length'], 4)
        self.assertEqual(selected, request('api', entry='read', **query))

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
pub fragment Default(place dst, input:T, syntax T=Width)
  dst = word(input)
pub signature Row n:Width
"""}
        fields = dict(path='root.vive', files=files, source='pub import model (Narrow, Default, Row, Width as Size)')
        forms = request('api', **fields)['templates']
        signature, = request('signature', entry='Narrow', **fields)['templates']
        self.assertEqual(forms['Narrow']['parameters'], signature['parameters'])
        self.assertEqual(signature['parameters'][1]['type'], 'Size')
        self.assertEqual(forms['..Row']['parameters'][0]['type'], 'Size')
        self.assertEqual(forms['Default']['parameters'][1]['type'], 'T')
        self.assertEqual(forms['Default']['parameters'][2]['default'], 'Size')

        fields['source'] = 'pub import model (Default)'
        files['model.vive'] = files['model.vive'].replace('pub type', 'type')
        before = request('api', **fields)
        files['model.vive'] = files['model.vive'].replace('u16', 'u32')
        after = request('api', **fields)
        self.assertEqual(after['aliases']['model.Width']['resolved']['kind'], 'u32')
        self.assertNotEqual(before['fingerprint'], after['fingerprint'])

        files['model.vive'] = 'type T = u8\n' + files['model.vive'].replace('input:T', 'input:&T')
        self.assertEqual(after['aliases'], request('api', **fields)['aliases'])

    def test_a_syntax_parameter_shadows_an_import_in_a_capture_type(self):
        provider = """import first as Keys
import second as Ink
type Box<T> = T
pub fragment Direct(place dst, syntax Keys=Ink, n:Keys.Item=255)
  dst = word(n +% 1)
pub fragment Wrapped(place dst, syntax `Keys`=Ink, syntax T=Box<`Keys`.Item>, n:T=255)
  dst = word(n +% 1)
"""
        files = {'first.vive': 'pub type Item = u8', 'second.vive': 'pub type Item = u16',
                 'other.vive': 'pub type Item = u16', 'color.vive': provider}
        fields = dict(path='app.vive', source='pub import color (Direct, Wrapped)', files=files)
        before = request('api', **fields)
        direct, = request('signature', entry='Direct', **fields)['templates']
        wrapped, = request('signature', entry='Wrapped', **fields)['templates']
        self.assertEqual(direct['parameters'][2]['type'], 'Keys.Item')
        self.assertEqual(wrapped['parameters'][2]['default'], 'color.Box<{`Keys`}.Item>')
        files['color.vive'] = provider.replace('import first', 'import other')
        self.assertEqual(before['fingerprint'], request('api', **fields)['fingerprint'])
        files['second.vive'] = 'pub type Item = u8'
        self.assertNotEqual(before['fingerprint'], request('api', **fields)['fingerprint'])

        fields['source'] += '\npub import first (Item as Mint)'
        for written, shown in [('`Keys`.Item', 'Mint'), ('Box<`Keys`.Item>', 'color.Box<Mint>')]:
            files['color.vive'] = provider.replace('n:Keys.Item=', 'n:' + written + ' =')
            direct, = request('signature', entry='Direct', **fields)['templates']
            self.assertEqual(direct['parameters'][2]['type'], shown)
            form = request('api', **fields)['templates']['Direct']
            self.assertEqual(form['parameters'][2]['type'], shown)

        for operand in ('place Keys', 'static `Keys`'):
            files['color.vive'] = provider.replace('syntax Keys=Ink, n:Keys.Item',
                                                   operand + ', syntax W={Keys}.Item, n:W')
            direct, = request('signature', entry='Direct', **fields)['templates']
            self.assertEqual(direct['parameters'][2]['default'], 'Mint')

    def test_heading_selects_lexical_type_family_input_or_static_column(self):
        source = """pub type T = u8
pub family Build name T
  static for {T} in [u32]
    pub fn name(n:`T`=255):word => word((n +% 1) *% (n +% 2))
"""
        views = []
        for ty, answer in [('`T`', 0), ('T', 256), ('{T}', 65792)]:
            text = source.replace('`T`', ty)
            views.append(request('api', path='hue.vive', source=text)['fingerprint'])
            client = text + 'instantiate Build(worker,u16)\npub fn run():word => worker()?'
            self.assertEqual(request('run', path='hue.vive', source=client, entry='run')['observation']['result'], answer)
        self.assertEqual(len(set(views)), 3)

    def test_a_forwarded_prefix_binds_before_the_worker_type_parameter(self):
        source = """type Site = u8
pub family Build name Tags=[S]
  static for Q in Tags
    static for P in [Q]
      pub fn name<Site>(x:{P}ite, g:Site):{P}ite => x
"""
        client = """import model (Build)
instantiate Build(calc)
pub fn go():word => word(calc<u16>(255, 4)? +% 1)
"""
        for selector, result in [('Tags', 0), ('[S]', 256)]:
            text = source.replace('in Tags', 'in ' + selector)
            api = request('api', path='model.vive', source=text)
            self.assertEqual('Site' in api.get('aliases', {}), selector == 'Tags')
            run = request('run', path='app.vive', source=client, files={'model.vive': text}, entry='go')
            self.assertEqual(run['observation']['result'], result)

    def test_indented_fields_reach_only_the_private_types_they_select(self):
        source = """type T = u8
type Outer = u16
type Fixed = u32
pub family Build name T = Outer
  static for {T} in [Fixed]
    static for U in [T]
      pub record name derive copy forget
        low:`T`
        high:U
"""
        view = request('api', path='pair.vive', source=source)
        self.assertEqual(set(view['aliases']), {'T', 'Outer'})
        client = source + """instantiate Build(Pair)
pub fn run():word
  p := Pair(255, 255)
  return word(p.low +% 1) + word(p.high +% 1)
"""
        self.assertEqual(request('run', path='pair.vive', source=client, entry='run')['observation']['result'], 256)

    def test_written_and_defaulted_fields_reach_distinct_aliases(self):
        for kind in ['record', 'kind']:
            source = f"""type Lane = u8
type Other = u16
pub family Build kind=record Lane=Other
  places: Lane
  pub {kind} Pair y:`Lane`=1 x derive copy forget
"""
            files = dict(path='app.vive', files={'lib.vive': source})
            view = request('api', source='pub import lib (Build)', **files)
            self.assertEqual(set(view['aliases']), {'lib.Lane', 'lib.Other'})
            client = """import lib (Build)
instantiate Build
pub fn read():word
  p := Pair(255, 255)
  return word(p.x +% 1) - word(p.y +% 1)
"""
            self.assertEqual(request('run', source=client, entry='read', **files)['observation']['result'], 256)

    def test_a_static_count_can_share_its_name_with_the_element_type(self):
        source = """type Lane = u8
pub fragment Build(place dst, static Lane, syntax Buf=`Lane`[Lane], v:Buf = [255,4])
  dst = word(v[0] +% 1)
"""
        fields = dict(path='app.vive')
        row, = request('signature', source=source, entry='Build', **fields)['templates']
        shown = row['parameters'][2]['default']
        client = source.replace('`Lane`[Lane]', shown) + 'pub fn run() -> dst:word\n  expand Build(dst,2)'
        self.assertEqual(request('run', source=client, entry='run', **fields)['observation']['result'], 0)
        bare = source.replace('`Lane`', 'Lane')
        self.assertNotEqual(request('api', source=source, **fields)['fingerprint'],
                            request('api', source=bare, **fields)['fingerprint'])

    def test_fixed_helper_count_keeps_the_declared_type(self):
        for key in ('Lane', '`Lane`'):
            source = f"""type Lane = u8
fragment Inner(place dst, static {key}=2, v:{key} = 255)
  dst = word(v +% 1)
pub fragment Build(place dst)
  expand Inner(dst)
"""
            view = dict(path='app.vive', source='pub import hue (Build)', files={'hue.vive': source})
            before = request('api', **view)
            view['files']['hue.vive'] = source.replace('u8', 'u16')
            after = request('api', **view)
            self.assertEqual(after['aliases']['hue.Lane']['resolved']['kind'], 'u16')
            self.assertNotEqual(before['fingerprint'], after['fingerprint'])

    def test_review_names_the_catalog_passed_to_a_quoted_input(self):
        source = """codes A = N=2
codes pickX = N=5
fragment Read(place dst,syntax `pick`)
  dst = word(`pick`::N)
pub fragment Quote(place dst)
  static for catalog in [A,pickX]
    expand Read(dst,{catalog})
"""
        entries = request("api", path="lib.vive", source=source)["templates"]["Quote"]["expansions"]
        self.assertEqual({k: v for e in entries for k, v in e["constants"].items()},
                         {"A::N": 2, "pickX::N": 5})

    def test_review_uses_the_column_that_supplies_a_guard(self):
        fees = "codes Book_Green = At=7\ncodes Book_Blue = At=5 Spare=8\n"

        def check(rows, call, active=True):
            source = fees + rows
            app = "import lib (Read)\npub fn run() -> dst:word\n" + call
            pin = request("api", path="lib.vive", source=source)["fingerprint"]
            for edit, expected in ((source.replace("At=5", "At=3"), 3), (source.replace("Spare=8", "Spare=9"), 5)):
                run = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
                self.assertEqual(run["observation"]["result"], expected if active else 0)
                self.assertEqual(pin == request("api", path="lib.vive", source=edit)["fingerprint"], expected == 5 or not active)

        for flag in ("flag", "{flag}"):
            take = """fragment Take(place dst,static flag,syntax pairs)
  dst = 0
  static for (flag,T) in pairs
    static if FLAG == 1
      dst = word(Book_{T}::At)
pub fragment Read(place dst,syntax rows=[(0,Green)])
  expand Take(dst,0,{rows})
"""
            check(take.replace("FLAG", flag), "  expand Read(dst,[(1,Blue)])\n")
            fixed = take.replace("syntax rows=[(0,Green)]", "syntax key=Green")
            fixed = fixed.replace("{rows}", "[(0,{key}),(0,Green)]").replace("FLAG", flag)
            check(fixed, "  expand Read(dst,Blue)\n", active=False)

        header = "pub fragment Read(place dst,syntax T=Green,syntax gate=0)\n  dst = 0\n"
        for column, flag, outer in (("flag", "{`flag`}", "`flag`"), ("{`flag`}", "{flag}", "flag")):
            row = f"  static for {column} in [0]\n    static if {flag} == 1\n      dst = word(Book_{{T}}::At)\n"
            check(header + row, f"  static for {outer} in [1]\n    expand Read(dst,Blue,flag)\n")
        check(header + """  static for `flag` in [0]
    static for {`flag`} in [1]
      static if {flag} == 1
        dst = word(Book_{T}::At)
""", "  expand Read(dst,Blue)\n")

        indirect = """pub fragment Read(place dst,syntax T=Green,static flag=0,syntax pivot=flag)
  dst = 0
  static for {`flag`} in [0]
    static for pivot in [1]
      static live := {`flag`} == 1
      static if (
        live == false
      )
        dst = 0
      static else
        dst = word(Book_{T}::At)
"""
        check(indirect, "  expand Read(dst,Blue,1,{`flag`})\n")
        same = indirect.replace("static flag=0,syntax pivot=flag", "syntax flag=0")
        same = same.replace("for {`flag`}", "for `flag`").replace("for pivot", "for flag")
        call = "  static for {`flag`} in [1]\n    expand Read(dst,Blue,`flag`)\n"
        check(same, call)
        check(same.replace("live == false", "live || true"), call, active=False)

        assigned = """pub fragment Read(place dst,syntax T=Green,syntax flag=0)
  dst = 0
  static for `flag` in [0]
    static flag := 1
    static live := {`flag`} == 1
    static if live
      dst = word(Book_{T}::At)
"""
        check(assigned, call)
        check(assigned.replace("if live", "if live && !live"), call, active=False)

        forwarded = """fragment Inner(place dst,syntax T=Green,syntax flag=0)
  dst = 0
  static for flag in [0]
    static live := flag == 1
    static if live
      dst = word(Book_{T}::At)
pub fragment Read(place dst,syntax S=Green,syntax P=0)
  expand Inner(dst,{S},{P})
"""
        check(forwarded, call)
        check(forwarded.replace("flag", "{flag}"), call, active=False)
        check(forwarded.replace("if live", "if live != live"), call, active=False)

        inputs = """pub fragment Read(place dst,syntax T=Green,syntax flag=0,static on=1)
  dst = 0
  static for flag in [0]
    static for {`flag`} in [1]
      static live := flag == 1
      static peer := on == 1
      static yes := live && !peer
      static if yes
        dst = word(Book_{T}::At)
"""
        input_call = "  static for flag in [1]\n    expand Read(dst,Blue,{`flag`},0)\n"
        check(inputs, input_call)
        check(inputs.replace("live && !peer", "live != live"), input_call, active=False)

        operands = """pub fragment Read(place dst,syntax T=Green,syntax flag=0)
  dst = 0
  static yes := false && flag == 1
  static if yes
    dst = word(Book_{T}::At)
"""
        call = "  expand Read(dst,Blue,false||1)\n"
        check(operands, call)
        check(operands.replace("flag == 1", "(flag == 1)"), call, active=False)
        paired = operands.replace("static yes := false && flag == 1", """static first := flag == 1
  static second := flag == 0
  static yes := first && second""")
        check(paired, "  expand Read(dst,Blue,true||0)\n")
        check(paired.replace("syntax flag", "static flag"), "  expand Read(dst,Blue,1)\n", active=False)

        marked = paired.replace("first := flag == 1", "`first` := (flag == 1)")
        marked = marked.replace("flag == 0", "(flag == 1)").replace("first && second", "`first` != second")
        check(marked, call, active=False)
        check(marked.replace("`first`", "unknownOperand").replace("second", "operand"), call, active=False)
        direct = operands.replace("static yes := false && flag == 1\n  static if yes", "static if false && {flag} == 1")
        check(direct, call)
        check(direct.replace("{flag} == 1", "({flag} == 1)"), call, active=False)
        forward = operands.splitlines()[0] + "\n  expand Take(dst,{T},{flag})\n"
        forwarded = operands.replace("pub fragment Read(", "fragment Take(") + forward
        check(forwarded, call)
        check(forwarded.replace("flag == 1", "(flag == 1)"), call, active=False)
        check(marked.replace("pub fragment Read(", "fragment Take(") + forward, call, active=False)
        static_pair = paired.replace("pub fragment Read(", "fragment Take(") + forward
        static_pair = static_pair.replace("syntax flag", "static flag").replace("flag ==", "`flag` ==")
        check(static_pair, "  expand Read(dst,Blue,1)\n", active=False)
        rebound = paired.replace("syntax flag", "static flag")
        rebound = rebound.replace("static second", "static flag := 0\n  static second")
        check(rebound, "  expand Read(dst,Blue,1)\n")
        private = rebound.replace("static first := flag == 1", "static n := flag\n  static first := {n} > 0")
        private = private.replace("static flag := 0", "static n := 0").replace("flag == 0", "{n} > 0")
        check(private.replace("first && second", "first && !second"), "  expand Read(dst,Blue,1)\n")
        shadow = """pub fragment Read(place dst,syntax T=Green,static flag=0)
  dst = 0
  static `n` := 0
  static n := flag
  static if {n} == 1
    dst = word(Book_{T}::At)
"""
        check(shadow, "  expand Read(dst,Blue,1)\n")
        fixed = shadow.replace("n := flag", "{`n`} := 1")
        check(fixed, "  expand Read(dst,Blue)\n")
        reverse = fixed.replace("`n` := 0", "{`n`} := 0").replace("{`n`} := 1", "`n` := 1")
        check(reverse, "  expand Read(dst,Blue)\n", active=False)
        crossed = private.replace("static n := 0", "static `n` := 0").replace("second := {n}", "second := {`n`}")
        check(crossed.replace("first && second", "first && !second"), "  expand Read(dst,Blue,1)\n")
        flip = rebound.replace("static flag := 0", "static first := !first").replace("second := flag == 0", "second := !first")
        check(flip.replace("first && second", "first != second"), "  expand Read(dst,Blue,1)\n")
        quote = rebound.replace("static flag=0", "static `flag`=0")
        quote = quote.replace("flag ==", "{`flag`} ==").replace("flag := 0", "{flag} := 0")
        check(quote, "  expand Read(dst,Blue,1)\n")
        typed = "type Amount = word\n" + rebound.replace("static flag=0", "static flag=0,static other=0")
        typed = typed.replace("static flag := 0", "static flag := other")
        check(typed, "  expand Read(dst,Blue,1)\n")
        marked = typed.replace("static flag=0", "static `flag`=0")
        marked = marked.replace("flag ==", "{`flag`} ==").replace("flag := other", "{flag} := other")
        check(marked, "  expand Read(dst,Blue,1)\n")
        check(typed.replace("flag := other", "flag := flag"), "  expand Read(dst,Blue,1)\n", active=False)
        local = "type Amount = word\n" + private.replace("n := flag", "n := 1").replace("{n} > 0", "n == 1")
        local = local.replace("n := 0", "n := 0\n  static {n} := flag")
        check(local.replace("first && second", "first && !second"), "  expand Read(dst,Blue,1)\n")
        for slot in ("{flag}", "`flag`"):
            own = operands.replace("syntax flag=0", f"static {slot}=0")
            own = own.replace("static yes := false && flag == 1", f"static flag := 0\n  static yes := {slot} == 1")
            check(own, "  expand Read(dst,Blue,1)\n")
        chain = "  static n0 := flag\n" + "".join(
            f"  static n{i+1} := n{i} + n{i}\n" for i in range(24)
        )
        summed = operands.replace("syntax flag", "static flag")
        summed = summed.replace("  static yes := false && flag == 1", chain + "  static yes := n24 != 0")
        check(summed, "  expand Read(dst,Blue,1)\n")
        check(summed.replace("n24 != 0", "n24 != n24"), "  expand Read(dst,Blue,1)\n", active=False)

    def test_repeated_guards_keep_distinct_local_ordinals(self):
        source = """codes Fee_0 = At=2
codes Fee_1 = At=3
pub fragment Read(place dst,syntax label=At,static flag=1)
  dst = 0
  static for row in [0]
    static live := flag == 1
    static n := 0
"""
        arm = "    static if live\n      dst = dst +% word(Fee_{(n)}::{label})\n"
        source += arm * 2 + arm.replace("      dst", "      static n := 1\n      dst")
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,At,1)\n"
        pin = request("api", path="lib.vive", source=source)["fingerprint"]
        for old, expected in (("At=2", 13), ("At=3", 9)):
            edit = source.replace(old, "At=5")
            run = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
            self.assertEqual(run["observation"]["result"], expected)
            self.assertNotEqual(request("api", path="lib.vive", source=edit)["fingerprint"], pin)

    def test_review_keeps_the_first_protected_column_when_its_name_reopens(self):
        wire = """codes A_Fee = Item=1
codes B_Fee = Item=4
codes C_Fee = Item=7
pub fragment Read(place dst,syntax {`key`},syntax label)
  static for {`key`} in [A]
    static for {`key`} in [B]
      static for {`key`} in [C]
        dst = word({key}_Fee::{label})
"""
        client = "import wire (Read)\npub fn probe() -> dst:word\n"
        pin = request("api", path="wire.vive", source=wire)["fingerprint"]
        for key, value in (("key", 7), ("`key`", 1)):
            run = request("run", path="app.vive", source=client + f"  expand Read(dst,{key},Item)\n",
                          files={"wire.vive": wire}, entry="probe")
            self.assertEqual(run["observation"]["result"], value)
            edit = wire.replace(f"Item={value}", "Item=5")
            self.assertNotEqual(pin, request("api", path="wire.vive", source=edit)["fingerprint"])
        spare = wire.replace("Item=4", "Item=5")
        self.assertEqual(pin, request("api", path="wire.vive", source=spare)["fingerprint"])

    def test_review_follows_the_exact_column_named_by_a_quoted_input(self):
        app = "import lib (Bind)\npub fn run() -> dst:word\n  expand Bind(dst)"
        for inputs, formal, rows, caller, supplied in (
            ("key", "`T`", "T {T} in [i j]\n    expand Use(dst,{T})", "T", "T"),
            ("x,syntax key={x}", "{T}", "T in [j]\n    expand Use(dst,`T`)", "{T}", "T"),
            ("key", "S,syntax `T`=S", "S in [j]\n    static for `T` in [i]\n      expand Use(dst,{T})", "{T}", "{T}"),
            ("key", "S,syntax `R`=R,syntax `T`=`R`", "`R` in [j]\n    expand Use(dst,{T})", "T", "T"),
            ("key", "S,syntax `R`={`S`},syntax T={`R`}",
             "`R` in [j]\n    static for {S} in [First]\n      static for T in [i]\n        expand Use(dst,`R`)", "T", "T"),
        ):
            lib = f"""codes Book_i = N=5
codes Book_j = N=6
codes Book_First = N=7
fragment Use(place dst,syntax {inputs},n:word=word(Book_{{key}}::N))
  dst = n
fragment Read(place dst,syntax {formal})
  static for {rows}
pub fragment Bind(place dst)
  static for {caller} in [First]
    expand Read(dst,{supplied})
"""
            reviews = []
            for price in (6, 9):
                source = lib.replace("N=6", f"N={price}")
                result = request("run", path="app.vive", source=app, files={"lib.vive": source}, entry="run")
                self.assertEqual(result["observation"]["result"], price)
                reviews.append(request("api", path="lib.vive", source=source)["fingerprint"])
            self.assertNotEqual(*reviews)
            unused = request("api", path="lib.vive", source=lib.replace("N=5", "N=9"))
            self.assertEqual(reviews[0], unused["fingerprint"])

    def test_open_column_names_leave_the_enclosing_holes_independent(self):
        lib = """codes Book_i_m = N=1
codes Book_i_n = N=2
codes Book_j_m = N=3
codes Book_j_n = N=4
codes Book_k_p = N=5
fragment Price(place dst,syntax a,syntax b,n:word=word(Book_{a}_{b}::N))
  dst = n
fragment Pick(place dst,syntax S,syntax R)
  static for T in [j]
    static for U in [n]
      static for S in [k]
        static for R in [p]
          expand Price(dst,{T},{U})
pub fragment Read(place dst,syntax x=X,syntax y=Y)
  static for {T} in [i]
    static for {U} in [m]
      expand Pick(dst,x,y)
"""

        def review(text):
            return request("api", path="lib.vive", source=text)["fingerprint"]

        joined = lib.replace("syntax a,syntax b", "syntax key").replace("Book_{a}_{b}", "{key}")
        joined = joined.replace("Price(dst,{T},{U})", "Price(dst,Book_{T}_{U})")
        def exercise(provider, cases):
            base = review(provider)
            for names, price in cases:
                app = f"import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,{names})"
                observed = request("run", path="app.vive", source=app, files={"lib.vive": provider}, entry="run")
                self.assertEqual(observed["observation"]["result"], price)
                self.assertNotEqual(base, review(provider.replace(f"N={price}", "N=9")))

        for provider in (lib, joined):
            self.assertEqual(review(provider), review(provider.replace("N=5", "N=9")))
            exercise(provider, (("T,U", 1), ("X,T", 2), ("U,Y", 3), ("X,Y", 4)))
            copied = "codes Book_q_m = N=6\ncodes Book_i_q = N=7\n" + provider
            copied = copied.replace("syntax S,syntax R)", "syntax S,syntax R,syntax H=S)")
            copied = copied.replace("          expand Price", "          static for H in [q]\n            expand Price")
            exercise(copied, (("T,U", 6), ("U,T", 7)))

    def test_a_code_guard_distinguishes_fixed_and_replaceable_slots(self):
        prices = """codes Gate_T = On=0
codes Gate_yes = On=1
codes Price_Y = N=4
"""
        step = """fragment Step(place dst,syntax item,syntax {T}=T)
  dst = 0
  static live := Gate_{T}::On
  static if live == 1
    dst = word(Price_{item}::N)
"""
        fixed = step + "pub fragment Read(place dst,syntax item)\n  expand Step(dst,item)\n"
        quoted = fixed.replace("syntax {T}=T", "syntax `Gate_T`").replace("Gate_{T}", "`Gate_T`")
        quoted = quoted.replace("expand Step(dst,item)", "expand Step(dst,item,`Gate_yes`)")
        opened = step + "pub fragment Read(place dst,syntax item,syntax {T}=T)\n  expand Step(dst,item,{T})\n"
        column = """pub fragment Read(place dst,syntax item,syntax key)
  dst = 0
  static for key in [Gate_yes]
    static if Gate_T::On == 1
      dst = word(Price_{item}::N)
"""
        for body, arg, want in ((fixed, "", 0), (quoted, "", 4), (opened, ",yes", 4), (column, ",Gate_T", 4)):
            lib = prices + body
            app = f"import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,Y{arg})"
            got = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="run")
            self.assertEqual(got["observation"]["result"], want)
            grant = request("api", path="lib.vive", source=lib)
            edit = request("api", path="lib.vive", source=lib.replace("N=4", "N=5"))
            self.assertEqual(grant["fingerprint"] != edit["fingerprint"], bool(want))

        for name in ("Gate_T", "`Gate_T`", "{Gate_T}", "{`Gate_T`}"):
            lib = prices + column.replace("syntax key)", "syntax key=Other)").replace("Gate_T::On", name + "::On")
            app = f"import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,Y,{name})"
            got = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="run")
            self.assertEqual(got["observation"]["result"], 4)
            facts = request("api", path="lib.vive", source=lib)["templates"]["Read"]["constants"]
            self.assertEqual(facts["Gate_yes::On"], 1)
            self.assertNotIn("Gate_T::On", facts)

    def test_review_a_private_catalog_completed_by_two_caller_columns(self):
        fees = """codes Book_w_z = N=7
pub fragment Step(place dst,syntax name,n:word=word({name}::N))
  dst = n
"""
        lib = """import fees (Step)
codes Book_j_n = N=1
codes Book_w_n = N=2
codes Book_w_z = N=3
fragment Select(place dst,syntax S,syntax R,syntax {H}={S},syntax {G}={R})
  static for T in [j]
    static for U in [n]
      static for {H} in [q]
        static for {G} in [p]
          expand Step(dst,Book_{T}_{U})
pub fragment Read(place dst,syntax x,syntax y)
  expand Select(dst,x,y)
"""

        def review(src, owner=fees):
            return request("api", path="lib.vive", source=src, files={"fees.vive": owner})["fingerprint"]

        app = "import lib (Read)\npub fn run() -> dst:word\n"
        base = review(lib)
        self.assertEqual(base, review(lib, fees.replace("N=7", "N=9")))
        for row, price in (("{T} in [w]", 2), ("({T},{U}) in [(w,z)]", 3)):
            source = app + f"  static for {row}\n    expand Read(dst,T,U)"
            files = {"lib.vive": lib, "fees.vive": fees}
            observed = request("run", path="app.vive", source=source, files=files, entry="run")
            self.assertEqual(observed["observation"]["result"], price)
            self.assertNotEqual(base, review(lib.replace(f"N={price}", "N=9")))

        helper = """codes Quiet = N=8
fragment Step(place dst,syntax a,syntax b)
  dst = word(Book_{a}_{b}::N) +% word(Quiet::N)
"""
        body = lib.replace("import fees (Step)\n", helper).replace("Book_{T}_{U}", "{T},{U}")
        caller = app + "  static for ({T},{U}) in [(w,z)]\n    expand Read(dst,T,U)"
        got = request("run", path="app.vive", source=caller, files={"lib.vive": body}, entry="run")
        self.assertEqual(got["observation"]["result"], 11)
        pin = review(body)
        self.assertNotEqual(pin, review(body.replace("N=3", "N=9")))
        self.assertEqual(pin, review(body.replace("N=8", "N=9")))

    def test_a_helper_can_select_the_input_beside_its_protected_column(self):
        lib = """codes Rate_item = N=17
codes Rate_New = N=15
codes Rate_Fresh = N=16
fragment Get(place dst,syntax key,n:word=word({key}::N))
  dst = n
fragment Enter(place dst,syntax `item`=New)
  static for {`item`} in [Fresh]
    expand Get(dst,Rate_{item})
pub fragment Quote(place dst,syntax target=New)
  expand Enter(dst,{target})
"""
        app = "import lib (Quote)\npub fn run() -> dst:word\n  static for item in [target]\n"
        grant = request("api", path="lib.vive", source=lib)["fingerprint"]
        for arg, price in (("", 15), (",Fresh", 16), (",`item`", 17)):
            src = app + f"    expand Quote(dst{arg})"
            got = request("run", path="app.vive", source=src, entry="run", files={"lib.vive": lib})
            self.assertEqual(got["observation"]["result"], price)
            edited = request("api", path="lib.vive", source=lib.replace(f"N={price}", "N=78"))
            self.assertNotEqual(grant, edited["fingerprint"])

    def test_explicit_slot_keeps_its_supplier_at_a_helper_default(self):
        app = """import lib (Enter)
codes Old_A = Fee=11
pub fragment Quote(place dst,syntax price=Slot)
  expand Enter(dst,[(Old,A)],{price})
"""
        lib = """codes Fresh_A = Fee=27
fragment Get(place dst,syntax key,syntax tail,n:word=word({key}_{tail}::Fee))
  dst = n
pub fragment Enter(place dst,syntax list,syntax `item`=item)
  static for {item} in [Fresh]
    static for (`item`,tag) in list
      expand Get(dst,{`Slot`},tag)
"""
        def grant(app, lib):
            return request("api", path="app.vive", source=app, files={"lib.vive": lib})["fingerprint"]

        for arg, price in (("`Slot`", 27), ("{`Slot`}", 11)):
            src = f"import app (Quote)\npub fn run() -> dst:word\n  expand Quote(dst,{arg})"
            got = request("run", path="main.vive", source=src, files={"app.vive": app, "lib.vive": lib}, entry="run")
            self.assertEqual(got["observation"]["result"], price)
            self.assertNotEqual(grant(app, lib), grant(app.replace(f"Fee={price}", "Fee=78"),
                                                       lib.replace(f"Fee={price}", "Fee=78")))

    def test_two_operands_from_one_column_review_one_price_and_layout(self):
        reader = """codes Book_i_i = N=1
codes Book_j_j = N=2
codes Book_k_k = N=3
codes Quiet = N=4
type F_i_i = bytes<u8>
type F_j_j = bytes<u8>
type F_k_k = bytes<u16be>
type Idle = bytes<u16be>
pub fragment Read(place dst,place data,syntax a,syntax b)
  raw:bytes := data[..]
  dst = word(Book_{a}_{b}::N) +% raw.F_{a}_{b}[0]
"""
        owner = """import reader (Read)
pub fragment Use(place dst,place data,syntax T=i)
  static for T in [i,j]
    expand Read(dst,data,T,T)
"""
        app = """import lib (Use)
pub fn run():word
  dst := 0
  data:u8[2] := [1,2]
  static for {`T`} in [k]
    expand Use(dst,data,`T`)
  return dst
"""

        def observe(supplier):
            files = {"reader.vive": supplier, "lib.vive": owner}
            seen = request("run", path="app.vive", source=app, files=files, entry="run")
            api = request("api", path="lib.vive", source=owner, files={"reader.vive": supplier})
            return seen["observation"]["result"], api["fingerprint"]

        value, grant = observe(reader)
        self.assertEqual(value, 261)
        unused = reader.replace("N=4", "N=8").replace("Idle = bytes<u16be>", "Idle = bytes<u8>")
        self.assertEqual(observe(unused), (value, grant))
        for term, change, result in (
            ("N=3", "N=8", 266),
            ("F_k_k = bytes<u16be>", "F_k_k = bytes<u16le>", 516),
        ):
            got, price = observe(reader.replace(term, change))
            self.assertEqual(got, result)
            self.assertNotEqual(price, grant)

    def test_reissued_caller_column_repeats_the_same_catalog_piece(self):
        lib = """codes Book_n_Q_n = N=7
codes Book_w_Q_w = N=8
codes Book_w_Q_x = N=9
codes n = Extra=3
codes w = Extra=4
fragment Price(place dst,syntax a,syntax b,n:word=word(Book_{a}_{b}::N),extra:word=word({a}::Extra))
  dst = n +% extra
fragment Relay(place dst,syntax left,syntax right)
  expand Price(dst,{left},{right})
fragment Select(place dst,syntax S)
  static for T in [n]
    static for S in [p]
      expand Relay(dst,{T},Q_{T})
pub fragment Read(place dst,syntax x)
  expand Select(dst,x)
"""
        app = """import lib (Read)
codes w = Extra=1
pub fn run() -> dst:word
  static for {T} in [w]
    expand Read(dst,T)
"""
        copied = lib.replace("syntax b,n:", "syntax b=Q_{a},n:")
        copied = copied.replace(",syntax right", "").replace(",{right}", "").replace(",Q_{T}", "")
        for source, key in ((lib, "T"), (lib, "`T`"), (copied, "T")):
            owner = source.replace("T", key)
            body = app.replace("T", key)
            seen = request("run", path="app.vive", source=body, files={"lib.vive": owner}, entry="run")
            self.assertEqual(seen["observation"]["result"], 9)

            def review(text):
                return request("api", path="lib.vive", source=text)["fingerprint"]

            base = review(owner)
            self.assertNotEqual(base, review(owner.replace("N=8", "N=1")))
            self.assertEqual(base, review(owner.replace("N=9", "N=2").replace("Extra=4", "Extra=5")))

    def test_review_a_name_and_its_hole_supplied_from_the_same_column(self):
        provider = """codes Book_j = N=1
codes Book_q = N=2
fragment Price(place dst,syntax key,n:word=word(Book_{key}::N))
  dst = n
fragment Select(place dst,syntax S,syntax R,syntax {H}={R})
  static for S in [k]
    static for {T} in [j]
      static for {H} in [q]
        expand Price(dst,{T})
pub fragment Read(place dst,syntax x,syntax y)
  expand Select(dst,x,y)
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n"
        call = "  expand Read(dst,T,{T})"
        for price, body in ((1, call), (2, "  static for T in [k]\n  " + call)):
            seen = request("run", path="app.vive", source=app + body, files={"lib.vive": provider}, entry="run")
            self.assertEqual(seen["observation"]["result"], price)
            original = request("api", path="lib.vive", source=provider)["fingerprint"]
            edited = request("api", path="lib.vive", source=provider.replace(f"N={price}", "N=9"))
            self.assertNotEqual(original, edited["fingerprint"])

    def test_review_keeps_a_copied_column_beside_an_unused_hole(self):
        provider = """codes Cost_One = N=1
codes Cost_Spare = N=3
codes Cost_Fresh = N=5
fragment Give(place dst,syntax code,n:word=word({code}::N))
  dst = n
fragment Wrap(place dst,syntax price,syntax prior={price})
  static for {price} in [Fresh]
    expand Give(dst,Cost_{prior})
pub fragment Choose(place dst,syntax label=One)
  static for key in [label]
    static for {key} in [Fresh]
      expand Wrap(dst,key)
"""
        app = "import lib (Choose)\npub fn run() -> dst:word\n  expand Choose(dst,Spare)"

        def review(text):
            return request("api", path="lib.vive", source=text)["fingerprint"]

        fixed = provider.replace("[label]", "[One]")
        self.assertEqual(review(fixed), review(fixed.replace("N=5", "N=9")))
        peer = fixed.replace("syntax prior={price}", "syntax prior").replace("Wrap(dst,key)", "Wrap(dst,key,key)")
        for lib, active in ((fixed, 1), (peer, 1), (provider, 3)):
            changed = lib.replace(f"N={active}", "N=9")
            result = request("run", path="app.vive", source=app, files={"lib.vive": changed}, entry="run")
            self.assertEqual(result["observation"]["result"], 9)
            self.assertNotEqual(review(lib), review(changed))

    def test_equal_type_defaults_and_an_alias_have_distinct_bindings(self):
        source = """type Left = u16
type Right = u32
fragment Read(place dst,syntax key,l:word=sizeof<{key}>(),r:word=sizeof<key>())
  dst = 10 *% l +% r
fragment Pick(place dst,syntax a=Left,syntax b=Left)
  static for a in [Right]
    expand Read(dst,b)
pub fragment Quote(place dst)
  expand Pick(dst)
pub fn run() -> dst:word
  expand Quote(dst)
"""
        alias = source.replace("syntax b=Left", "syntax b=a")
        override = alias.replace("Pick(dst)", "Pick(dst,Left,Left)")
        for body, value, ty in ((source, 22, "Left"), (alias, 44, "Right"), (override, 22, "Left")):
            call = dict(path="main.vive", source=body)
            self.assertEqual(request("run", entry="run", **call)["observation"]["result"], value)
            self.assertEqual(set(request("api", **call)["aliases"]), {ty})

    def test_review_follows_the_spelling_of_a_default_at_supply(self):
        source = """codes Old = N=1
codes Fresh = N=2
codes Last = N=3
fragment Give(place dst,syntax code,n:word=word({code}::N))
  dst = n
fragment Read(place dst,syntax base,syntax price=base,syntax prior=%s)
  static for price in [Fresh]
    static for base in [Last]
      expand Give(dst,%s)
pub fragment Quote(place dst)
  expand Read(dst,Old)
pub fn run() -> dst:word
  expand Quote(dst)
"""
        for copy, arg, active in (("price", "{prior}", 2), ("{price}", "prior", 1)):
            text = source % (copy, arg)
            before = request("api", path="main.vive", source=text)["fingerprint"]
            self.assertEqual(request("run", path="main.vive", source=text, entry="run")["observation"]["result"], active)
            for n in (1, 2, 3):
                edited = request("api", path="main.vive", source=text.replace(f"N={n}", "N=7"))
                self.assertEqual(edited["fingerprint"] != before, n == active)

    def test_public_rows_preserve_distinct_worker_and_byte_selections(self):
        owner = """type Small_A = u8
type Small_B = u16
type Lane_A = bytes<u16be>
type Lane_B = bytes<u16le>
interface Pick<T>
  fn get(self:&Self,x:T):T
fragment Put(place dst, place buf, syntax tag, syntax rows) local f
  static for {tag} in rows
    using f:Pick<Small_{tag}> := fn => x -% 1
    buf.Lane_{tag}[@0] = 513
    dst = word(f.get(0)?)
pub fragment Build(place dst, place buf, syntax names)
  expand Put(dst,buf,A,names)
"""
        client = """import owner (Build)
pub fn run(edit buf:mutbytes) -> dst:word
  expand Build(dst,buf,[B])
"""

        def observe(source, result, data):
            fields = dict(path="entry.vive", files={"owner.vive": source})
            call = request("run", source=client, entry="run", inputs=["hex:ffff"], **fields)["observation"]
            self.assertEqual((call["result"], call["mutableBytes"]), (result, [data]))
            return request("api", source="pub import owner (Build)", **fields)["fingerprint"]

        quoted = owner.replace("syntax tag", "syntax `tag`").replace("for {tag}", "for tag")
        marked = owner.replace("syntax tag", "syntax {`tag`}").replace("for {tag}", "for `tag`")
        nested = owner.replace("\n    ", "\n      ").replace(
            "for {tag} in rows", "for tag in [A]\n    static for tag in rows")
        for source in (owner, quoted, marked, nested):
            pin = observe(source, 65535, [1, 2])
            self.assertNotEqual(pin, observe(source.replace("Small_B = u16", "Small_B = u8"), 255, [1, 2]))
            self.assertNotEqual(pin, observe(source.replace("u16le", "u16be"), 65535, [2, 1]))

        fixed = quoted.replace("for tag", "for `tag`")
        changed = fixed.replace("Small_B = u16", "Small_B = u8").replace("u16le", "u16be")
        self.assertEqual(observe(fixed, 255, [2, 1]), observe(changed, 255, [2, 1]))

    def test_a_computed_worker_and_byte_field_keep_their_own_prefixes(self):
        helper = """codes Offset = Tag=1
type Name2 = bytes<u16le>
type Name3 = bytes<u16be>
interface Pick<T>
  fn get(self:&Self,x:T):T
pub fragment Bind(place dst,place buf,syntax Name,syntax n) local f
  using f:Pick<Name{(n+Offset::Tag)}> := fn => x -% 1
  buf.Name{(n+Offset::Tag)}[@0] = 513
  dst = word(f.get(0)?)
"""
        owner = """import step (Bind)
codes Offset = Tag=2
type Count2 = u16
type Count3 = u8
pub fragment Build(place dst,place buf)
  expand Bind(dst,buf,Count,1)
"""
        client = """import lib (Build)
pub fn probe(edit buf:mutbytes) -> dst:word
  expand Build(dst,buf)
"""

        def observe(step, lib, value, data):
            files = {"step.vive": step, "lib.vive": lib}
            result = request("run", path="main.vive", files=files, source=client, entry="probe",
                             inputs=["hex:ffff"])["observation"]
            self.assertEqual((result["result"], result["mutableBytes"]), (value, [data]))
            return request("api", path="lib.vive", files=files)["fingerprint"]

        projected = helper.replace("  buf.Name{(n+", "  static for row in [n]\n    buf.Name{(row+")
        plain = helper.replace("{(n+Offset::Tag)}", "{n}")
        fixed = owner.replace("Count,1", "Count,2")
        loop = plain.replace("  using f:Pick<Name{n}>", "  static for k in [2]\n    using f:Pick<Name{k}>")
        loop = loop.replace("  buf.", "    buf.").replace("  dst =", "    dst =")
        quoted = loop.replace("syntax Name,", "syntax `Name`,").replace("Pick<Name{k}>", "Pick<`Name`{k}>")
        counted = loop.replace("k in [2]", "k in [n]").replace("{k}", "{(k+1)}").replace("{n}", "{(k+1)}")
        marked = counted.replace("k in [n]", "k in [{n}]")
        pairs = ((helper, owner), (projected, owner), (counted, owner), (marked, owner),
                 (plain, fixed), (loop, fixed), (quoted, fixed))
        for step, source in pairs:
            pin = observe(step, source, 65535, [1, 2])
            self.assertNotEqual(pin, observe(step, source.replace("u16", "u8"), 255, [1, 2]))
            self.assertNotEqual(pin, observe(step.replace("u16le", "u16be"), source, 65535, [2, 1]))
            idle = step.replace("u16be", "u16le")
            self.assertEqual(pin, observe(idle, source.replace("u8", "u16"), 65535, [1, 2]))

        selected = helper.replace("syntax n)", "syntax n,syntax group)").replace("Offset::Tag", "group::Tag")
        supplied = owner.replace("Count,1)", "Count,1,Offset)")
        pin = observe(selected, supplied, 255, [2, 1])
        self.assertNotEqual(pin, observe(selected, supplied.replace("u8", "u16"), 65535, [2, 1]))
        self.assertNotEqual(pin, observe(selected.replace("u16be", "u16le"), supplied, 255, [1, 2]))
        self.assertNotEqual(pin, observe(selected, supplied.replace("Tag=2", "Tag=1"), 65535, [1, 2]))
        self.assertEqual(pin, observe(selected.replace("u16le", "u16be"), supplied, 255, [2, 1]))
        self.assertEqual(pin, observe(selected, supplied.replace("u16", "u8"), 255, [2, 1]))
        self.assertEqual(pin, observe(selected.replace("Tag=1", "Tag=2"), supplied, 255, [2, 1]))

    def test_equal_catalog_prices_from_different_helpers_are_reviewed_separately(self):
        def supplier(name, fee):
            return f"""codes Price = Fee={fee}
pub fragment {name}(place dst,syntax book=Price,amount:word=word({{book}}::Fee))
  dst = dst +% amount
"""

        orders = """import a (First)
import b (Second)
import c (Third)
fragment Apply(place dst,syntax tag)
  expand tag(dst)
pub fragment Total(place dst)
  dst = 0
  expand Apply(dst,First)
  expand Apply(dst,Second)
  expand Apply(dst,Third)
pub fragment Pick(place dst,static flag=1)
  static if flag == 1
    expand First(dst)
  static else
    expand Second(dst)
"""
        client = 'import orders (Total)\npub fn probe() -> dst:word\n  expand Total(dst)'

        def observe(fee):
            files = {'a.vive': supplier('First', 11), 'b.vive': supplier('Second', fee),
                     'c.vive': supplier('Third', 23), 'orders.vive': orders}
            run = request('run', path='main.vive', source=client, files=files, entry='probe')
            self.assertEqual(run['observation']['result'], 34 + fee)
            view = request('api', path='orders.vive', files=files)
            rows = view['templates']['Total']['expansions']
            arms = view['templates']['Pick']['selections']

            def price(entry):
                return entry['expansions'][0]['constants']['Price::Fee']

            self.assertEqual([price(arm) for arm in arms], [11, fee])
            return [price(row) for row in rows]

        self.assertEqual(observe(11), [11, 11, 23])
        self.assertEqual(observe(23), [11, 23, 23])

    def test_a_column_and_a_literal_can_read_different_prices_with_the_same_name(self):
        step = """codes Offset = Tag=1
interface Pick<T>
  fn get(self:&Self,x:T):T
pub fragment Read(place dst, syntax Prefix, syntax count) local f
  static for n in [count]
    using f:Pick<Prefix{(n+Offset::Tag)}> := fn => x -% 1
    dst = word(f.get(0)?)
"""
        owner = """import step (Read)
codes Offset = Tag=2 Spare=7
type Count2 = u8
type Count3 = u16
pub fragment Build(place dst)
  expand Read(dst,Count,1)
  expand Read(dst,Count,2)
  expand Read(dst,Count,Offset::Tag)
"""
        client = "import owner (Build)\npub fn probe():word\n  dst:word := 0\n  expand Build(dst)\n  return dst\n"

        def observe(source, expected):
            files = {"step.vive": step, "owner.vive": source}
            result = request("run", path="main.vive", files=files, source=client, entry="probe", inputs=[])
            self.assertEqual(result["observation"]["result"], expected)
            return request("api", path="owner.vive", files=files)["fingerprint"]

        pin = observe(owner, 65535)
        self.assertEqual(pin, observe(owner.replace("Spare=7", "Spare=8"), 65535))
        self.assertNotEqual(pin, observe(owner.replace("Tag=2", "Tag=1"), 255))

    def test_a_code_amount_still_matters_after_both_formats_are_selected(self):
        source = """codes Amount = Tag=1 Spare=5
type Wire2 = bytes<u16le>
type Wire3 = bytes<u16be>
fragment Write(place dst, syntax n)
  dst.Wire{(n+1)}[@0] = 513
pub fragment Put(place dst, syntax first=1)
  expand Write(dst,first)
  expand Write(dst,2)
  expand Write(dst,Amount::Tag)
pub fn probe(edit dst:mutbytes):word
  expand Put(dst)
  return 0
"""

        def observe(lib, data):
            call = request("run", path="main.vive", source=lib, entry="probe", inputs=["hex:ffff"])
            self.assertEqual(call["observation"]["mutableBytes"], [data])
            return request("api", path="main.vive", source=lib)["fingerprint"]

        fixed = source.replace(", syntax first=1", "").replace("Write(dst,first)", "Write(dst,1)")
        column = fixed.replace("syntax n)", "syntax {n})").replace(
            "  dst.Wire{(n+", "  static for n in [{n}]\n    dst.Wire{(`n`+")
        for lib in (source, fixed, column):
            pin = observe(lib, [1, 2])
            self.assertEqual(pin, observe(lib.replace("Spare=5", "Spare=6"), [1, 2]))
            self.assertNotEqual(pin, observe(lib.replace("Tag=1", "Tag=2"), [2, 1]))

    def test_review_follows_a_bare_default_into_a_byte_selector(self):
        source = """type Old = bytes<u16be>
type Fresh = bytes<u16le>
fragment Write(place src,syntax mode,syntax saved=mode,syntax prior=saved)
  static for mode in [Fresh]
    src.{prior}[0] = 513
pub fragment Put(place src)
  expand Write(src,Old)
pub fn run(edit src:mutbytes):word
  expand Put(src)
  return 0
"""
        def observe(text, data):
            call = request("run", path="main.vive", source=text, entry="run", inputs=["hex:" + "ff" * len(data)])
            self.assertEqual(call["observation"]["mutableBytes"], [data])
            return request("api", path="main.vive", source=text)["fingerprint"]

        joined = source.replace("type ", "type Lane_").replace("src.{prior}", "src.Lane_{prior}")
        marked = joined.replace("syntax prior=saved", "syntax {prior}=saved")
        marked = marked.replace("    src.", "    static for prior in [Old]\n      src.")
        quoted = joined.replace("mode", "`mode`").replace("syntax prior=", "syntax `prior`=")
        for body in (source, joined, marked, quoted):
            pin = observe(body, [1, 2])
            self.assertNotEqual(pin, observe(body.replace("u16le", "u16be"), [2, 1]))
            self.assertEqual(pin, observe(body.replace("u16be", "u16le"), [1, 2]))

        exported = joined.replace("fragment Write", "pub fragment Write")
        exported = exported.replace("expand Put(src)", "expand Write(src, Fresh, Fresh, Old)")
        self.assertNotEqual(observe(exported, [2, 1]), observe(exported.replace("u16be", "u16le"), [1, 2]))
        dual = joined.replace("  static for mode", "  static for {mode} in [Old]\n    static for mode")
        dual = dual.replace("    src.Lane_{prior}", "      src.Lane_{mode}")
        pin = observe(dual, [2, 1])
        self.assertNotEqual(pin, observe(dual.replace("u16be", "u16le"), [1, 2]))
        self.assertEqual(pin, observe(dual.replace("u16le", "u16be"), [2, 1]))

        pair = joined.replace("prior=saved)", "prior=saved, syntax old=Lane_{mode})")
        pair = pair.replace("[Fresh]", "[Fresh,Fresh]").replace(" = 513", " = 513\n    src.{old}[@2] = 513")
        pin = observe(pair, [1, 2, 2, 1])
        self.assertNotEqual(pin, observe(pair.replace("u16be", "u16le"), [1, 2, 1, 2]))
        self.assertNotEqual(pin, observe(pair.replace("u16le", "u16be"), [2, 1, 2, 1]))

    def test_layout_defaults_keep_the_scope_of_forwarded_types(self):
        files = {'reads.vive': """type Lane = u32
type Limit = u8
fragment Size(place dst, syntax Expr, n:word=(Expr + Limit.bit_width))
  dst = n
pub fragment Select(place dst, syntax T, syntax Shape=array)
  expand Size(dst,(sizeof<Shape<T,1+1>>()))
"""}
        source = """import reads (Select)
type Lane = u8
pub fragment Build(place dst)
  expand Select(dst,Lane)
"""
        fields = dict(path='app.vive', files=files)
        api = request('api', source=source, **fields)
        client = source + 'pub fn run() -> dst:word\n  expand Build(dst)'
        self.assertEqual(request('run', source=client, entry='run', **fields)['observation']['result'], 10)
        self.assertEqual(set(api['aliases']), {'Lane', 'reads.Limit'})
        files['reads.vive'] = files['reads.vive'].replace('Limit = u8', 'Limit = u16')
        self.assertNotEqual(request('api', source=source, **fields)['fingerprint'], api['fingerprint'])
        files['reads.vive'] = files['reads.vive'].replace('(sizeof<Shape<T,1+1>>()))', '(sizeof<Shape<T,1+1>>()),7)')
        overridden = request('api', source=source, **fields)
        self.assertNotIn('reads.Limit', overridden.get('aliases', {}))
        self.assertNotIn('Lane', overridden.get('aliases', {}))

    def test_caller_can_choose_an_intrinsic_even_with_a_qualified_default(self):
        ops = 'pub fn sizeof<V>():word => 17\npub fn inspect<V>():word => sizeof<V>()'
        fields = dict(path='app.vive', files={'ops.vive': ops})
        source = """import ops
type Lane = u8
type Hidden = u8
type Number = u16
fragment Size(place dst,syntax key,syntax part,syntax fixed,
              n:word=key<Lane>()?,m:word=Number.bit_{part},z:word=fixed<Hidden>()?)
  dst = n + m + z
pub fragment Read(place dst,syntax names,syntax op=ops.sizeof,syntax name=sizeof)
  static for part in names
    expand Size(dst,op,part,ops.{name})
"""
        api = request('api', source=source, **fields)
        self.assertEqual(set(api['aliases']), {'Lane', 'Number', 'Hidden'})
        for args, result in [('dst,[width]', 50), ('dst,[width],sizeof', 34)]:
            client = source + f'pub fn run() -> dst:word\n  expand Read({args})'
            self.assertEqual(request('run', source=client, entry='run', **fields)['observation']['result'], result)
        call = 'pub fn run() -> dst:word\n  expand Read(dst,[width],sizeof,inspect)'
        for kind, result in [('u8', 18), ('u32', 21)]:
            client = source.replace('Hidden = u8', 'Hidden = ' + kind) + call
            self.assertEqual(request('run', source=client, entry='run', **fields)['observation']['result'], result)

    def test_a_type_prefix_keeps_the_imported_spelling_of_each_match(self):
        files = {'widths.vive': 'pub type A = u8\npub type B = u32'}
        reports = []
        for first, last, expected in [('K_L', 'K_R', 32), ('K_R', 'K_S', 8)]:
            source = f'import widths (A as {first}, B as {last}, A as Spare)\n' + """pub fragment Read(place dst, syntax key)
  dst = K_{key}.bit_width
pub fn run() -> dst:word
  expand Read(dst,R)
"""
            fields = dict(path='app.vive', source=source, files=files)
            self.assertEqual(request('run', entry='run', **fields)['observation']['result'], expected)
            row = request('api', **fields)['templates']['Read']
            self.assertEqual(row['matchedImports'], [[first, 'widths.A'], [last, 'widths.B']])
            reports.append(row['references'])
            nested = source.replace('pub fragment Read(place dst, syntax key)\n  dst =', """pub fragment Read(syntax dst, syntax key)
  expand Select({dst},{key})
fragment Select(syntax dst, syntax key)
  {dst} =""")
            call = request('api', source=nested, path='app.vive', files=files)['templates']['Read']
            self.assertEqual(call['matchedImports'], row['matchedImports'])
            fixed = source.replace('  dst =', '  static for key in [R]\n    dst =')
            aliases = request('api', source=fixed, path='app.vive', files=files)['aliases']
            self.assertEqual(set(aliases), {'widths.A' if first == 'K_R' else 'widths.B'})
        self.assertEqual(reports[0], reports[1])

    def test_a_list_column_and_its_copy_select_the_same_component(self):
        source = """type Lane_A_A = u8
type Lane_B_B = u32
type Lane_B_A = u16
fragment Read(place dst, syntax key)
  dst = key.bit_width
fragment Write(place dst, syntax value)
  dst = value
fragment Ignore(place dst, syntax value)
  dst = 3
fragment Pass(place dst, syntax value, syntax enabled=true)
  static chosen := enabled
  static if chosen
    expand Write(dst,(value +% 0))
  static else
    dst = 3
fragment Each(place dst, syntax rows, syntax tag, syntax prior=tag)
  static for (tag,_) in rows
    READ
pub fragment Width(place dst, syntax choices)
  expand Each(dst,choices,A)
pub fn run() -> dst:word
  expand Width(dst,[(B,N)])
"""
        key = 'Lane_{tag}_{prior}'
        for default in ['', '=[]', '=[(A,N)]']:
            body = source.replace('syntax choices', 'syntax choices' + default)
            for read, width in [(f'dst = {key}.bit_width', 32), (f'expand Read(dst,{key})', 32),
                                (f'expand Pass(dst,{key}.bit_width)', 32),
                                (f'expand Pass(dst,{key}.bit_width,false)', 3),
                                (f'expand Ignore(dst,\n      {key}.bit_width)', 3)]:
                with self.subTest(default=default, read=read):
                    fields = dict(path='app.vive', source=body.replace('READ', read))
                    self.assertEqual(request('run', entry='run', **fields)['observation']['result'], width)
                    aliases = {'Lane_A_A', 'Lane_B_B'} if width == 32 else set()
                    self.assertEqual(set(request('api', **fields).get('aliases', {})), aliases)

        fixed = source.replace('  expand Each(dst,choices,A)', '  dst = 0\n  expand Each(dst,[],A)')
        for read in [f'dst = {key}.bit_width', f'expand Read(dst,{key})']:
            fields = dict(path='app.vive', source=fixed.replace('READ', read))
            self.assertEqual(request('run', entry='run', **fields)['observation']['result'], 0)
            self.assertFalse(request('api', **fields).get('aliases'))

    def test_a_relay_offers_the_completed_name_to_a_callers_helper(self):
        owner = """type Lane_A_A = u8
type Lane_B_A = u16
type Lane_B_B = u32
fragment Relay(place dst, syntax key, syntax send)
  expand send(dst,key)
fragment Each(place dst, syntax tag, syntax rows, syntax send, syntax prior=tag)
  static for (tag,_) in rows
    expand Relay(dst,Lane_{tag}_{prior},send)
pub fragment Build(place dst, syntax target, syntax choices=[])
  expand Each(dst,A,choices,target)
"""
        caller = """import owner (Build)
fragment Save(place dst, syntax value)
  dst = value.bit_width
pub fn run() -> dst:word
  expand Build(dst,Save,[(B,N)])
"""
        fields = dict(path='app.vive', files={'owner.vive': owner})
        self.assertEqual(request('run', source=caller, entry='run', **fields)['observation']['result'], 32)
        pin = request('api', source='pub import owner (Build)\n', **fields)
        self.assertEqual(set(pin.get('aliases', {})), {'owner.Lane_A_A', 'owner.Lane_B_B'})

        read = caller.replace('value.bit_width', 'value')
        for expression, result in (('(sizeof<Lane_{tag}_{prior}>() +% Known.bit_width)', 12),
                                   ('Lane_{tag}_{prior}.bit_width+%Known.bit_width', 40)):
            fields['files']['owner.vive'] = ('type Known = u8\n' + owner).replace(
                'Lane_{tag}_{prior},send', expression + ',send')
            self.assertEqual(request('run', source=read, entry='run', **fields)['observation']['result'], result)
            pin = request('api', source='pub import owner (Build)\n', **fields)
            self.assertEqual(set(pin.get('aliases', {})), {'owner.Lane_A_A', 'owner.Lane_B_B', 'owner.Known'})

        # The relay can also receive both operands in one syntax value.
        for target in ("target", "Store"):
            provider = owner.replace("send(dst,key)", "send key").replace(
                "Relay(dst,Lane_{tag}_{prior},send)", "Relay(dst,(dst,Lane_{tag}_{prior}),send)"
            ).replace("Each(dst,A,choices,target)", f"Each(dst,A,choices,{target})")
            if target == "Store":
                provider = "fragment Store(place dst, syntax value)\n  dst = value.bit_width\n" + provider
            fields["files"]["owner.vive"] = provider
            self.assertEqual(request("run", source=caller, entry="run", **fields)["observation"]["result"], 32)
            pin = request("api", source="pub import owner (Build)\n", **fields)
            self.assertEqual(set(pin.get("aliases", {})), {"owner.Lane_A_A", "owner.Lane_B_B"})

    def test_a_property_before_the_local_place_keeps_its_type(self):
        source = """type Local_A = u32
type Local_B = u64
type Other_B = u16
record State bit_width:word derive copy forget
fragment Write(place dst, syntax value)
  dst = value
pub fragment Read(place dst, syntax choices)
  static for k in choices
    READ
    Local_{k} := State(3)
    dst +%= Local_{k}.bit_width
pub fn run() -> dst:word
  expand Read(dst,[A])
"""
        fixed = source.replace(', syntax choices', '').replace('in choices', 'in [A]').replace('dst,[A]', 'dst')
        leading = fixed.replace('for k in [A]', 'for (stem,k) in [(Local,A)]')
        for body, key, names in [(fixed, 'Local_{k}', {'Local_A'}), (leading, '{stem}_{k}', {'Local_A'}),
                                 (source, 'Local_{k}', {'Local_A', 'Local_B'})]:
            for read in ['dst = Local_{k}.bit_width', 'expand Write(dst,Local_{k}.bit_width)',
                         'expand Write(dst,(sizeof<Local_{k}>() *% 8))', 'dst = 0']:
                fields = dict(path='app.vive', source=body.replace('READ', read).replace('Local_{k}', key))
                self.assertEqual(request('run', entry='run', **fields)['observation']['result'],
                                 3 if read == 'dst = 0' else 35)
                self.assertEqual(set(request('api', **fields).get('aliases', {})),
                                 set() if read == 'dst = 0' else names)

        branch = source.split('pub fragment Read')[0] + """pub fragment Read(place dst,flag:bool,syntax stem=Local,syntax k=B)
  if flag
    {stem}_{k} := State(3)
    dst = {stem}_{k}.bit_width
  else
    dst = {stem}_{k}.bit_width
pub fn run() -> dst:word
  expand Read(dst,false)
"""
        fields = dict(path='app.vive', source=branch)
        self.assertEqual(request('run', entry='run', **fields)['observation']['result'], 64)
        self.assertIn('Local_B', request('api', **fields).get('aliases', {}))

    def test_an_unclaimed_guard_hole_can_select_an_earlier_column(self):
        source = """type Lane_B = u32
fragment Read(place dst, syntax width, syntax `enabled`)
  static for enabled in [true,false]
    static if PROBE
      dst +%= width
pub fragment Build(place dst, syntax choices)
  static for k in choices
    expand Read(dst,Lane_{k}.bit_width,false)
pub fn run() -> dst:word
  dst = 0
  expand Build(dst,[B])
"""
        nested = source.replace(', syntax `enabled`', '').replace('.bit_width,false)', '.bit_width)')
        nested = nested.replace('  static for enabled in [true,false]\n    static if PROBE\n      dst',
                                '  static for enabled in [false]\n    static for {`enabled`} in [true,false]\n'
                                '      static if PROBE\n        dst')
        for body, probe, width in [(source, '{enabled}', 32), (source, '{`enabled`}', 0),
                                   (nested, '{`enabled`}', 32)]:
            fields = dict(path='app.vive', source=body.replace('PROBE', probe))
            self.assertEqual(request('run', entry='run', **fields)['observation']['result'], width)
            self.assertEqual(set(request('api', **fields).get('aliases', {})), {'Lane_B'} if width else set())

        # A dormant use keeps the callee's input mode but none of its values.
        skipped = ('fragment Save(place dst, n:word)\n  dst = n\n' +
                   source.replace('PROBE', '{`enabled`}').replace('dst +%= width', 'expand Save(dst,width)'))
        before = request('api', path='app.vive', source=skipped)
        after = request('api', path='app.vive', source=skipped.replace('n:word)', 'syntax n)'))
        self.assertNotEqual(before['templates'], after['templates'])
        self.assertFalse(before.get('aliases') or after.get('aliases'))

    def test_a_default_rows_fixed_suffix_belongs_to_its_leading_supplier(self):
        source = """type A_M = u8
type A_N = u16
fragment Read(place dst, syntax value)
  dst = value
pub fragment Build(place dst, syntax a=A, syntax b=M, syntax rows=[ROW])
  static for (left,right) in rows
    expand Read(dst,{left}_{right}.bit_width)
"""
        caller = """import owner (Build)
type A_N = u64
pub fn run() -> dst:word
  expand Build(dst,ARGS)
"""
        for row, args, width, aliases in [
            ('(a,M)', '..,[(A,N)]', 64, {'owner.A_M'}),
            ('(A,b)', 'A,N', 16, {'owner.A_M', 'owner.A_N'}),
        ]:
            fields = dict(path='app.vive', files={'owner.vive': source.replace('ROW', row)})
            run = request('run', source=caller.replace('ARGS', args), entry='run', **fields)
            self.assertEqual(run['observation']['result'], width)
            pin = request('api', source='pub import owner (Build)\n', **fields)
            self.assertEqual(set(pin.get('aliases', {})), aliases)

    def test_computed_width_in_a_default_follows_the_actual_amount(self):
        files = {'types.vive': "pub type A = u8\npub type B = u16\npub type C = u32\n"}
        source = """import types (A as W_3, B as W_4, C as W_spare)
fragment Width(place dst,syntax stem,static idx=1,n:word=stem{(idx)}.bit_width)
  dst = n
pub fragment Read(place dst,syntax ord=3)
  expand Width(dst,W_,ord)
pub fn main():word
  let x y:word
  expand Read(x)
  expand Read(y,4)
  return x +% y
"""
        fields = dict(path='app.vive', source=source, files=files)
        self.assertEqual(request('run', entry='main', **fields)['observation']['result'], 24)
        read = request('api', **fields)['templates']['Read']
        self.assertEqual(dict(read['matchedImports']), {'W_3': 'types.A', 'W_4': 'types.B'})
        fields['source'] = source.replace('W_,ord', 'W_,0x3')
        self.assertEqual(request('run', entry='main', **fields)['observation']['result'], 16)
        self.assertEqual(request('api', **fields)['templates']['Read']['references'], ['types.A'])

    def test_guarded_ordinal_keeps_only_the_issued_catalog(self):
        source = """codes Book = Paid=1 Spare=2
codes Extra = Paid=1 Spare=2
codes Fee = N=3
codes Tax = N=7
type Paid = u8
type Spare = u16
fragment Read(place dst,static tag,v:word)
  dst = sizeof<{tag}>()+v
pub fragment Width(place dst)
  static for (book,j,fees) in [(Book,1,Fee),(Extra,2,Tax)]
    static if j == 1
      expand Read(dst,nameof(book,j),word({fees}::N))
"""
        variable = source.replace("Width(place dst)", "Width(place dst,syntax fee=Tax)")
        variable = variable.replace("(Extra,2,Tax)", "(Extra,2,fee)")
        for text in (source, variable):
            api = request("api", path="lib.vive", source=text)
            dormant = text.replace("Extra = Paid=1 Spare=2", "Extra = Paid=2 Spare=1")
            self.assertEqual(request("api", path="lib.vive", source=dormant), api)
            active = text.replace("Book = Paid=1 Spare=2", "Book = Paid=2 Spare=1")
            self.assertNotEqual(request("api", path="lib.vive", source=active), api)

    def test_relayed_label_selects_the_capturing_modules_catalog(self):
        source = """import mid (Step)
pub fragment Width(place dst,syntax choice)
  expand Step(dst,choice)
"""
        mid = """import reader (Read)
codes Low_Cost = Paid=1 Spare=2
pub fragment Step(place dst,static key)
  expand Read(dst,key)
"""
        reader = """codes Low_Cost = Paid=2 Spare=1
type Paid = u8
type Spare = u16
pub fragment Read(place dst,syntax tag,syntax cells=[tag])
  static for cell in cells
    static selected := nameof({cell}_Cost,1)
    dst = sizeof<{selected}>()
"""
        files = {"mid.vive": mid, "reader.vive": reader}
        query = dict(path="lib.vive", source=source, files=files)
        client = """import lib (Width)
codes Keys = Low=1
pub fn run() -> dst:word
  expand Width(dst,nameof(Keys,1))
"""

        def width():
            return request("run", entry="run", path="app.vive", source=client,
                           files={"lib.vive": source, **files})["observation"]["result"]

        self.assertEqual(width(), 1)
        api = request("api", **query)
        files["reader.vive"] = reader.replace("Paid=2 Spare=1", "Paid=1 Spare=2")
        self.assertEqual(request("api", **query), api)
        files["mid.vive"] = mid.replace("Paid=1 Spare=2", "Paid=2 Spare=1")
        self.assertEqual(width(), 2)
        self.assertNotEqual(request("api", **query), api)

        fixed = source.replace(",syntax choice", "").replace(",choice)", ",nameof(Keys,1))")
        fixed = fixed.replace("pub fragment", "codes Keys = Low=1\ncodes Low_Cost = Paid=1 Spare=2\npub fragment")
        query["source"] = fixed
        api = request("api", **query)
        query["source"] = fixed.replace("Paid=1 Spare=2", "Paid=2 Spare=1")
        self.assertEqual(request("api", **query), api)

    def test_exchanging_enabled_ordinals_changes_the_ordered_effects(self):
        source = """codes Book = Paid=1 Spare=2
codes Extra = Paid=1 Spare=2
codes Fee = N=3
codes Tax = N=7
codes Price = Paid=11 Spare=12
fragment Read(place dst,static tag,v:word)
  dst[0] = word(dst[0])+%1
  dst[word(dst[0])] = word(Price::{tag}) + v
pub fragment Write(place dst)
  static for (book,j,fees) in [(Book,1,Fee),(Extra,2,Tax)]
    expand Read(dst,nameof(book,j),word({fees}::N))
"""
        def sample(provider):
            caller = "pub fn run(edit b:mutbytes)\n  expand Write(b)\n"
            result = request("run", path="lib.vive", source=provider + caller,
                             entry="run", inputs=["hex:000000"])
            return result["observation"]["mutableBytes"][0], request("api", path="lib.vive", source=provider)

        before, first = sample(source)
        after, second = sample(source.replace("Paid=1 Spare=2", "Paid=2 Spare=1"))
        self.assertEqual((before, after), ([2, 14, 19], [2, 15, 18]))
        self.assertNotEqual(first, second)

    def test_static_label_and_its_selected_type_bind_in_different_files(self):
        source = """import "reader.vive" (Read)
codes Names = Book=1
codes Book = Spare=1 Paid=2
type Paid = u8
pub fragment Width(place dst)
  expand Read(dst,nameof(Names,1))
pub fn run() -> dst:word
  expand Width(dst)
"""
        reader = """codes Book = Paid=1 Spare=2
type Paid = u16
type Spare = u32
pub fragment Read(place dst,static catalog,static tag=nameof({catalog},1))
  dst = sizeof<{tag}>()
"""
        call = dict(path="lib.vive", source=source, files={"reader.vive": reader})
        self.assertEqual(request("run", entry="run", **call)["observation"]["result"], 2)
        approval = request("api", **call)
        self.assertEqual(set(approval["aliases"]), {"reader.Paid"})
        call["source"] = source.replace("Spare=1 Paid=2", "Spare=2 Paid=1")
        self.assertEqual(request("api", **call), approval)

    def test_copied_catalog_labels_select_only_their_layouts(self):
        lib = """codes Names = Paid=1 Spare=7
type Item_Paid = u8
type Item_Spare = u16
type Item_Other = u32
fragment Read(place dst,static id)
  static name := nameof(Names,id)
  static for (tag,k) in [(name,0)]
    dst = sizeof<Item_{tag}>()
pub fragment Width(place dst,static id=1)
  expand Read(dst,id)
"""
        app = """import lib (Width)
pub fn probe():word
  let a b:word
  expand Width(a)
  expand Width(b,7)
  return a +% b
"""
        run = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="probe")
        self.assertEqual(run["observation"]["result"], 3)
        report = request("api", path="lib.vive", source=lib)
        self.assertEqual(set(report["aliases"]), {"Item_Paid", "Item_Spare"})

        # A quoted cell can shadow the name without copying its value.
        shadow = lib.replace("Item_Other", "Item_name").replace("tag", "name")
        shadow = shadow.replace("[(name,0)]", "[(`name`,0)]")
        run = request("run", path="app.vive", source=app, files={"lib.vive": shadow}, entry="probe")
        self.assertEqual(run["observation"]["result"], 8)
        self.assertEqual(set(request("api", path="lib.vive", source=shadow)["aliases"]), {"Item_name"})

        pair = lib.replace("type Item_Paid", "codes Tax = A=1 B=7\ntype Item_Paid_A")
        pair = pair.replace("Item_Spare", "Item_Spare_B").replace("Item_Other", "Item_Paid_B")
        pair = pair.replace("static for (tag,k) in [(name,0)]",
                            "static rate := nameof(Tax,id)\n  static for (name,rate) in [(name,rate)]")
        pair = pair.replace("Item_{tag}", "Item_{name}_{rate}")
        run = request("run", path="app.vive", source=app, files={"lib.vive": pair}, entry="probe")
        self.assertEqual(run["observation"]["result"], 3)
        self.assertEqual(set(request("api", path="lib.vive", source=pair)["aliases"]),
                         {"Item_Paid_A", "Item_Spare_B"})

    def test_a_catalog_label_selects_both_a_price_and_a_mask(self):
        lib = """codes Names = Paid=1 Spare=7
codes Paid_Cost = Tax=11
codes Spare_Cost = Tax=13
codes Flags = Paid=4 Spare=5
fragment Read(place dst,static id)
  dst = 0
  static name := nameof(Names,id)
  static for (tag,k) in [(name,0)]
    static if id != 7
      dst = {tag}_Cost::Tax +% maskof(Flags,{tag})
pub fragment Width(place dst,static id=1)
  expand Read(dst,id)
"""
        app = """import lib (Width)
pub fn probe():word
  let a b:word
  expand Width(a)
  expand Width(b,7)
  return a +% b
"""
        base = request("api", path="lib.vive", source=lib)["fingerprint"]
        for old, new, total in (("Tax=11", "Tax=12", 28), ("Paid=4", "Paid=3", 19),
                                ("Tax=13", "Tax=12", 27), ("Spare=5", "Spare=3", 27)):
            changed = lib.replace(old, new)
            run = request("run", path="app.vive", source=app, files={"lib.vive": changed}, entry="probe")
            self.assertEqual(run["observation"]["result"], total)
            report = request("api", path="lib.vive", source=changed)
            self.assertEqual(report["fingerprint"] != base, total != 27)

    def test_a_replacement_catalog_can_select_a_price_in_the_capturing_file(self):
        lib = """codes Names = Paid=1
codes Paid_Cost = Tax=11
codes Free_Cost = Tax=13
codes tag_Cost = Tax=17
pub fragment Price(place dst,static id=1,syntax book=Names)
  static tag := nameof(book,id)
  dst = {tag}_Cost::Tax
"""
        app = """import lib (Price)
codes Buyer = Free=7
codes Free_Cost = Tax=19
pub fn probe() -> dst:word
  expand Price(dst,7,Buyer)
"""
        shadow = lib.replace("  dst =", "  static for (tag,k) in [(`tag`,0)]\n    dst =")
        for source, total in ((lib, 23), (shadow, 17)):
            changed = source.replace("Tax=13", "Tax=23")
            run = request("run", path="app.vive", source=app, files={"lib.vive": changed}, entry="probe")
            self.assertEqual(run["observation"]["result"], total)
            before = request("api", path="lib.vive", source=source)
            after = request("api", path="lib.vive", source=changed)
            self.assertEqual(before["fingerprint"] != after["fingerprint"], source == lib)

    def test_forwarded_label_can_come_from_a_replacement_catalog(self):
        lib = """codes Names = Paid=1
type Item_Paid = u8
type Item_Free = u16
fragment Read(place dst,syntax label)
  dst = sizeof<Item_{label}>()
pub fragment Width(place dst,static id=1,syntax book=Names)
  static tag := nameof(book,id)
  expand Read(dst,tag)
"""
        app = """import lib (Width)
codes Buyer = Free=7
pub fn probe() -> dst:word
  expand Width(dst,7,Buyer)
"""
        copied = lib.replace("  expand Read(dst,tag)",
                             "  static for (choice,k) in [(tag,0)]\n    expand Read(dst,choice)")
        for provider in (lib, copied):
            run = request("run", path="app.vive", source=app, files={"lib.vive": provider}, entry="probe")
            self.assertEqual(run["observation"]["result"], 2)
            report = request("api", path="lib.vive", source=provider)
            self.assertEqual(set(report["aliases"]), {"Item_Paid", "Item_Free"})

    def test_a_syntax_copy_of_a_static_label_can_select_a_private_alias(self):
        lib = """type Item_Paid = u16
fragment Size(place dst,syntax tag)
  dst = sizeof<Item_{tag}>()
pub fragment Width(place dst,static name)
  expand Size(dst,{name})
"""
        app = """import lib (Width)
codes Labels = Paid=2
type Item_Paid = u8
pub fn run() -> dst:word
  expand Width(dst,nameof(Labels,2))
"""
        revised = lib.replace("u16", "u32")
        result = request("run", path="app.vive", source=app, files={"lib.vive": revised}, entry="run")
        self.assertEqual(result["observation"]["result"], 4)
        before = request("api", path="lib.vive", source=lib)
        after = request("api", path="lib.vive", source=revised)
        self.assertNotEqual(before["fingerprint"], after["fingerprint"])

    def test_layout_amount_uses_the_supplied_catalog(self):
        calc = """codes A = N=2
type Gate_1 = u8
type Gate_2 = u16
pub fragment Calculate(place dst,syntax book)
  static for K in [0]
    dst = Gate_{({book}::N+K)}.bit_width
"""
        source = """import calc (Calculate)
codes A = N=1
pub fragment Build(place dst)
  expand Calculate(dst,A)
pub fn main() -> dst:word
  expand Build(dst)
"""
        fields = dict(path="app.vive", source=source, files={"calc.vive": calc})
        self.assertEqual(request("run", entry="main", **fields)["observation"]["result"], 8)
        self.assertEqual(set(request("api", **fields)["aliases"]), {"calc.Gate_1"})

    def test_review_pairs_a_qualified_layout_member_with_its_module(self):
        source = """import "a.vive" as Mod_1
import "b.vive" as Mod_2
pub fragment Width(place dst,static pick=0,static step=1)
  static for (M,P,K,J,R) in [(Mod_1,Cell,0,1,Mod),(Mod_2,Cell,1,2,Mod)]
    static if K == pick
      dst = sizeof<Mod_1.Cell_{(K+1)}>() +% sizeof<{M}.{P}_{J}>()
      dst = dst +% sizeof<{R}_{(K+step)}.Tag>()
pub fn read() -> amount:word
  expand Width(amount,1)
"""
        files = {
            "a.vive": "pub type Cell_1 = u16\npub type Cell_2 = u32\npub type Tag = u8\n",
            "b.vive": "pub type Cell_1 = u8\npub type Cell_2 = u64\npub type Tag = u16\n",
        }
        fields = dict(path="lib.vive", source=source, files=files)
        self.assertEqual(request("run", entry="read", **fields)["observation"]["result"], 14)
        self.assertEqual(set(request("api", **fields).get("aliases", {})),
                         {"a.Cell_1", "a.Cell_2", "a.Tag", "b.Cell_2", "b.Tag"})

    def test_quoted_column_selects_the_layout_passed_to_a_helper(self):
        source = """import "a.vive" as Types
fragment Store(place dst,n:word)
  dst = n
pub fragment Width(place dst)
  static for J in [1]
    expand Store(dst,sizeof<Types.Cell_`J`>())
pub fn read() -> amount:word
  expand Width(amount)
"""
        files = {"a.vive": "pub type Cell_1 = u16\npub type Cell_J = u64\n"}
        fields = dict(path="lib.vive", source=source, files=files)
        self.assertEqual(request("run", entry="read", **fields)["observation"]["result"], 2)
        self.assertEqual(set(request("api", **fields).get("aliases", {})), {"a.Cell_1"})

    def test_grouped_input_preserves_neighboring_layout_selections(self):
        source = """import "a.vive" as Left
import "b.vive" as Right
fragment Add(place dst,syntax n)
  static for (M,P,J) in [(Left,Cell,1),(Right,Cell,2)]
    dst = {n} +% sizeof<{M}.{P}_{J}>()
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
        self.assertEqual(request("run", entry="read", **fields)["observation"]["result"], 10)
        self.assertEqual(set(request("api", **fields).get("aliases", {})), {"a.Cell_1", "b.Cell_2"})

    def test_public_layout_qualifier_uses_decimal_digits_without_a_loop(self):
        source = """import "a.vive" as Mod_1
import "b.vive" as Mod_2
import "c.vive" as Mod_02
pub fragment Width(place dst,static pick=0,syntax Stem=Mod)
  dst = sizeof<Mod_{(pick+1)}.Tag>() +% sizeof<Mod_1.Cell_{(pick+1)}>()
  dst = dst +% sizeof<{Stem}_{(pick+1)}.Cell_{(pick+1)}>()
pub fn read() -> amount:word
  expand Width(amount,1)
"""
        files = {
            "a.vive": "pub type Tag = u8\npub type Cell_1 = u32\npub type Cell_2 = u64\n",
            "b.vive": "pub type Tag = u16\npub type Cell_1 = u8\npub type Cell_2 = u32\n",
            "c.vive": "pub type Tag = u64\n",
        }
        fields = dict(path="lib.vive", source=source, files=files)
        self.assertEqual(request("run", entry="read", **fields)["observation"]["result"], 14)
        self.assertEqual(set(request("api", **fields).get("aliases", {})),
                         {"a.Tag", "b.Tag", "a.Cell_1", "a.Cell_2", "b.Cell_2"})

    def test_review_keeps_the_layouts_assembled_by_each_unguarded_row(self):
        source = """type Cell_1 = u8
type Cell_2 = u64
type Box_1 = u64
type Box_2 = u16
pub fragment Width(place dst)
  static for (P,K,J) in [(Cell,0,1),(Box,1,2)]
    dst = sizeof<{P}_{J}>() +% sizeof<Cell_2>()
pub fn read() -> amount:word
  expand Width(amount)
"""
        for operand in ("{P}_{J}", "{P}_{(K+1)}"):
            with self.subTest(operand=operand):
                fields = dict(path="lib.vive", source=source.replace("{P}_{J}", operand))
                self.assertEqual(request("run", entry="read", **fields)["observation"]["result"], 10)
                self.assertEqual(set(request("api", **fields).get("aliases", {})), {"Cell_1", "Box_2"})

    def test_guarded_layout_query_in_a_private_helper(self):
        files = {"types.vive": "pub type A = u16\npub type B = u32\n"}
        source = """import types (A as Gate_1, B as Gate_2)
fragment Measure(place dst)
  static for K in [0 1]
    static if K == 0
      dst = sizeof<Gate_{(K+1)}>() +% Gate_2.bit_width
pub fragment Read(place dst)
  expand Measure(dst)
fragment Apply(place dst,n:word)
  dst = n
pub fragment FromWord(place dst)
  static K := 0x1
  expand Apply(dst,sizeof<Gate_{(K+1)}>())
pub fragment FromRows(place dst)
  static for (T,N) in [(Gate_1,0),(Gate_2,1)]
    static if N == 1
      expand Apply(dst,sizeof<{T}>())
pub fn probe():word
  let out other selected:word
  expand Read(out)
  expand FromWord(other)
  expand FromRows(selected)
  return out +% other +% selected
"""
        fields = dict(path="app.vive", source=source, files=files)
        self.assertEqual(request("run", entry="probe", **fields)["observation"]["result"], 42)
        rows = request("api", **fields)["templates"]
        self.assertEqual(rows["Read"]["references"], ["types.A"])
        self.assertEqual(rows["FromWord"]["references"], ["types.B"])
        self.assertEqual(rows["FromRows"]["references"], ["types.B"])

        whole = source.replace("K in [0 1]", "K in [Gate_1]").replace("K == 0", "true")
        fields["source"] = whole.replace("Gate_{(K+1)}", "{K}", 1)
        self.assertEqual(request("run", entry="probe", **fields)["observation"]["result"], 42)
        self.assertFalse(request("api", **fields)["templates"]["Read"].get("references"))

        relay = "fragment Take(place dst, syntax width)\n  dst = width +% Gate_2.bit_width\n"
        forwarded = source.replace("fragment Measure", relay + "fragment Measure").replace(
            "dst = sizeof<Gate_{(K+1)}>() +% Gate_2.bit_width", "expand Take(dst,sizeof<Gate_{(K+1)}>())")
        fields["source"] = forwarded
        self.assertEqual(request("run", entry="probe", **fields)["observation"]["result"], 42)
        self.assertEqual(set(request("api", **fields)["templates"]["Read"]["references"]), {"types.A"})

    def test_selected_layouts_reach_static_initializers_and_conditions(self):
        lib = """type A = u8
type B = u16
type C = u32
type D = u64
pub fragment Stage(place dst,static pick=0)
  static for (P,Q,N) in [(A,C,0),(B,D,1)]
    static prior := N
    static enabled := prior == pick
    static if enabled
      static width := P.bit_width / 8
      static if {Q}.bit_width == 32
        dst = width +% 2
      static else
        dst = width +% 3
"""
        app = """import lib (Stage)
pub fn probe():word
  let a b:word
  expand Stage(a)
  expand Stage(b,1)
  return a +% b
"""
        probe = request("run", entry="probe", path="app.vive", source=app, files={"lib.vive": lib})
        self.assertEqual(probe["observation"]["result"], 8)
        stage = request("api", path="lib.vive", source=lib)["templates"]["Stage"]
        self.assertEqual(set(stage["references"]), {"A", "B", "C", "D"})

    def test_static_guard_constrains_assembled_layouts(self):
        files = {"digits.vive": "pub type One = u8\npub type Yes = u16\n"}
        lib = """import digits (One as Gate_1, Yes as Gate_true)
type Gate_-1 = u8
type Gate_2 = u64
type Door_1 = u64
type Door_2 = u32
type Width_255 = u8
type Width_65535 = u16
type Width_18446744073709551615 = u64
pub fragment ByValue(place dst,static n=1,syntax stem=Gate)
  static alias := n
  static for i in [alias]
    static for value in [1,-1]
      static if i == value
        dst = sizeof<{stem}_{i}>()
pub fragment ByRow(place dst,static pick=0,static key=0)
  static for (P,N,J) in [(Gate,0,0),(Door,1,1),(Gate,0,1)]
    static if pick == key
      static if N == pick
        static if J == key
          dst = sizeof<{P}_{(key+1)}>()
pub fragment ByWidth(place dst,static x=0)
  static other := x
  static for i in [other]
    static if i == ~0
      dst = sizeof<Width_{i}>()
"""
        app = """import lib (ByValue, ByRow, ByWidth)
pub fn probe():word
  let a b c d e f g:word
  expand ByValue(a)
  expand ByValue(b,true)
  expand ByRow(c)
  expand ByRow(d,1,1)
  expand ByValue(e,-1)
  expand ByWidth(f,u8(255))
  expand ByWidth(g,u16(65535))
  return a +% b +% c +% d +% e +% f +% g
"""
        probe = request("run", entry="probe", path="app.vive", source=app, files={**files, "lib.vive": lib})
        self.assertEqual(probe["observation"]["result"], 12)
        rows = request("api", path="lib.vive", source=lib, files=files)["templates"]
        self.assertEqual(set(rows["ByValue"]["references"]), {"digits.One", "digits.Yes", "Gate_-1"})
        self.assertIn(["Gate_true", "digits.Yes"], rows["ByValue"]["matchedImports"])
        self.assertEqual(set(rows["ByRow"]["references"]), {"digits.One", "Door_2"})
        self.assertEqual(set(rows["ByWidth"]["references"]), {"Width_255", "Width_65535", "Width_18446744073709551615"})

    def test_default_and_byte_selectors_keep_their_imported_names(self):
        files = {'types.vive': """pub type Big = bytes<u16be>
pub type Little = bytes<u16le>
pub type A = u8
pub type B = u32
"""}
        source = """import types (A as W_L, B as W_R, Big as K_L, Little as K_R)
pub fragment Read(place dst, place src, syntax key, n:word=W_{key}.bit_width)
  dst = n +% src.K_{key}[0]
pub fn run():word
  raw:u8[2] := [3,5]
  dst := 0
  expand Read(dst,raw,R)
  return dst
"""
        fields = dict(path='app.vive', source=source, files=files)
        self.assertEqual(request('run', entry='run', **fields)['observation']['result'], 1315)
        selected = request('api', **fields)['templates']['Read']['matchedImports']
        self.assertEqual(dict(selected), {'W_L': 'types.A', 'W_R': 'types.B',
                                          'K_L': 'types.Big', 'K_R': 'types.Little'})

    def test_applied_defaults_expose_only_the_type_used_by_a_helper(self):
        for default, alias, width in [('T', 'Narrow', 8), ('{T}', 'Wide', 16)]:
            source = """type Wide = u16
type Narrow = u8
fragment Width(syntax dst, syntax name)
  {dst} = name.bit_width
fragment Each(syntax dst, syntax T, syntax prior=DEFAULT)
  static for T in [Narrow]
    expand Width({dst},{prior})
pub fragment Read(syntax dst, syntax T=Wide)
  expand Each({dst},{T})
pub fn run() -> dst:word
  expand Read(dst)
""".replace('DEFAULT', default)
            fields = dict(source=source, path='app.vive')
            self.assertEqual(request('run', entry='run', **fields)['observation']['result'], width)
            self.assertEqual(set(request('api', **fields)['aliases']), {alias})

    def test_copied_type_queries_keep_each_selected_import(self):
        fields = dict(path='app.vive', files={'widths.vive': 'pub type A = u8\npub type B = u32'})
        reports = []
        for left, right, expected in [('A', 'B', 48), ('B', 'A', 24)]:
            source = f'import widths (A,B,{left} as L,{right} as R)\n' + """type Local = u16
pub fragment Read(place dst, syntax T, syntax prior=T)
  static for T in [A,B,L,R]
    static for hidden in [Local]
      dst = {prior}.bit_width +% hidden.bit_width
pub fn run() -> dst:word
  expand Read(dst,u64)
"""
            self.assertEqual(request('run', entry='run', source=source, **fields)['observation']['result'], expected)
            reports.append(request('api', source=source, **fields))
            self.assertNotIn('Local', reports[-1]['aliases'])
        self.assertEqual(reports[0]['aliases'], reports[1]['aliases'])
        self.assertNotEqual(reports[0]['fingerprint'], reports[1]['fingerprint'])

    def test_byte_field_selection_keeps_the_imports_of_a_nested_helper(self):
        files = {'formats.vive': 'pub type A = bytes<u16be>\npub type B = bytes<u16le>'}
        app = """import lib (Read)
pub fragment Load(place dst, place src)
  expand Read(dst,src)
pub fn run():word
  raw:u8[2] := [3,5]
  dst := 0
  expand Load(dst,raw)
  return dst
"""
        reports = []
        for first, last, expected in [('A', 'B', 1283), ('B', 'A', 773)]:
            files['lib.vive'] = f'import formats ({first} as L,{last} as R)\n' + """fragment Take(place dst, place src, syntax T)
  tmp:bytes := src[..]
  dst = tmp.{T}[0]
pub fragment Read(place dst, place src)
  static for T in [L,R]
    expand Take(dst,src,{T})
"""
            fields = dict(path='app.vive', source=app, files=files)
            self.assertEqual(request('run', entry='run', **fields)['observation']['result'], expected)
            reports.append(request('api', **fields))
        self.assertEqual(reports[0]['aliases'], reports[1]['aliases'])
        self.assertNotEqual(reports[0]['fingerprint'], reports[1]['fingerprint'])

    def test_projected_rows_preserve_ordered_statement_type_selections(self):
        fields = dict(path='app.vive', files={'widths.vive': 'pub type A = u8\npub type B = u32'})
        reports = []
        for left, right, expected in [('A', 'B', 32), ('B', 'A', 8)]:
            source = f'import widths ({left} as L, {right} as R)\n' + """type Start = u16
fragment Read(syntax dst, syntax T)
  {dst} = T.bit_width
fragment Each(syntax dst, syntax T, syntax prior=T)
  static for T in [L,R]
    expand Read({dst},{prior})
pub fragment Run(syntax dst)
  {dst} = 7
  expand Each({dst},Start)
pub fn run() -> dst:word
  expand Run(dst)
"""
            self.assertEqual(request('run', entry='run', source=source, **fields)['observation']['result'], expected)
            reports.append(request('api', source=source, **fields))
        self.assertEqual(reports[0]['aliases'], reports[1]['aliases'])
        self.assertNotEqual(reports[0]['fingerprint'], reports[1]['fingerprint'])

    def test_default_distinguishes_rebound_imports_in_the_same_inventory(self):
        fields = dict(path='app.vive', files={'lib.vive': 'pub type A = u8\npub type B = u16'})
        reports = []
        for left, right, result in [('A', 'B', 7), ('B', 'A', 5)]:
            source = f"""import lib ({left} as L, {right} as R)
pub fragment Size(place dst, n:word=(sizeof<L>() + 3*sizeof<R>()))
  dst = n
"""
            api = request('api', source=source, **fields)
            self.assertEqual(api['templates']['Size']['references'], ['lib.' + left, 'lib.' + right])
            reports.append(api)
            client = source + 'pub fn run() -> dst:word\n  expand Size(dst)'
            self.assertEqual(request('run', source=client, entry='run', **fields)['observation']['result'], result)
        self.assertEqual(reports[0]['aliases'], reports[1]['aliases'])
        self.assertNotEqual(reports[0]['fingerprint'], reports[1]['fingerprint'])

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
            return request('run', path='app.vive', source=client, files={'lib.vive': lib},
                           entry='run')['observation']['result']

        with self.assertRaisesRegex(Diagnostic, "3:14: .*no visible binding for syntax input 'Key'"):
            run(provider)
        self.assertEqual(run(provider.replace('put(..)', 'put(dst,Key)')), 1)
        self.assertEqual(run(provider, app.replace('syntax Key)', 'syntax Key=u16)')), 2)
        self.assertEqual(run(provider.replace('syntax put)', 'syntax put,syntax Key=u32)')), 4)

        relay = provider.replace('syntax put)', 'syntax put,syntax tail,syntax Key=u16)')
        relay = relay.replace('expand put(..)', 'expand put tail')
        client = app.replace('Give(dst,Size)', 'Give(dst,Size,(dst,..))')
        self.assertEqual(run(relay, client), 8)

        relay = """type Key = u8
fragment Relay(syntax put,syntax tail)
  expand put tail
pub fragment Give(place dst,syntax put,Key:word=23)
  expand Relay(put,(dst,..))
"""
        self.assertEqual(run(relay), 1)

    def test_unpacked_fragment_arguments_keep_the_supplying_scope(self):
        wire = """type Key = u16
pub fragment Relay(syntax put,syntax tail,syntax Key=u16)
  expand put tail
"""
        provider = """import wire (Relay)
type Key = u8
fragment Width(place dst,syntax Key,n:word=sizeof<{Key}>())
  dst = n
pub fragment Give(place dst,syntax put=Width,Key:word=23)
  static for i in [1]
    static scratch := 9
  expand Relay(put,(dst,..))
"""
        preset = provider.replace('Key:word=23)', 'Key:word=23,syntax args=(dst,..))')
        preset = preset.replace('expand Relay(put,(dst,..))', 'expand Relay(put,args)')
        alias = preset.replace('syntax args=(dst,..)', 'syntax first=(dst,..),syntax args=first')
        for source in (provider, provider.replace('(dst,..)', '(dst,Key)'), preset, alias):
            fields = dict(path='lib.vive', files={'wire.vive': wire})
            api = request('api', source=source, **fields)
            supplied, default = api['templates']['Give']['expansions'][0]['expansions']
            if '(dst,..)' in source:
                self.assertEqual(supplied['forwarded'], ['Key', 'dst', 'put'])
            self.assertEqual(default['inputs'][2]['default'], 'sizeof<Key>()')
            self.assertEqual(set(api['aliases']), {'Key'})
            client = source + 'pub fn run() -> dst:word\n  expand Give(dst)'
            self.assertEqual(request('run', source=client, entry='run', **fields)['observation']['result'], 1)

    def test_caller_can_unpack_two_lists_with_different_catalog_prices(self):
        wire = """codes Cell = Base=2
pub fragment Relay(place dst,syntax put,syntax left,syntax Key=Cell)
  expand put(left,(dst,..))
"""
        lib = """import wire (Relay)
codes Cell = Base=1
pub fragment Give(place dst,syntax put,syntax Key=Cell)
  expand Relay(dst,put,(dst,..))
"""
        app = """import lib (Give)
fragment Price(place dst,syntax Key)
  dst = word({Key}::Base)
fragment Take(syntax first,syntax second)
  expand Price first
pub fn run() -> dst:word
  expand Give(dst,Take)
"""
        reports = []
        for relay, price in [(wire, 1), (wire.replace('left,(dst,..)', '(dst,..),left'), 2)]:
            files = {'wire.vive': relay}
            api = request('api', source=lib, path='lib.vive', files=files)
            call = api['templates']['Give']['expansions'][0]['expansions'][0]
            self.assertEqual(call['constants']['Cell::Base'], 2)
            self.assertEqual(call['operandLists'][0]['constants']['Cell::Base'], 1)
            reports.append(api['fingerprint'])
            actual = request('run', source=app, path='app.vive', entry='run', files={**files, 'lib.vive': lib})
            self.assertEqual(actual['observation']['result'], price)
        self.assertNotEqual(*reports)

    def test_marked_worker_input_keeps_the_captured_place(self):
        source = """fragment Bind(place key, syntax g, syntax {inner}=key)
  g := fn({inner}:word):word
    return {key} *% 100 +% {inner} *% 10 +% key
pub fn probe(seed:word):word
  item := seed
  expand Bind(item,saved)
  return saved(3)?
"""
        run = request('run', path='main.vive', source=source, entry='probe', inputs=[1])
        self.assertEqual(run['observation']['result'], 133)

    def test_substituted_worker_inputs_keep_their_role_scopes(self):
        lib = """places: u8
pub fragment Use(place dst,syntax put)
  expand Relay(dst,put,Cell)
signature: Cell:u16
fragment Relay(place dst,syntax put,syntax arg)
  expand put(dst,arg,Cell)
"""
        wrapped = lib.replace('put(dst,arg,Cell)', 'Via(dst,put,arg,Cell)') + """
fragment Via(place dst,syntax put,syntax a,syntax b)
  expand put(dst,a,b)
"""
        app = """import lib (Use)
fragment Deliver(place dst,syntax left,syntax right)
  f := fn({left}):word => word({left} -% 1)
  dst = f(0)?
pub fn run() -> dst:word
  expand Use(dst,Deliver)
"""
        unpacked = lib.replace('put(dst,arg,Cell)', 'Via(put,(dst,arg,Cell))') + """
fragment Via(syntax put,syntax tail)
  expand put tail
"""
        for provider in (lib, wrapped, unpacked):
            pins = []
            for source, result in [(provider, 255), (provider.replace(',arg,Cell)', ',Cell,arg)'), 65535)]:
                pins.append(request('api', path='lib.vive', source=source)['fingerprint'])
                run = request('run', path='app.vive', source=app, files={'lib.vive': source}, entry='run')
                self.assertEqual(run['observation']['result'], result)
            self.assertNotEqual(*pins)

    def test_fragment_defaults_can_supply_a_marker_or_a_live_name(self):
        lib = """type Box<T> = T
type Key = u16
codes Key columns cells:u8
  Line 3
fragment Width(place dst,syntax Key,n:word=sizeof<{Key}>())
  dst = n
pub fragment Give(place dst,syntax put=Width,Key:word=23,syntax gap=..)
  expand put(dst,gap)
"""
        nested = 'Box<Box<Key>>[Key::Line.cells]'
        for word, arg in (('..', 'gap'), ('Key', 'gap'), ('{Key}', 'gap'), (nested, 'gap'), ('..', nested)):
            source = lib.replace('gap=..', 'gap=' + word).replace('put(dst,gap)', f'put(dst,{arg})')
            api = request('api', path='lib.vive', source=source)
            report = api['templates']['Give']
            calls = report['expansions']
            indexed = nested in (word, arg)
            ty = 'Box<Box<Key>>[3]' if indexed else 'Key'
            self.assertIn(f'sizeof<{ty}>()', [c['inputs'][2].get('default') for c in calls if 'defaults' in c])
            self.assertEqual(set(api['aliases']), {'Box', 'Key'} if indexed else {'Key'})
            if indexed:
                caller = next(c for c in calls if c['target'] == 'put')
                self.assertIn('Key', caller['references'])
                self.assertEqual((caller if arg == nested else report)['constants'], {'Key::Line.cells': 3})
            source += 'pub fn run() -> dst:word\n  expand Give(dst)'
            result = request('run', path='lib.vive', source=source, entry='run')['observation']['result']
            self.assertEqual(result, 6 if indexed else 2)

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

    def test_a_range_forwards_the_marked_input_that_the_helper_names(self):
        library = """type Cell = bytes<u64le>
fragment Write(place data,syntax first)
  data.{first}[0] = 513
pub fragment Store(place data,syntax {first},syntax {second})
  static for {second} in [Cell]
    expand Write(..)
"""
        app = """import lib (Store)
type Cell = bytes<u16le>
pub fragment Set(place data)
  expand Store(data,Cell,Cell)
pub fn run(edit data:mutbytes):word
  expand Set(data)
  return 0
"""
        def store(order, head):
            call = dict(path="app.vive", source=app.replace("u16le", order), files={"lib.vive": library})
            run = request("run", entry="run", inputs=["hex:ffffffffffffffff"], **call)
            self.assertEqual(run["observation"]["mutableBytes"], [head + [255] * 6])
            return request("api", **call)["fingerprint"]

        self.assertNotEqual(store("u16le", [1, 2]), store("u16be", [2, 1]))

    def test_a_range_can_rebind_the_bare_input_copied_by_a_default(self):
        source = """type Old = bytes<u64be>
type Fresh = bytes<u16le>
fragment Write(place data,syntax lane)
  data.{lane}[0] = 513
fragment Store(place data,syntax base,syntax lane=base)
  static for lane in [Fresh]
    expand Write(..)
pub fn run(edit data:mutbytes):word
  expand Store(data,Old)
  return 0
"""
        run = request("run", path="main.vive", source=source, entry="run",
                      inputs=["hex:ffffffffffffffff"])
        self.assertEqual(run["observation"]["mutableBytes"], [[1, 2] + [255] * 6])

    def test_a_composed_range_keeps_the_bare_operand_of_a_supplied_hole(self):
        source = """type Narrow = bytes<u16le>
type Wide = bytes<u64be>
fragment Write(place data,syntax lane)
  data.{lane}[0] = 513
fragment Store(place data,syntax lane,syntax dot=.)
  static for lane in [Narrow]
    static for {lane} in [Wide]
      expand Write({dot}{dot})
pub fn run(edit data:mutbytes):word
  expand Store(data,{slot})
  return 0
"""
        def write(text):
            return request("run", path="main.vive", source=text, entry="run",
                           inputs=["hex:ffffffffffffffff"])["observation"]["mutableBytes"]

        narrow, wide = [[1, 2] + [255] * 6], [[0] * 6 + [2, 1]]
        self.assertEqual(write(source), narrow)
        unbound = source.replace("lane in [Narrow]", "other in [Narrow]")
        quoted = unbound.replace("syntax lane,", "syntax `lane`,")
        relay = quoted.replace("expand Store(data,{slot})", "expand Issue(data,{slot})")
        relay = relay.replace("pub fn run", """fragment Issue(place data,syntax {item})
  expand Store(data,{item})
pub fn run""")
        separate = relay.replace("other in", "{slot} in")
        self.assertEqual(write(separate.replace("{dot}{dot}", "data,{`lane`}")), narrow)
        for text, operand in ((unbound, "lane"), (quoted, "{`lane`}"), (relay, "{`lane`}")):
            with self.assertRaises(Diagnostic):
                write(text.replace("{dot}{dot}", "data," + operand))
            self.assertEqual(write(text.replace("{dot}{dot}", "data,{lane}")), wide)

        # A quoted input preserves the bare layout beside the protected role.
        lexical = "type lane = bytes<u16le>\n" + relay.replace("Issue(data,{slot})", "Issue(data,lane)")
        lexical = lexical.replace("for {lane}", "for {`lane`}")
        self.assertEqual(write(lexical.replace("{dot}{dot}", "data,lane")), narrow)

        for text, bound in ((quoted, False), (relay, False), (separate, True)):
            default = text.replace("syntax dot=.", "syntax cell=data.{lane}[0]")
            default = default.replace("expand Write({dot}{dot})", "cell = 513")
            self.assertEqual(write(default), wide)
            opposite = default.replace("data.{lane}[0]", "data.{`lane`}[0]")
            if bound:
                self.assertEqual(write(opposite), narrow)
            else:
                with self.assertRaises(Diagnostic):
                    write(opposite)

    def test_forwarding_a_quoted_name_keeps_the_binding_of_a_direct_call(self):
        source = """type Narrow = bytes<u16le>
type Wide = bytes<u64be>
fragment Write(place data,syntax lane)
  data.{lane}[0] = 513
fragment Pick(place data,syntax %s)
  static for %s in [Narrow]
    static for %s in [Wide]
      expand Write(data,`role`)
fragment Send(place data,syntax %s)
  expand Pick(data,{item})
pub fn run(edit data:mutbytes):word
  expand Send(data,`role`)
  return 0
"""
        narrow, wide = [1, 2] + [255] * 6, [0] * 6 + [2, 1]
        for formal, outer, inner, relay, expected in (
            ("name", "{name}", "{name}", "{item}", wide),
            ("name", "name", "{name}", "arg, syntax item={arg}", narrow),
            ("{`role`}", "{`role`}", "{`role`}", "item", narrow),
        ):
            text = source % (formal, outer, inner, relay)
            for call in (text, text.replace("expand Send(", "expand Pick(")):
                result = request("run", path="main.vive", source=call, entry="run",
                                 inputs=["hex:ffffffffffffffff"])
                self.assertEqual(result["observation"]["mutableBytes"], [expected])

    def test_a_callers_column_leaves_a_private_selection_in_scope(self):
        wide, narrow = [1, 2, 0, 0], [1, 2, 170, 170]
        for formal, outer, inner, relay, actual, operand, expected in (
            ("name", "name", "name", "item", "`role`", "{role}", wide),
            ("`name`", "{name}", "`name`", "{item}", "role", "{role}", narrow),
            ("`name`", "{name}", "name", "item", "`role`", "`role`", narrow),
            ("role", "role", "{role}", "item", "{`role`}", "`role`", wide),
            ("role", "role", "{`role`}", "item", "`role`", "{`role`}", wide),
            ("role", "`role`", "role", "item", "`role`", "{`role`}", narrow),
            ("{`role`}", "{`role`}", "`role`", "item", "`role`", "{role}", wide),
            ("role", "role", "role", "{item}", "{`role`}", "{`role`}", wide),
            ("role", "{role}", "{role}", "item", "{role}", "role", None),
        ):
            lib = f"""type Left = bytes<u16le>
type role = bytes<u16be>
type Right = bytes<u32le>
fragment Write(place dst,syntax slot)
  dst.{{slot}}[0] = 513
fragment Pick(place dst,syntax {formal})
  static for {outer} in [Left]
    static for {inner} in [Right]
      expand Write(dst,{operand})
fragment Send(place dst,syntax item)
  expand Pick(dst,{relay})
pub fragment Store(place dst)
  expand Send(dst,{actual})
"""
            for names in ((), ("role",), ("{role}",), ("`role`",), ("{`role`}",), ("role", "{role}"), ("role", "`role`")):
                rows = [f"static for {name} in [First]" for name in names] + ["expand Store(dst)"]
                call = "\n".join("  " * depth + row for depth, row in enumerate(rows, 1))
                app = f"""import lib (Store)
type First = bytes<u16be>
pub fn run(edit dst:mutbytes):word
{call}
  return 0
"""
                def write(n):
                    return request("run", path="app.vive", source=app, files={"lib.vive": lib},
                                   entry="run", inputs=["hex:" + "aa" * n])["observation"]

                if expected is None:
                    with self.assertRaises(Diagnostic):
                        write(4)
                    continue
                self.assertEqual(write(4)["mutableBytes"], [expected])
                if expected == wide:
                    short = write(2)
                    self.assertEqual((short["status"], short["mutableBytes"]), ("err", [[170, 170]]))

    def test_an_unrelated_input_leaves_a_private_layout_in_scope(self):
        lib = """type Left = bytes<u32le>
type role = bytes<u16be>
fragment Pick(place dst,syntax name)
  static for name in [Left]
    dst.{name}[0] = 513
pub fragment Read(place dst,syntax spare)
  expand Pick(dst,`role`)
"""
        app = """import lib (Read)
pub fn run(edit dst:mutbytes):word
  static for {`role`} in [First]
    expand Read(dst,{`role`})
  return 0
"""
        for data, status, image in (("aaaa", "err", [170, 170]), ("aaaaaaaa", "ok", [1, 2, 0, 0])):
            result = request("run", path="app.vive", source=app, files={"lib.vive": lib},
                             entry="run", inputs=["hex:" + data])["observation"]
            self.assertEqual((result["status"], result["mutableBytes"]), (status, [image]))

    def test_an_earlier_input_keeps_its_layout_inside_a_new_column(self):
        lib = """type First_Lane = bytes<u32le>
type Last_Lane = bytes<u16be>
fragment Write(place dst,syntax `slot`)
  static for `slot` in [Last]
    dst.{slot}_Lane[0] = 513
fragment Pick(place dst,syntax column)
  static for column in [First]
    expand Write(dst,{part})
pub fragment Read(place dst)
  expand Pick(dst,`part`)
"""
        app = """import lib (Read)
pub fn run(edit dst:mutbytes):word
  static for {part} in [Shadow]
    expand Read(dst)
  return 0
"""
        result = request("run", path="app.vive", source=app, files={"lib.vive": lib},
                         entry="run", inputs=["hex:aaaaaaaa"])
        self.assertEqual(result["observation"]["mutableBytes"], [[1, 2, 0, 0]])

    def test_external_range_exposes_lexical_types_through_bound_roles(self):
        provider = """type Lane = %s
type Other = u64
pub fragment Give(place dst,syntax put,syntax key=Lane)
  expand put(..)
"""
        app = """import lib (Give)
fragment Size(place dst,syntax key)
  dst = sizeof<{key}>()
pub fn run() -> dst:word
  expand Give(dst,Size)
"""
        for kind, size in [('u8', 1), ('u32', 4)]:
            source = provider % kind
            call = request('run', path='app.vive', source=app, files={'lib.vive': source}, entry='run')
            self.assertEqual(call['observation']['result'], size)
            api = request('api', path='lib.vive', source=source)
            self.assertEqual(set(api['aliases']), {'Lane'})
            self.assertEqual(api['aliases']['Lane']['resolved']['kind'], kind)
            self.assertIn('key', api['templates']['Give']['expansions'][0]['forwarded'])

    def test_caller_selected_helper_can_require_a_forwarded_type(self):
        provider = """type Key = u8
type Lane<T> = T
fn get<T>(x:T):T => x
pub fragment Give(place dst,syntax put,Key:word,syntax bits=from_bits)
  expand put%s
"""
        app = """import lib (Give)
fragment Store(place dst,v:u8)
  dst = word(v)
fragment Size(place dst,syntax ty)
  dst = sizeof<{ty}>()
pub fn run() -> dst:word
  expand Give(dst,%s,7)
"""
        def run(target, source):
            return request('run', path='app.vive', source=app % target, files={'lib.vive': source},
                           entry='run')['observation']['result']

        for target, operand in [
            ('Store', '(dst,(Key(1)))'), ('Store', '(dst,(Lane<Key>.{bits}(1)))'),
            ('Store', '(dst,(get<Key>(1)?))'), ('Size', ' dst Key'), ('Size', '(dst,Lane<Key>)'),
        ]:
            with self.subTest(operand=operand):
                before = provider % operand
                after = before.replace('Key = u8', 'Key = u32')
                self.assertEqual(run(target, before), 1)
                if target == 'Size':
                    self.assertEqual(run(target, after), 4)
                else:
                    with self.assertRaisesRegex(Diagnostic, 'expect(ed|s) u8'):
                        run(target, after)
                for source, kind in [(before, 'u8'), (after, 'u32')]:
                    api = request('api', path='lib.vive', source=source)
                    self.assertEqual(api['aliases']['Key']['resolved']['kind'], kind)

    def test_review_reaches_the_last_call_in_a_long_fragment(self):
        source = "pub fragment Give(place dst, syntax take)\n"
        source += "  expand take(dst,1)\n" * 4096 + "  expand take(dst,3)\n"
        choices = request("api", path="lib.vive", source=source)["templates"]["Give"]["expansions"]
        self.assertEqual([c["operands"] for c in choices], ["(dst,1)", "(dst,3)"])

    def test_indexed_columns_keep_both_suppliers_of_the_same_field(self):
        inner = """static codes Low columns High:u8
  High 3
pub fragment Quote(place dst,syntax fields,syntax prior,syntax rows=[(prior,High),(Low,High)])
  static for {fields} in rows
    dst +%= {Book}::{Kind}[0]
"""
        outer = """import inner (Quote)
static codes Low columns High:u8
  High 5
pub fragment Read(place dst,syntax names)
  expand Quote(dst,names,Low)
"""
        app = """import outer (Read)
pub fn probe() -> value:word
  acc := 0
  expand Read(acc,(Book,Kind))
  return acc
"""
        run = request("run", path="app.vive", source=app, entry="probe",
                      files={"outer.vive": outer, "inner.vive": inner})
        self.assertEqual(run["observation"]["result"], 8)

        def review(source, helper):
            return request("api", path="outer.vive", source=source, files={"inner.vive": helper})["fingerprint"]

        pin = review(outer, inner)
        self.assertNotEqual(pin, review(outer.replace("High:u8", "High:f64"), inner))
        self.assertNotEqual(pin, review(outer, inner.replace("High:u8", "High:f64")))
        self.assertEqual(pin, review(outer.replace("High 5", "Other 5"), inner.replace("High 3", "Other 3")))

    def test_indexed_selector_keeps_its_type_and_independent_offset(self):
        source = """static codes Low columns High:u8
  High 7
  Other 8
codes Offset = Low=0
pub fragment Quote(place dst,syntax fields)
  static for {fields} in [(Low,High)]
    dst = {Book}::{Kind}[word(Offset::{Book})]
"""
        app = "import lib (Quote)\npub fn run() -> dst:word\n  expand Quote(dst,(Book,Kind))"
        pin = request("api", path="lib.vive", source=source)["fingerprint"]
        for text, value in ((source, 7), (source.replace("Low=0", "Low=1"), 8)):
            run = request("run", path="app.vive", source=app, entry="run", files={"lib.vive": text})
            self.assertEqual(run["observation"]["result"], value)
        for old, new in (("High:u8", "High:f64"), ("Low=0", "Low=1"), ("High 7", "First 7")):
            changed = request("api", path="lib.vive", source=source.replace(old, new))["fingerprint"]
            self.assertEqual(changed == pin, old == "High 7")

    def test_an_exact_column_can_fill_the_bare_name_beside_a_protected_input(self):
        source = """codes Book = Fee=2
codes Cost = Fee=4
codes A = Fee=7
codes B = Fee=8
fragment Charge(place dst,syntax fields,syntax {Book}=Cost)
  static for {fields} in [(A,B)]
    dst = word(Book::Fee) *% 10 +% word({Book}::Fee)
pub fragment Quote(place dst,syntax names)
  expand Charge(dst,names)
"""
        for fields, price in (("Book,Item", 74), ("Item,Book", 84), ("{Book},Item", 24)):
            app = f"import lib (Quote)\npub fn run() -> dst:word\n  expand Quote(dst,({fields}))"
            result = request("run", path="app.vive", source=app, entry="run", files={"lib.vive": source})
            self.assertEqual(result["observation"]["result"], price)
        pin = request("api", path="lib.vive", source=source)["fingerprint"]
        for price in (4, 7, 8):
            changed = source.replace(f"Fee={price}", "Fee=9")
            self.assertNotEqual(pin, request("api", path="lib.vive", source=changed)["fingerprint"])

    def test_bare_catalog_can_select_a_column_or_keep_its_lexical_name(self):
        header = """codes Book = Fee=1
codes A = Fee=7
codes B = Fee=8
fragment Charge(place dst,price:u8=Book::Fee)
  dst = word(price)
pub fragment Quote(place dst,syntax fields)
  static for {fields} in [(A,B)]
"""
        def run(source, pair):
            app = f"import lib (Quote)\npub fn run() -> dst:word\n  expand Quote(dst,({pair}))"
            result = request("run", path="app.vive", source=app, entry="run", files={"lib.vive": source})
            return result["observation"]["result"]

        def pin(source):
            return request("api", path="lib.vive", source=source)["fingerprint"]

        for body in ("dst = word(Book::Fee)", "expand Charge(dst,Book::Fee)", "expand Charge(dst)"):
            source = header + "    " + body
            omitted = body == "expand Charge(dst)"
            for pair, price in (("Book,Item", 7), ("Item,Book", 8), ("{Book},Item", 1)):
                self.assertEqual(run(source, pair), 1 if omitted else price)
            old = pin(source)
            for price in (7, 8):
                self.assertEqual(pin(source.replace(f"Fee={price}", "Fee=9")) == old, omitted)

        # Both positions are needed by the second statement.
        source = "codes Cost_A_B = N=4\ncodes Cost_B_A = N=5\n" + header + """    dst = word(Book::Fee)
    dst +%= word(Cost_{Left}_{Right}::N)
"""
        self.assertEqual(run(source, "Left,Right"), 5)
        self.assertEqual(pin(source), pin(source.replace("Fee=7", "Fee=6").replace("Fee=8", "Fee=9")))

        # An earlier column for Right frees a position for Book.
        source = source.replace("  static for {fields}", "  static for {Right} in [B]\n    static for {fields}")
        source = source.replace("\n    dst", "\n      dst")
        self.assertEqual(run(source, "Left,Book"), 12)
        self.assertNotEqual(pin(source), pin(source.replace("Fee=8", "Fee=9")))

    def test_a_quoted_column_keeps_its_suffix_and_independent_member(self):
        source = """codes Left_Pos = At=2 Last=5
codes Right_Pos = At=3 Last=7
pub fragment Get(place dst,syntax Key=First,syntax field=At)
  static for `Key` in [Left]
    static for {Key} in [Right]
      dst = word(`Key`_Pos::{field})
"""
        app = "import lib (Get)\npub fn run() -> dst:word\n  expand Get(dst,First,Last)"
        result = request("run", path="app.vive", source=app, entry="run", files={"lib.vive": source})
        self.assertEqual(result["observation"]["result"], 5)

        def review(lib):
            return request("api", path="lib.vive", source=lib)["fingerprint"]

        pin = review(source)
        self.assertNotEqual(pin, review(source.replace("Last=5", "Last=6")))
        self.assertEqual(pin, review(source.replace("Last=7", "Last=6")))

    def test_statement_prices_use_the_values_of_two_named_columns(self):
        source = """codes Bid_Low_High = Fee=7
codes Bid_Other_High = Fee=8
pub fragment Quote(place dst,syntax x,syntax y)
  static for {x} in [Low]
    static for {y} in [High]
      dst = word(Bid_{x}_{y}::Fee)
"""
        app = "import lib (Quote)\npub fn run() -> dst:word\n  expand Quote(dst,First,Second)"
        run = request("run", path="app.vive", source=app, entry="run", files={"lib.vive": source})
        self.assertEqual(run["observation"]["result"], 7)
        pin = request("api", path="lib.vive", source=source)["fingerprint"]
        for price in (7, 8):
            after = request("api", path="lib.vive", source=source.replace(f"={price}", "=9"))
            self.assertEqual(after["fingerprint"] != pin, price == 7)

    def test_supplied_tuple_selects_statement_prices_before_substitution(self):
        source = """codes A = A=3 B=0
codes B = A=1 B=4
codes Fee = A=7 B=8 Other=5
fragment Quote(place dst,syntax names)
  static for {names} in [(A,B)]
    dst.u8[word({Book}::{Item})] = word(Fee::{Book})
pub fragment Use(place dst,syntax fields)
  expand Quote(dst,fields)
"""
        for names, expected in (("Book,Item", [7, 0]), ("Item,Book", [0, 8])):
            app = f"""import issuer (Use)
pub fn run(edit dst:mutbytes)
  expand Use(dst,({names}))
"""
            run = request("run", path="app.vive", source=app, files={"issuer.vive": source},
                          entry="run", inputs=["hex:0000"])
            self.assertEqual(run["observation"]["mutableBytes"], [expected])

        def review(text):
            return request("api", path="issuer.vive", source=text)["fingerprint"]

        pin = review(source)
        for n in (0, 1, 3, 4, 5, 7, 8):
            after = review(source.replace(f"={n}", "=2"))
            self.assertEqual(after != pin, n in (0, 1, 7, 8))

    def test_supplied_iteration_words_review_the_members_after_filtering(self):
        src = """codes Fee = a=1 b=2 off=3 spare=4
pub fragment Sum(place dst,syntax `separator`,syntax part=ta,syntax tail=ti)
  dst = 0
  s{part}{tail}c for group in [A]
    s{part}tic for i,k
        {`separator`} [a,b,off]
      static if i < 2
        dst +%= word(Fee::{k}) +% word(Fee::spare)
"""
        app = "import lib (Sum)\npub fn probe() -> dst:word\n  expand Sum(dst,in)\n"

        def review(source, expected):
            call = request("run", source=app, path="app.vive", entry="probe", files={"lib.vive": source})
            self.assertEqual(call["observation"]["result"], expected)
            return request("api", source=source, path="lib.vive")["templates"]["Sum"]

        pin = review(src, 11)
        self.assertNotEqual(pin, review(src.replace("b=2", "b=7"), 16))
        self.assertEqual(pin, review(src.replace("off=3", "off=7"), 11))
        self.assertEqual(pin, review(src.replace("spare=4", "spare=7"), 17))

    def test_a_list_index_and_a_shadowing_word_have_different_bounds(self):
        source = """codes Fee = a=2
codes Other = a=5
pub fragment Read(place dst,syntax items,syntax delta)
  dst = 0
  static for i,k in {items}
    static if i < 0
      dst +%= word(Fee::{k})
    static i := {delta}
    static if i < 0
      dst +%= word(Other::{k})
"""
        app = "import lib (Read)\npub fn probe() -> dst:word\n  expand Read(dst,[a],-1)\n"
        reports = []
        for text, value in ((source, 5), (source.replace("a=5", "a=7"), 7),
                            (source.replace("a=2", "a=7"), 5)):
            run = request("run", source=app, path="app.vive", entry="probe", files={"lib.vive": text})
            self.assertEqual(run["observation"]["result"], value)
            reports.append(request("api", path="lib.vive", source=text)["fingerprint"])
        self.assertNotEqual(reports[0], reports[1])
        self.assertEqual(reports[0], reports[2])

    def test_iteration_keywords_can_select_different_layouts(self):
        definitions = """type Lane_for_A = u8[3]
type Lane_expand_A = u8[5]
type Lane_for_B = u8[9]
type Lane_while_A = u8[10]
codes Fee = A=4
"""
        direct = """pub fragment Read(place dst,syntax cmd)
  static {cmd} i,k in [A,B]
    static if i == 0
      dst = sizeof<Lane_{cmd}_{k}>()
"""
        forwarded = """fragment Rows(place dst,syntax cmd,syntax labels)
  static {cmd} i,k in {labels}
    static if i == 0
      dst = sizeof<Lane_{cmd}_{k}>() +% word(Fee::{k})
pub fragment Read(place dst,syntax op)
  expand Rows(dst,{op},[A,B])
"""
        for body, fee in ((direct, 0), (forwarded, 4)):
            source = definitions + body
            first = request("api", source=source, path="lib.vive")["fingerprint"]
            if fee:
                edit = source.replace("A=4", "A=7")
                self.assertNotEqual(first, request("api", source=edit, path="lib.vive")["fingerprint"])
            for dormant in (9, 10):
                edit = source.replace(f"u8[{dormant}]", "u8[7]")
                self.assertEqual(first, request("api", source=edit, path="lib.vive")["fingerprint"])
            for cmd, width in (("for", 3), ("expand", 5)):
                app = f"import lib (Read)\npub fn probe() -> dst:word\n  expand Read(dst,{cmd})\n"
                edit = source.replace(f"u8[{width}]", "u8[7]")
                for text, expected in ((source, width), (edit, 7)):
                    run = request("run", source=app, path="app.vive", entry="probe", files={"lib.vive": text})
                    self.assertEqual(run["observation"]["result"], expected + fee)
                self.assertNotEqual(first, request("api", source=edit, path="lib.vive")["fingerprint"])

    def test_open_name_prefix_keeps_catalog_label_choices(self):
        lib = """codes Names = Paid=1 Spare=2
type Lane_One_Paid = u8
type Lane_One_Spare = u16
type Lane_One_Other = u32
pub fragment Read(place dst,syntax tag,static id)
  static label := nameof(Names,id)
  dst = sizeof<Lane_{tag}_{label}>()
"""
        app = "import lib (Read)\npub fn probe() -> dst:word\n  expand Read(dst,One,2)\n"
        run = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="probe")
        self.assertEqual(run["observation"]["result"], 2)
        report = request("api", path="lib.vive", source=lib)
        self.assertEqual(set(report["aliases"]), {"Lane_One_Paid", "Lane_One_Spare"})

    def test_an_overridden_iteration_word_keeps_the_selected_column(self):
        source = """type Lane_for_for_A = u8[3]
type Lane_while_for_A = u8[4]
type Lane_while_for_B = u8[5]
pub fragment Read(place dst,syntax seed,syntax op={seed})
  static {op} i,k in [A,B]
    static if i == 0
      dst = sizeof<Lane_{seed}_{op}_{k}>()
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,while,for)\n"
        reports = []
        for text, value in ((source, 4), (source.replace("u8[4]", "u8[7]"), 7),
                            (source.replace("u8[5]", "u8[7]"), 4)):
            run = request("run", path="app.vive", source=app, entry="run", files={"lib.vive": text})
            self.assertEqual(run["observation"]["result"], value)
            reports.append(request("api", path="lib.vive", source=text)["fingerprint"])
        self.assertNotEqual(reports[0], reports[1])
        self.assertEqual(reports[0], reports[2])

    def test_omitted_list_follows_the_forwarded_static_name(self):
        inner = """codes Low_Cost = Value=11
codes High_Cost = Value=12
pub fragment Get(place dst,static tag,syntax cells=[tag])
  static for cell in cells
    dst = word({cell}_Cost::Value)
"""
        source = """import inner (Get)
codes High_Cost = Value=22
pub fragment Read(place dst,syntax choice)
  expand Get(dst,choice)
"""
        app = """import lib (Read)
codes Keys = Low=1 High=2
pub fn probe() -> dst:word
  expand Read(dst,nameof(Keys,2))
"""

        def offer(lib, helper, result):
            files = {"lib.vive": lib, "inner.vive": helper}
            run = request("run", source=app, path="app.vive", entry="probe", files=files)
            self.assertEqual(run["observation"]["result"], result)
            return request("api", source=lib, path="lib.vive", files={"inner.vive": helper})["templates"]["Read"]

        first = offer(source, inner, 12)
        self.assertNotEqual(first, offer(source, inner.replace("=12", "=39"), 39))
        self.assertEqual(first, offer(source.replace("=22", "=39"), inner, 12))

    def test_two_iteration_words_can_select_a_mixed_layout(self):
        source = """type Pair_for_for = u8[2]
type Pair_for_expand = u8[3]
type Pair_expand_for = u8[4]
type Pair_expand_expand = u8[5]
pub fragment Read(place dst,syntax x,syntax y)
  static {x} i,k in [A]
    static {y} m in [B]
      static if i == 0
        dst = sizeof<Pair_{x}_{y}>()
"""
        app = "import lib (Read)\npub fn probe() -> dst:word\n  expand Read(dst,expand,for)\n"
        pins = []
        for width in (4, 7):
            edit = source.replace("u8[4]", f"u8[{width}]")
            run = request("run", source=app, path="app.vive", entry="probe", files={"lib.vive": edit})
            self.assertEqual(run["observation"]["result"], width)
            pins.append(request("api", source=edit, path="lib.vive")["fingerprint"])
        self.assertNotEqual(*pins)

    def test_replaceable_separator_can_finish_a_different_member(self):
        source = """codes Fee = a=1 b=2 off=3
codes Quiet = spare=4
fragment Rows(place dst,syntax glue,syntax items)
  dst = 0
  static for i,k in {items}
    static if i < 2
      dst +%= word(Fee {glue} {k}) +% word(Quiet::spare)
pub fragment Fixed(place dst)
  expand Rows(dst,::,[a,b,off])
pub fragment Choose(place dst,syntax items)
  expand Rows(dst,::,{items})
pub fragment Read(place dst,syntax join=::)
  expand Rows(dst,{join},[a,b,off])
pub fragment Tail(place dst,syntax suffix)
  dst = word(Fee {suffix})
"""
        app = """import lib (Fixed,Read,Tail,Choose)
codes Fee = a=11 b=22
pub fn probe() -> dst:word
  extra:word := 0
  expand Tail(extra,::off)
  expand Read(dst,::off+%Fee::)
  dst +%= extra
  expand Choose(extra,[off])
  dst +%= extra
"""

        def offers(text, result):
            run = request("run", source=app, path="app.vive", entry="probe", files={"lib.vive": text})
            self.assertEqual(run["observation"]["result"], result)
            return request("api", source=text, path="lib.vive")["templates"]

        first = offers(source, 57)
        changed = offers(source.replace("off=3", "off=7"), 73)
        self.assertNotEqual(first["Choose"], changed["Choose"])
        self.assertNotEqual(first["Read"], changed["Read"])
        self.assertNotEqual(first["Tail"], changed["Tail"])
        self.assertEqual(first["Fixed"], changed["Fixed"])
        self.assertEqual(first, offers(source.replace("spare=4", "spare=7"), 66))

    def test_a_guard_keeps_its_member_and_field_with_supplied_separators(self):
        source = """codes Fee columns cost:word
  Tag_one 11
pub fragment Read(place dst,syntax sep=::,syntax part=one,syntax dot=.)
  dst = 0
  static for command in [if]
    static command Fee {sep} Tag_{part} {dot} cost > 10
      dst = 1
"""
        app = "import lib (Read)\npub fn probe() -> dst:word\n  expand Read(dst)\n"
        for op in ("if", "command"):
            text = source.replace("command Fee", op + " Fee")
            reports = []
            for lib, result in ((text, 1), (text.replace("one 11", "one 10"), 0)):
                run = request("run", path="app.vive", source=app, entry="probe", files={"lib.vive": lib})
                self.assertEqual(run["observation"]["result"], result)
                reports.append(request("api", path="lib.vive", source=lib)["templates"]["Read"])
            self.assertNotEqual(*reports)

    def test_a_joined_catalog_and_its_separator_keep_distinct_roles(self):
        source = """codes Fee = spare=8
codes FeeAEnd = base=2 other=3
codes FeeBEnd = base=4 other=5
pub fragment Read(place dst,syntax `part`=A,syntax glue=::)
  dst = word(Fee`part`End {glue} base)
"""
        app = """import lib (Read)
codes Local = base=20
pub fn probe() -> dst:word
  expand Read(dst,B,::other+%Local::)
"""
        reports = []
        for text, value in ((source, 25), (source.replace("other=5", "other=9"), 29),
                            (source.replace("spare=8", "spare=9"), 25)):
            run = request("run", source=app, path="app.vive", entry="probe", files={"lib.vive": text})
            self.assertEqual(run["observation"]["result"], value)
            reports.append(request("api", source=text, path="lib.vive")["templates"]["Read"])
        self.assertNotEqual(reports[0], reports[1])
        self.assertEqual(reports[0], reports[2])

    def test_omitted_separator_keeps_both_suppliers_in_a_condition(self):
        lib = """import "helper.vive" (Rows)
codes Fee = left=5 spare=1
pub fragment Read(place dst,syntax join=::left+%Fee::,syntax items=[left])
  expand Rows(dst,{join},{items})
"""
        helper = """codes Fee = left=2
pub fragment Rows(place dst,syntax mark,syntax keys)
  dst = 0
  static for k in {keys}
    static if Fee {mark} {k} < 8
      dst = 1
"""
        app = "import lib (Read)\npub fn probe() -> dst:word\n  expand Read(dst)\n"

        def review(first, second, expected, source=app):
            files = {"helper.vive": first}
            run = request("run", path="app.vive", source=source, entry="probe",
                          files={"lib.vive": second, **files})
            self.assertEqual(run["observation"]["result"], expected)
            return request("api", path="lib.vive", source=second, files=files)["templates"]["Read"]

        before = review(helper, lib, 1)
        self.assertNotEqual(before, review(helper, lib.replace("left=5", "left=6"), 0))
        transfer = review(helper.replace("left=2", "left=3"), lib.replace("left=5", "left=4"), 1)
        self.assertNotEqual(before, transfer)
        selected = app.replace("Read(dst)", "Read(dst,..,[spare])")
        self.assertNotEqual(before, review(helper, lib.replace("spare=1", "spare=7"), 0, selected))

    def test_reached_row_condition_keeps_its_selected_price(self):
        source = """codes Fee = a=1 b=2 off=3
pub fragment Read(place dst)
  dst = 0
  static for i,k in [a,b,off]
    static if i < 2
      static if Fee::{k} < 6
        dst +%= 1
"""
        app = "import lib (Read)\npub fn probe() -> dst:word\n  expand Read(dst)\n"
        reports = []
        for text, value in ((source, 2), (source.replace("b=2", "b=7"), 1),
                            (source.replace("off=3", "off=7"), 2)):
            run = request("run", source=app, path="app.vive", entry="probe", files={"lib.vive": text})
            self.assertEqual(run["observation"]["result"], value)
            reports.append(request("api", source=text, path="lib.vive")["templates"]["Read"])
        self.assertNotEqual(reports[0], reports[1])
        self.assertEqual(reports[0], reports[2])

    def test_supplied_separator_keeps_the_other_caller_column_open(self):
        source = """codes Fee = rows=3 right=4 spare=5
fragment Add(place dst,syntax op,syntax items)
  static for item {op} items
    dst +%= word(Fee::{item})
pub fragment Sum(place dst,syntax `rows`=left,syntax separator=in)
  dst = 0
  static for `rows` in [rows]
    static for rows in [right]
      expand Add(dst,{separator},[rows])
"""
        app = "import lib (Sum)\npub fn probe() -> dst:word\n  expand Sum(dst,right)\n"
        prices = []
        for value in (3, 7):
            edited = source.replace("rows=3", f"rows={value}")
            run = request("run", source=app, path="app.vive", entry="probe", files={"lib.vive": edited})
            self.assertEqual(run["observation"]["result"], value)
            prices.append(request("api", source=edited, path="lib.vive")["templates"]["Sum"])
        self.assertNotEqual(*prices)

    def test_open_catalog_keeps_both_issuers_of_an_equal_price(self):
        helper = """codes Fee = red=2 spare=7
pub fragment Rows(place dst,syntax rates,syntax labels)
  static for k in {labels}
    dst = word(Fee::{k}) *% 16 +% word({rates}::{k}) +% word(Fee::spare)
"""
        lib = """import "helper.vive" (Rows)
codes Fee = red=2 spare=7
codes Labels = red=1
pub fragment Quote(place dst,syntax book=Fee)
  expand Rows(dst,{book},Labels)
"""

        def offer(issuer, reader, value, labels=""):
            app = f"import lib (Quote)\npub fn probe() -> dst:word\n  expand Quote(dst{labels})\n"
            files = {"lib.vive": issuer, "helper.vive": reader}
            run = request("run", source=app, path="app.vive", files=files, entry="probe")
            self.assertEqual(run["observation"]["result"], value)
            return request("api", source=issuer, path="lib.vive", files={"helper.vive": reader})["templates"]["Quote"]

        first = offer(lib, helper, 41)
        self.assertNotEqual(first, offer(lib.replace("red=2", "red=3"), helper, 42))
        self.assertNotEqual(first, offer(lib, helper.replace("red=2", "red=3"), 57))
        self.assertEqual(first, offer(lib, helper.replace("spare=7", "spare=8"), 42))

        open_list = lib.replace("syntax book=Fee", "syntax keys=Labels").replace("{book},Labels", "Fee,{keys}")
        first = offer(open_list, helper, 126, ",[spare]")
        self.assertNotEqual(first, offer(open_list.replace("spare=7", "spare=8"), helper, 127, ",[spare]"))

    def test_local_statement_columns_select_members_beside_private_literals(self):
        source = """codes Fee = a=1 b=2 spare=3
codes Labels = a=0 b=1
pub fragment Sum(place dst)
  dst = 0
  static for k in [a,b]
    dst +%= word(Fee::{k}) +% word(Fee::spare)
"""
        app = "import lib (Sum)\npub fn run() -> dst:word\n  expand Sum(dst)"
        def review(lib, expected):
            run = request("run", source=app, path="app.vive", entry="run", files={"lib.vive": lib})
            self.assertEqual(run["observation"]["result"], expected)
            return request("api", source=lib, path="lib.vive")["templates"]["Sum"]

        for rows in ("[a,b]", "Labels"):
            lib = source.replace("[a,b]", rows)
            prices = review(lib, 9)
            self.assertEqual(prices, review("type Span = u8[8]\n" + lib, 9))
            self.assertNotEqual(prices, review(lib.replace("b=2", "b=7"), 14))
            self.assertEqual(prices, review(lib.replace("spare=3", "spare=6"), 15))

    def test_a_catalog_column_keeps_both_member_suppliers_in_a_body(self):
        source = """import reader (Read)
codes Labels = rows=1
codes Fee = left=7 rows=9
pub fragment Quote(place dst)
  expand Read(dst,Fee,Labels)
"""
        reader = """codes Labels = left=2
codes Fee = left=1 rows=3
codes Base = decimal=10
pub fragment Read(place dst,syntax book,syntax keys,syntax rows=left)
  static for item in keys
    dst = word(Fee::{item}) *% word(Base::decimal) +% word({book}::{item})
"""
        app = "import lib (Quote)\npub fn probe() -> dst:word\n  expand Quote(dst)"
        result = request("run", source=app, path="app.vive", entry="probe",
                         files={"lib.vive": source, "reader.vive": reader})
        self.assertEqual(result["observation"]["result"], 39)

        def review(src, helper):
            return request("api", source=src, path="lib.vive", files={"reader.vive": helper})["fingerprint"]

        old = review(source, reader)
        self.assertNotEqual(old, review(source.replace("rows=9", "rows=8"), reader))
        self.assertNotEqual(old, review(source, reader.replace("rows=3", "rows=4")))
        self.assertEqual(old, review(source.replace("left=7", "left=8"), reader.replace("left=1", "left=4")))
        self.assertEqual(old, review(source, reader.replace("decimal=10", "decimal=12")))

    def test_selected_catalog_comes_from_the_module_supplying_the_row(self):
        inner = """codes A = B=1
codes B = A=2
fragment Cost(place dst,fee:u8={Book}::{Item})
  dst = word(fee)
pub fragment Quote(place dst,syntax names,syntax rows)
  static for names in rows
"""
        prices = """import inner (Quote)
codes A = B=7
codes B = A=8
pub fragment Read(place dst,syntax columns)
  expand Quote(dst,columns,[(A,B)])
"""

        def review(source, helper):
            return request("api", path="prices.vive", source=source, files={"inner.vive": helper})["fingerprint"]

        for body in ("expand Cost(dst,0)\n    dst = word({Book}::{Item})",
                     "expand Cost(dst,{Book}::{Item})", "expand Cost(dst)"):
            helper = inner + "    " + body + "\n"
            pin = review(prices, helper)
            for pair, cost in (("Book,Item", 7), ("Item,Book", 8)):
                app = f"import prices (Read)\npub fn run() -> dst:word\n  expand Read(dst,({pair}))"
                run = request("run", path="app.vive", source=app, entry="run",
                              files={"prices.vive": prices, "inner.vive": helper})
                self.assertEqual(run["observation"]["result"], cost)
                self.assertNotEqual(pin, review(prices.replace(f"={cost}", "=256"), helper))
            self.assertEqual(pin, review(prices, helper.replace("=1", "=10").replace("=2", "=20")))

    def test_guarded_list_prices_a_field_of_an_omitted_member(self):
        lib = """codes Rate columns low high:u8
  Item 3 5
  Spare 9 7
codes Fee = Cost3=31 Cost5=41
fragment Select(place dst,syntax rows)
  static for (value,key) in rows
    static if key == 1
      dst = word(Fee::Cost{({value})})
pub fragment Use(place dst,syntax col=high,syntax src=Rate::Item,syntax quiet=Rate::Spare)
  expand Select(dst,[(quiet.{col},0),(src.{col},1)])
"""
        buyer = "import lib (Use)\npub fn run() -> dst:word\n  expand Use(dst,low)"

        def review(source):
            api = request("api", path="lib.vive", source=source)
            run = request("run", path="app.vive", source=buyer, files={"lib.vive": source}, entry="run")
            return api["fingerprint"], run["observation"]["result"]

        pin, value = review(lib)
        self.assertEqual(value, 31)
        updated, value = review(lib.replace("Item 3", "Item 5"))
        self.assertEqual(value, 41)
        self.assertNotEqual(updated, pin)
        self.assertEqual(review(lib.replace("Spare 9", "Spare 7")), (pin, 31))

    def test_two_selected_default_members_keep_unrelated_prices_private(self):
        source = """codes Price = Pick=17 Spare=29 Other=31
fragment Cost(place dst,x:u8=Price::{First},y:u8=Price::{Second})
  dst = 100 *% word(x) +% word(y)
fragment Quote(place dst,syntax names)
  static for {names} in [(Pick,Spare)]
    expand Cost(dst)
pub fragment Read(place dst,syntax columns)
  expand Quote(dst,columns)
"""
        main = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,(Second,First))"
        guarded = source.replace("syntax columns)", "syntax columns,static active=0)").replace(
            "  expand Quote(dst,columns)",
            "  static if active == 1\n    expand Quote(dst,columns)\n  static else\n    dst = 0")
        for lib, client in ((source, main), (guarded, main.replace("First))", "First),1)"))):
            run = request("run", path="app.vive", source=client, files={"lib.vive": lib}, entry="run")
            self.assertEqual(run["observation"]["result"], 2917)
            before = request("api", path="lib.vive", source=lib)
            for price in (17, 29, 31):
                after = request("api", path="lib.vive", source=lib.replace(f"={price}", "=256"))
                self.assertEqual(before == after, price == 31)

    def test_tuple_inputs_supply_joint_prices_to_a_default(self):
        lib = """codes A = A=31 B=17
codes B = A=29 B=32
fragment Cost(place dst,fee:u8={Book}::{Item})
  dst = word(fee)
fragment Quote(place dst,syntax names)
  static for {names} in [(A,B)]
    expand Cost(dst)
fragment Pass(place dst,syntax x,syntax y)
  expand Quote(dst,(x,y))
"""
        for header, args, prices in (
                ("", "Book,Item", [17]),
                (",syntax book,syntax item", "book,item", [17, 29])):
            source = lib + f"pub fragment Read(place dst{header})\n  expand Pass(dst,{args})"
            review = request("api", path="lib.vive", source=source)["fingerprint"]
            for pair, price in zip(("Book,Item", "Item,Book"), prices):
                call = f"Read(dst,{pair})" if header else "Read(dst)"
                app = f"import lib (Read)\npub fn run() -> dst:word\n  expand {call}"
                run = request("run", path="app.vive", source=app, files={"lib.vive": source}, entry="run")
                self.assertEqual(run["observation"]["result"], price)
            for fee in (17, 29, 31, 32):
                after = request("api", path="lib.vive", source=source.replace(f"={fee}", "=256"))
                self.assertEqual(after["fingerprint"] != review, fee in prices)

    def test_later_columns_follow_the_selected_scalar_binder(self):
        lib = """type Bid_Now_Then = u16
type Bid_Then_Then = u32
fragment Read(place dst, syntax kind, n:word=word({kind}.max))
  dst +%= n
pub fragment Quote(place dst, syntax {x}, syntax {y}, syntax prior={x})
  static for {x} in [Then prior]
    static for {y} in [Now]
      expand Read(dst,Bid_{y}_{x})
"""
        app = "import lib (Quote)\npub fn run() -> dst:word\n  dst = 0\n  expand Quote(dst,Now,"
        rev = lib.replace("{x} in [Then prior]\n    static for {y} in [Now]",
                          "{y} in [Now]\n    static for {x} in [Then prior]")
        listed = lib.replace("prior={x})", "prior={x}, syntax words=[(Then,Then)])")
        listed = listed.replace("in [Then prior]", "in words")
        fields = lib.replace("syntax {y}", "syntax {fields}").replace("[Then prior]", "[prior]")
        fields = fields.replace("{y} in [Now]", "{fields} in [(Now,Zero)]")
        for source, args, expected in ((lib, "Tag,Then", [8589934590, 510]),
                                       (rev, "Tag,Then", [131070, 131070]),
                                       (listed, "Tag,Then,[Then Then]", [8589934590, 510]),
                                       (fields, "(y,z),Then", [4294967295, 255])):
            direct = source.replace('expand Read(dst,Bid_{y}_{x})', 'dst +%= word(Bid_{y}_{x}.max)')
            value = source.replace('n:word=word({kind}.max)', 'syntax n')
            value = value.replace('Read(dst,Bid_{y}_{x})', 'Read(dst,0,word(Bid_{y}_{x}.max))')
            for body in [source, direct, value]:
                versions = (body, body.replace("u32", "u8"))
                values = [request("run", path="app.vive", source=app + args + ")", files={"lib.vive": s},
                                  entry="run")["observation"]["result"] for s in versions]
                self.assertEqual(values, expected)
                before, after = (request("api", path="lib.vive", source=s)["fingerprint"] for s in versions)
                self.assertEqual(before != after, values[0] != values[1])

    def test_supplied_tuple_preserves_an_earlier_syntax_default(self):
        lib = """codes Original = Fee=11
codes Pick = Fee=13
fragment Price(place dst, n:word)
  dst = n
fragment Quote(place dst, syntax fields, syntax Original=Original)
  static for {fields} in [(Pick,Spare)]
    expand Price(dst,{Original}::Fee)
pub fragment Read(place dst)
  expand Quote(dst,(Original,Other))
"""
        quoted = lib.replace("(Original,Other)", "(`Original`,Other)").replace("{Original}::", "`Original`::")
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)"
        unread = lib.replace("n:word)", "n:word, syntax unused)").replace("::Fee)", "::Fee,{fields})")
        unread = unread.replace("[(Pick,Spare)]", "[Pick Spare]")
        unread = unread.replace("Read(place dst)", "Read(place dst, syntax slots=Original)")
        unread = unread.replace("Quote(dst,(Original,Other))", "Quote(dst,slots)")
        for source, active in ((lib, 11), (quoted, 13), (unread, 11)):
            before = request("api", path="lib.vive", source=source)
            for fee in (11, 13):
                edited = source.replace(f"Fee={fee}", "Fee=17")
                run = request("run", path="app.vive", source=app, files={"lib.vive": edited}, entry="run")
                self.assertEqual(run["observation"]["result"], 17 if fee == active else active)
                after = request("api", path="lib.vive", source=edited)
                self.assertEqual(after["fingerprint"] != before["fingerprint"], fee == active)

    def test_whole_tuple_operands_share_only_their_selected_spelling(self):
        lib = """codes Name = Name=11 A=13 B=17
codes A = Name=19 A=23 B=29
codes B = Name=31
fragment Price(place dst, syntax book, syntax member, n:word=book::{member})
  dst = n
pub fragment Read(place dst, syntax fields)
  static for {fields} in [(A,B)]
    expand Price(dst,Name,`Name`)
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,(%s))"
        prices = {"_,_": 11, "`Name`,_": 13, "_,`Name`": 17, "Name,_": 19, "_,Name": 31}
        for fields, price in prices.items():
            run = request("run", path="app.vive", source=app % fields, files={"lib.vive": lib}, entry="run")
            self.assertEqual(run["observation"]["result"], price)
        before = request("api", path="lib.vive", source=lib)["fingerprint"]
        for price in (*prices.values(), 23, 29):
            edited = lib.replace(f"={price}", "=41")
            after = request("api", path="lib.vive", source=edited)["fingerprint"]
            self.assertEqual(before != after, price in prices.values(), price)

        # Another header can bind the other spelling.
        nested = lib.replace("syntax fields)", "syntax fields, syntax inner)").replace(
            "    expand Price", "    static for {inner} in [(B,C)]\n      expand Price")
        client = app.replace("(%s)", "(Name,_),(`Name`,_)")
        result = request("run", path="app.vive", source=client, files={"lib.vive": nested}, entry="run")
        self.assertEqual(result["observation"]["result"], 29)
        before = request("api", path="lib.vive", source=nested)["fingerprint"]
        self.assertNotEqual(before, request("api", path="lib.vive", source=nested.replace("B=29", "B=37"))["fingerprint"])

    def test_a_protected_default_keeps_a_sibling_component_lexical(self):
        lib = """codes Bid_A_Name = Fee=7
codes Bid_A_A = Fee=11
fragment Read(place dst, syntax book, n:word=word({book}::Fee))
  dst = n
fragment Pair(place dst, syntax a, syntax b)
  expand Read(dst,Bid_{a}_{b})
fragment Keep(place dst, syntax fields, syntax {Name}=Other)
  static for {fields} in [(A,B)]
    expand Pair(dst,Name,`Name`)
pub fragment Choose(place dst, syntax fields)
  expand Keep(dst,fields)
"""
        app = "import lib (Choose)\npub fn run() -> dst:word\n  expand Choose(dst,(Name,_))"
        result = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="run")
        self.assertEqual(result["observation"]["result"], 7)
        before = request("api", path="lib.vive", source=lib)["fingerprint"]
        for price in (7, 11):
            updated = request("api", path="lib.vive", source=lib.replace(f"Fee={price}", "Fee=13"))
            self.assertEqual(before != updated["fingerprint"], price == 7, price)

    def test_typed_catalog_member_and_prefix_read_distinct_roles(self):
        lib = """codes Bid_name = name=3 Selected=5
codes Bid_Selected = name=7 Selected=11
fragment Price(place dst, n:word)
  dst = n
fragment Rows(place dst, syntax xs, static enabled=true)
  static if enabled
    static for (book,member) in {xs}
      expand Price(dst,word(Bid_{book}::{member}))
pub fragment Read(place dst, syntax {name}=Original)
  static for name in [Selected]
    expand Rows(dst,[(name,`name`)])
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)"
        ambient = """import lib (Read)
fragment Call(place dst)
  static for {`name`} in [%s]
    expand Read(dst,name)
pub fn run() -> dst:word
  expand Call(dst)
"""
        for fields, calls in (("name,`name`", {11: app}), ("`name`,name", {5: app}),
                              ("{`name`},`name`", {5: ambient % "name", 11: ambient % "Selected"})):
            source = lib.replace("name,`name`", fields)
            for chosen, client in calls.items():
                result = request("run", path="app.vive", source=client, files={"lib.vive": source}, entry="run")
                self.assertEqual(result["observation"]["result"], chosen)
            api = request("api", path="lib.vive", source=source)
            rows = api["templates"]["Read"]["selections"][0]["expansions"][0]
            loop = rows["selections"][0]["selections"][0]
            price = loop["expansions"][0]["inputs"][1]["constants"]
            self.assertEqual(set(price.values()), set(calls), fields)
            for fee in calls:
                edited = source.replace(f"={fee}", "=13")
                after = request("api", path="lib.vive", source=edited)["fingerprint"]
                self.assertNotEqual(api["fingerprint"], after, (fields, fee))

    def test_default_tuple_fields_keep_earlier_selections_through_a_call(self):
        lib = """codes Original = Fee=11
codes Pick = Fee=13
fragment Price(place dst, n:word)
  dst = dst *% 100 +% n
fragment Iter(place dst, syntax fields)
  static for {fields} in [(Pick,Spare)]
    expand Price(dst,Original::Fee)
fragment Quote(place dst, syntax `name`=Original, syntax fields=({name},Other))
  expand Iter(dst,fields)
fragment Both(place dst, syntax name)
  expand Quote(dst,{name})
  expand Quote(dst,name)
pub fragment Read(place dst, syntax rows=[Once])
  static for _ in rows
    expand Quote(dst)
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  dst = 0\n  expand Read(dst)"
        bare = lib.replace("({name},", "(`name`,")
        both = bare.replace("expand Quote(dst)", "expand Both(dst,Original)")
        default = both.replace("Both(place dst, syntax name)", "Both(place dst, syntax stem, syntax `name`={stem})")
        default = default.replace("Quote(dst,name)", "Quote(dst,`name`)")
        held = lib.replace("syntax fields)", "syntax Original, syntax fields=(Original,Other))")
        held = held.replace("expand Quote(dst)", "expand Iter(dst,{Name})")
        for source, original, updates in ((lib, 11, (17, 11)), (bare, 13, (13, 17)),
                                          (both, 1113, (1713, 1117)), (held, 13, (13, 17)),
                                          (default, 1113, (1713, 1117))):
            before = request("api", path="lib.vive", source=source)["fingerprint"]
            for fee, expected in zip((11, 13), updates):
                edited = source.replace(f"Fee={fee}", "Fee=17")
                run = request("run", path="app.vive", source=app, files={"lib.vive": edited}, entry="run")
                self.assertEqual(run["observation"]["result"], expected)
                after = request("api", path="lib.vive", source=edited)["fingerprint"]
                self.assertEqual(before != after, expected != original)

    def test_supplied_tuple_prices_the_selected_and_independent_catalogs(self):
        lib = """codes Original = Fee=11
codes Pick = Fee=17
codes Spare = Fee=29
fragment Amount(place dst,x:word,y:word)
  dst = 100 *% x +% y
fragment Quote(place dst,syntax prior,syntax names)
  static for {names} in [(Pick,Spare)]
    expand Amount(dst,prior::Fee,{Original}::Fee)
pub fragment Read(place dst)
  expand Quote(dst,Original,(Original,Other))
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)"
        dynamic = lib.replace("Read(place dst)", "Read(place dst,syntax stem=Orig)")
        dynamic = dynamic.replace("(Original,Other)", "({stem}inal,Other)")
        for source in (lib, dynamic, lib.replace("(Original,Other)", "(`Original`,Other)")):
            original = request("api", path="lib.vive", source=source)
            calls = original["templates"]["Read"]["expansions"][0]["selections"][0]["expansions"]
            prices = [[p.get("constants") for p in call["inputs"][1:]] for call in calls]
            self.assertIn([{"Original::Fee": 11}, {"Pick::Fee": 17}], prices)
            for fee, want in ((11, 2117), (17, 1121), (29, 1117)):
                edited = source.replace(f"Fee={fee}", "Fee=21")
                run = request("run", path="app.vive", source=app, files={"lib.vive": edited}, entry="run")
                self.assertEqual(run["observation"]["result"], want)
                review = request("api", path="lib.vive", source=edited)
                self.assertEqual(review["fingerprint"] == original["fingerprint"], fee == 29)

        source = lib.replace("Read(place dst)", "Read(place dst,syntax names=(Original,Other))")
        source = source.replace("Quote(dst,Original,(Original,Other))", "Quote(dst,Original,names)")
        app = app.replace("Read(dst)", "Read(dst,(Other,Original))")
        for fee in (29, 37):
            edited = source.replace("Fee=29", f"Fee={fee}")
            run = request("run", path="app.vive", source=app, files={"lib.vive": edited}, entry="run")
            self.assertEqual(run["observation"]["result"], 1100 + fee)
            review = request("api", path="lib.vive", source=edited)["templates"]["Read"]
            calls = review["expansions"][0]["selections"][0]["expansions"]
            prices = [[p.get("constants") for p in call["inputs"][1:]] for call in calls]
            self.assertIn([{"Original::Fee": 11}, {"Spare::Fee": fee}], prices)

    def test_inputs_given_the_same_name_keep_their_own_edits(self):
        arms = ("a in [x]", "{b} in [y]")
        calls = (
            "static for T in [right]\n    expand Write(left,middle,{T},{T})",
            "static for `T` in [right]\n    expand Write(left,middle,{T},{T})",
            "expand Write(left,middle,`middle`,`middle`)",
        )
        args = ["hex:11", "hex:22", "hex:44"]
        for call in calls:
            for first, second in ((arms[0], "b in [y]"), arms, arms[::-1]):
                source = f"""fragment Write(place x,place y,syntax a,syntax b)
  static expand {first}
    static expand {second}
      {{a}}[0] = 71
pub fn run(edit left:mutbytes,middle:bytes,right:bytes)
  {call}
"""
                run = request("run", path="main.vive", source=source, entry="run", inputs=args)
                self.assertEqual(run["observation"]["mutableBytes"], [[71]])
                other = source.replace("edit left:mutbytes,middle:bytes", "left:bytes,edit middle:mutbytes")
                with self.assertRaisesRegex(Diagnostic, "'left': expected mutbytes"):
                    request("run", path="main.vive", source=other, entry="run", inputs=args)

    def test_a_supplied_column_and_its_default_share_a_binding(self):
        source = """fragment Pick(place dst, syntax col, syntax chosen=col)
  static for col in [1]
    static for {M} in [2]
      dst = col *% 100 +% chosen *% 10 +% {col}
pub fn probe() -> plain wrapped:word
  expand Pick(plain,{M})
  static for spare in [7]
    expand Pick(wrapped,{M})
"""
        run = request("run", path="app.vive", entry="probe", source=source)
        self.assertEqual(run["observation"]["result"], [112, 112])

    def test_review_distinguishes_a_supplied_peer_from_a_column_default(self):
        lib = """codes Fee = First=8 Second=32
type Lane_First = u8
type Lane_Second = f32
fragment Read(place dst,syntax key,fee:word=word(Fee::{key}),width:word=sizeof<Lane_{key}>())
  dst = fee +% width
fragment Pick(place dst,syntax a,syntax b=DEFAULT)
  static for a in [Second]
    expand Read(dst,OPERAND)
pub fragment Quote(place dst)
  expand Pick(dst,ARGS)
"""
        app = "import lib (Quote)\npub fn run() -> dst:word\n  expand Quote(dst)\n"
        for default, args, active in [("a", "First,First", "First"),
                                      ("a", "First", "Second"),
                                      ("{a}", "First", "First")]:
            for operand in ("b", "{b}"):
                with self.subTest(default=default, args=args, operand=operand):
                    source = lib.replace("DEFAULT", default).replace("ARGS", args).replace("OPERAND", operand)
                    out = request("run", path="app.vive", source=app, files={"lib.vive": source}, entry="run")
                    self.assertEqual(out["observation"]["result"], 9 if active == "First" else 36)
                    api = request("api", path="lib.vive", source=source)
                    self.assertEqual(set(api["aliases"]), {"Lane_" + active})
                    changed = request("api", path="lib.vive", source=source.replace("First=8", "First=7"))
                    self.assertEqual(api == changed, active != "First")

    def test_a_bare_public_operand_can_supply_a_private_catalog_suffix(self):
        helper = """codes Book_i = Buy=21
codes Book_j = Buy=22
codes Book_col = Buy=23
pub fragment Read(place dst,syntax book,n:word=word(Book_{book}::Buy))
  dst = n
"""
        provider = """import helper (Read)
codes Book_col = Buy=13
fragment Make(place dst,syntax col)
  static for {col} in [j]
    expand Read(dst,col)
pub fragment Pick(place dst,syntax tree=`i`)
  expand Make(dst,tree)
"""
        app = "import lib (Pick)\npub fn probe() -> n:word\n  expand Pick(n,col)\n"

        def observe(lib, source, expected):
            files = {"helper.vive": source, "lib.vive": lib}
            out = request("run", path="app.vive", source=app, files=files, entry="probe")
            self.assertEqual(out["observation"]["result"], expected)
            return request("api", path="lib.vive", source=lib, files={"helper.vive": source})

        old = observe(provider, helper, 23)
        self.assertNotEqual(old, observe(provider, helper.replace("Buy=23", "Buy=99"), 99))
        self.assertEqual(old, observe(provider.replace("Buy=13", "Buy=99"), helper, 23))

    def test_an_open_column_can_supply_a_helpers_unclaimed_hole(self):
        lib = """bytefields Right_Tag 2 id:u8@0
bytefields Spare_Tag 5 id:u8@0
fragment Read(place dst,syntax {`part`},%s)
  %s
fragment Width(place dst,syntax label,n:word={label}.extent)
  dst = n
fragment Forward(place dst,syntax tag)
  expand Read(dst,{tag})
pub fragment Pick(place dst,syntax `key`=Left)
  static for {key} in [Right]
    expand Forward(dst,{`key`})
"""
        app = "import lib (Pick)\npub fn run() -> n:word\n  expand Pick(n,part)\n"
        for params, body in [("n:word={part}_Tag.extent", "dst = n"),
                             ("syntax kept={part}", "expand Width(dst,{kept}_Tag)")]:
            source = lib % (params, body)
            out = request("run", path="app.vive", source=app, files={"lib.vive": source}, entry="run")
            self.assertEqual(out["observation"]["result"], 2)
            review = request("api", path="lib.vive", source=source)
            self.assertNotEqual(review, request("api", path="lib.vive", source=source.replace("Tag 2", "Tag 3")))
            self.assertEqual(review, request("api", path="lib.vive", source=source.replace("Tag 5", "Tag 6")))

    def test_an_earlier_override_can_enable_a_later_default(self):
        lib = """codes i_Book = Buy=11
codes j_Book = Buy=12
fragment Price(place dst, syntax book, n:word=word({book}_Book::Buy))
  dst = n
fragment Relay(place dst, syntax go, syntax col)
  static for {col} in [j]
    static if go == 1
      expand Price(dst,col)
pub fragment Quote(place dst, syntax ready=0, syntax name=`i`)
  dst = 0
  expand Relay(dst,ready,name)
"""
        app = "import lib (Quote)\npub fn main() -> n:word\n  expand Quote(n,1)\n"

        def pin(body, expected):
            run = request("run", source=app, path="app.vive", files={"lib.vive": body}, entry="main")
            self.assertEqual(run["observation"]["result"], expected)
            return request("api", source=body, path="lib.vive")["fingerprint"]

        shadowed = (lib.replace("syntax go", "syntax {go}")
                    .replace("for {col} in [j]", "for go in [0]")
                    .replace("static if go", "static if {go}"))
        for guarded in (lib, shadowed):
            self.assertNotEqual(pin(guarded, 11), pin(guarded.replace("Buy=11", "Buy=21"), 21))
        fixed = lib.replace("dst,ready,name", "dst,0,name")
        dormant = pin(fixed, 0)
        self.assertEqual(dormant, pin(fixed.replace("Buy=1", "Buy=2"), 0))
        # Even a skipped expansion must resolve its receiver's signature.
        self.assertNotEqual(dormant, pin(fixed.replace("n:word=", "n:u8="), 0))

    def test_a_helper_keeps_the_filtered_row_of_each_call(self):
        source = """codes Labels = small=1 rows=2
codes Reversed = rows=1 small=2
codes Short = idle=1
codes Fee = small=7 rows=5 idle=4
fragment Read(place dst,syntax key,amount:word=word(Fee::{key}))
  dst +%= amount
fragment Second(place dst,syntax index,syntax item)
  static if {index} == 1
    expand Read(dst,item)
fragment Rows(place dst,syntax items,syntax rows=idle)
  static for index,item in items
    expand Second(dst,index,item)
pub fragment Quote(place dst)
  dst = 0
  expand Rows(dst,Labels)
  expand Rows(dst,Reversed)
  expand Rows(dst,Short)
"""
        caller = "import lib (Quote)\npub fn probe() -> dst:word\n  expand Quote(dst)"
        run = request("run", source=caller, path="app.vive", files={"lib.vive": source}, entry="probe")
        self.assertEqual(run["observation"]["result"], 12)

        def pin(provider):
            return request("api", path="lib.vive", source=provider)["fingerprint"]

        original = pin(source)
        self.assertNotEqual(original, pin(source.replace("small=7", "small=9")))
        self.assertNotEqual(original, pin(source.replace("rows=5", "rows=9")))
        self.assertEqual(original, pin(source.replace("idle=4", "idle=9")))

    def test_a_fixed_protected_hole_keeps_its_layout_through_a_helper(self):
        lib = """bytefields Left_Tag 2 id:u8@0
bytefields Right_Tag 3 id:u8@0
fragment Width(place dst,syntax label,n:word={label}.extent)
  dst = n
fragment Name(place dst,syntax part)
  expand Width(dst,{part}_Tag)
fragment Relay(place dst,syntax `key`)
  static for {key} in [Right]
    expand Name(dst,{`key`})
pub fragment Pick(place dst)
  expand Relay(dst,`Left`)
"""
        app = "import lib (Pick)\npub fn run() -> n:word\n  expand Pick(n)\n"
        out = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="run")
        self.assertEqual(out["observation"]["result"], 2)
        review = request("api", path="lib.vive", source=lib)
        self.assertNotEqual(review, request("api", path="lib.vive", source=lib.replace("Tag 2", "Tag 4")))
        self.assertEqual(review, request("api", path="lib.vive", source=lib.replace("Tag 3", "Tag 4")))

    def test_review_follows_a_caller_matching_another_column(self):
        lib = """type First = u8
type Left = u8
type Middle = u16
type Right = u32
type LeftBits = u16
type RightBits = u8
pub fragment Read(place dst,syntax put,syntax T=First)
"""
        rows = """  static for T in [Left]
    static for ({`M`},{`T`}) in [(Middle,Right)]
      static n := T.bit_width
      expand put(dst,word(n))
"""
        casts = """  static for T in [Left]
    static for (word,{Other}) in [(Middle,Right)]
      static for ty in [{T}]
        expand put(dst,word(ty.bit_width))
"""
        nested = """  static for `T` in [Left]
    static for T in [Middle]
      static for {`T`} in [Right]
        static for ty in [{`T`}Bits]
          static n := {T}.bit_width
          expand put(dst,word(n) +% word(ty.bit_width))
"""
        app = """import lib (Read)
fragment Assign(place dst,v:word)
  dst = v
fn measure<U>(x:U):word => sizeof<U>()
fragment Size(place dst,syntax v)
  dst = measure(v)?
pub fn run() -> dst:word
"""
        default = '  expand Read(dst,Assign)'
        loop = '  static for `T` in [Left]\n    expand Read(dst,Assign,%s)'
        for body, aliases, calls in [
            (rows, {'Left', 'Middle', 'Right'}, [(default, 8), (loop % '{`M`}', 16), (loop % '{`T`}', 32)]),
            (casts, {'Left', 'Middle', 'Right'},
             [(default, 8), ('  expand Read(dst,Assign,{Other})', 32), ('  expand Read(dst,Size,word)', 2)]),
            (nested, {'Middle', 'Right', 'LeftBits', 'RightBits'},
             [(default, 24), ('  expand Read(dst,Assign,`T`)', 40)]),
        ]:
            source = lib + body
            api = request('api', path='lib.vive', source=source)
            self.assertEqual(set(api['aliases']), aliases)
            for call, want in calls:
                actual = request('run', path='app.vive', source=app + call, files={'lib.vive': source}, entry='run')
                self.assertEqual(actual['observation']['result'], want)

    def test_review_keeps_the_literal_and_selected_member_in_a_helper_default(self):
        header = """type T = u8
type First = u16
type Right = u32
fragment Give(place dst,syntax key,n:word=word({key}.bit_width))
  dst = n
"""
        slot = """pub fragment Read(place dst,syntax {T}=First)
  static for {T} in [Right]
    expand Give(dst,T)
"""
        row = """pub fragment Read(place dst,syntax T=`T`)
  static for (Key,{T}) in [(First,Right)]
    expand Give(dst,`T`)
"""
        app = 'import lib (Read)\npub fn run() -> dst:word\n'
        override = '  static for {`T`} in [First]\n    expand Read(dst,{`T`})'
        for body, calls in [
            (slot, [('  expand Read(dst)', 8), ('  expand Read(dst,T)', 32)]),
            (row, [('  expand Read(dst)', 32), (override, 8)]),
        ]:
            source = header + body
            api = request('api', path='lib.vive', source=source)
            self.assertLessEqual({'T', 'Right'}, set(api['aliases']))
            for call, want in calls:
                result = request('run', path='app.vive', source=app + call, files={'lib.vive': source}, entry='run')
                self.assertEqual(result['observation']['result'], want)

    def test_review_combines_lexical_and_selected_catalog_members(self):
        header = """codes Book = Item=1 Mail=2
codes Fees = Item=3 Mail=4
fragment Give(place dst,syntax book,syntax item,n:word=word({book}::{item}))
  dst = n
"""
        pairs = """pub fragment Read(place dst,syntax Book=`Book`,syntax Item=`Item`)
  static for (Ledger,{Book}) in [(Base,Fees)]
    static for (Lane,{Item}) in [(Label,Mail)]
      expand Give(dst,`Book`,`Item`)
"""
        single = """pub fragment Read(place dst,syntax Book=Base,syntax `Item`=Label)
  static for {Book} in [Fees]
    static for `Item` in [Mail]
      expand Give(dst,`Book`,Item)
"""
        app = 'import lib (Read)\npub fn run() -> dst:word\n'
        for body, call, before, after in [
            (pairs, '  static for {`Book`} in [Base]\n    expand Read(dst,{`Book`})', 'Mail=2', 'Mail=7'),
            (pairs, '  static for {`Item`} in [Label]\n    expand Read(dst,..,{`Item`})', 'Item=3', 'Item=7'),
            (single, '  expand Read(dst)', 'Item=1', 'Item=7'),
        ]:
            lib = header + body
            report = request('api', path='lib.vive', source=lib)
            source = lib.replace(before, after)
            value = request('run', path='app.vive', source=app + call, files={'lib.vive': source}, entry='run')
            self.assertEqual(value['observation']['result'], 7)
            changed = request('api', path='lib.vive', source=source)
            self.assertNotEqual(report['fingerprint'], changed['fingerprint'])

    def test_a_joined_layout_follows_a_newly_bound_input(self):
        lib = """bytefields Right_Tag 2 item:u8@0
bytefields Fresh_Tag 3 item:u8@0
fragment Put(place dst, syntax label, n:word={label}.extent)
  dst[n] = 77
fragment Read(place dst, syntax name)
  static for name in [Fresh]
    expand Put(dst,{name}_Tag)
fragment Relay(place dst, syntax {key})
  static for {key} in [Right]
    expand Read(dst,{key})
pub fragment Pick(place dst)
  expand Relay(dst,Left)
"""
        caller = """import lib (Pick)
pub fn probe(edit dst:mutbytes)
  expand Pick(dst)
"""

        def run(source, data):
            result = request("run", path="app.vive", source=caller, files={"lib.vive": source},
                             entry="probe", inputs=["hex:" + data])["observation"]
            return result["status"], result["mutableBytes"][0]

        def pin(source):
            return request("api", path="lib.vive", source=source)["fingerprint"]

        self.assertEqual(run(lib, "112233"), ("err", [17, 34, 51]))
        self.assertEqual(run(lib, "11223344"), ("ok", [17, 34, 51, 77]))
        fresh = lib.replace("Fresh_Tag 3", "Fresh_Tag 1")
        self.assertEqual(run(fresh, "112233"), ("ok", [17, 77, 51]))
        self.assertNotEqual(pin(lib), pin(fresh))
        other = lib.replace("Right_Tag 2", "Right_Tag 1")
        self.assertEqual(run(other, "11223344"), ("ok", [17, 34, 51, 77]))
        self.assertEqual(pin(lib), pin(other))

    def test_the_leading_column_supplies_the_file_for_a_joined_layout(self):
        writer = """type Peer_Outer = bytes<u16le>
type Outer_Peer = bytes<u64le>
fragment Put(place data,syntax left,syntax right,offset:word)
  data.{left}_{right}[@offset] = 258
pub fragment Write(place data,syntax T,syntax prior)
  static for (T,`T`) in [(Inner,Peer)]
    expand Put(data,{`T`},prior,0)
    expand Put(data,prior,`T`,2)
"""
        source = """import writer (Write)
type Peer_Outer = bytes<u64be>
type Outer_Peer = bytes<u16be>
pub fn run(edit data:mutbytes):word
  static for {`T`} in [Outer]
    expand Write(data,{`T`},{`T`})
  return 7
"""
        run = request("run", source=source, files={"writer.vive": writer}, path="app.vive",
                      entry="run", inputs=["hex:aaaaaaaaaaaaaaaa"])
        self.assertEqual(run["observation"]["mutableBytes"], [[2, 1, 1, 2, 170, 170, 170, 170]])

    def test_generated_procedures_review_only_layouts_supplied_outside_the_family(self):
        for sibling in (False, True):
            caller = "" if sibling else "type Lane_A = u8[11]\n"
            app = f"import lib (Build)\n{caller}instantiate Build main A\n"
            declaration = "  type Lane_{key} = u8[13]\n" if sibling else ""
            reports = []
            for size in (7, 8):
                lib = f"""type Lane_A = u8[{size}]
pub family Build name key
{declaration}  pub proc name in dst?:word ok = dst err =
    measure: type.size dst Lane_{{key}}
    return ok
  end
"""
                run = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="main")
                self.assertEqual(run["observation"]["result"], 13 if sibling else size)
                reports.append(request("api", path="lib.vive", source=lib)["fingerprint"])
            self.assertEqual(reports[0] == reports[1], sibling)

    def test_a_layout_selected_by_an_operation_word_needs_a_matching_operation(self):
        for op, key in (("key", "size"), ("op", "off")):
            app = f"import lib (Read)\npub fn main() -> dst:word\n  expand Read(dst,{key})\n"
            reports = []
            for size in (7, 8):
                lib = f"""type Lane_size = u8[5]
type Lane_off = u8[{size}]
pub fragment Read(place dst,syntax key,syntax op=size)
  type.{{{op}}}(dst,Lane_{{key}})
"""
                run = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="main")
                self.assertEqual(run["observation"]["result"], size if op == "op" else 5)
                reports.append(request("api", path="lib.vive", source=lib)["fingerprint"])
            self.assertEqual(reports[0] != reports[1], op == "op")

    def test_only_instruction_heads_select_the_second_operand_as_a_layout(self):
        files = {"metrics.vive": "pub fn size(x:word,y:word) -> z:word => x +% y\n"}
        app = "import lib (Probe)\npub fn main() -> dst:word\n  expand Probe(dst,A,size)\n"
        for body, layout in (
            ("match dst\n    0 => type.size(dst,Role_{key})\n    _ => dst = 4", True),
            ("match dst\n    static if true\n      0 => type.{op}(dst,Role_{key})\n      _ => dst = 4", True),
            ("Role_{key} := 5\n  dst = match dst\n    0 => type.{op}(1,Role_{key})\n    _ => 4", False),
            ("Role_{key} := 5\n  expand Read(dst,type.size(1,Role_{key})?)", False),
        ):
            reports = []
            for size in (7, 8):
                lib = f"""import metrics as type
type Role_A = u8[{size}]
fragment Read(place dst,syntax body)
  dst = {{body}}
pub fragment Probe(place dst,syntax key=A,syntax op=align)
  dst = 0
  {body}
"""
                run = request("run", path="app.vive", source=app, files=files | {"lib.vive": lib}, entry="main")
                self.assertEqual(run["observation"]["result"], size if layout else 6)
                reports.append(request("api", path="lib.vive", source=lib, files=files)["fingerprint"])
            self.assertEqual(reports[0] != reports[1], layout)

    def test_a_guarded_static_copy_retains_its_layout_across_a_shadowing_row(self):
        helper = """type true_Size = u8[7]
pub fragment Read(place dst, MODE key)
  BODY
"""
        lib = """import helper (Read)
type true_Size = u8[9]
pub fragment Choose(place dst, syntax gate)
  dst = 0
  static for gate in [0]
    static for (flag,spare) in [({gate},0)]
      static if {flag} == 1
        expand Read(dst,{flag})
"""
        app = """import lib (Choose)
type true_Size = u8[11]
pub fn run() -> dst:word
  static for {`Y`} in [true]
    expand Choose(dst,`Y`)
"""
        copied = lib.replace("static if {flag}", "static prior := flag\n      static active := prior\n      static if active")
        fixed = copied.replace("for gate in [0]", "for {gate} in [0]")
        protected = copied.replace("gate", "`true`").replace("{`true`}", "{true}")
        for invoice, enabled in ((lib, True), (copied, True), (protected, True), (fixed, False)):
            for mode, statement, captured in (
                ("syntax", "dst = sizeof<{key}_Size>()", False),
                ("syntax", "type.size(dst,{key}_Size)", False),
                ("static", "type.size dst {key}_Size", True),
                ("static", "{op}(dst,{key}_Size)", True),
                ("syntax", "static copy := key\n  dst = sizeof<{copy}_Size>()", True),
                ("static", "static for key in [{key}]\n    dst = sizeof<{key}_Size>()", True),
            ):
                grants = []
                for size in (7, 8):
                    body = helper.replace("MODE", mode).replace("BODY", statement).replace("[7]", f"[{size}]")
                    if "{op}" in statement:
                        body = body.replace("static key)", "static key, syntax op=type.size)")
                    files = {"helper.vive": body}
                    got = request("run", path="app.vive", source=app, entry="run", files=files | {"lib.vive": invoice})
                    expected = (size if captured else 11) if enabled else 0
                    self.assertEqual(got["observation"]["result"], expected)
                    grants.append(request("api", source=invoice, path="lib.vive", files=files)["fingerprint"])
                self.assertEqual(grants[0] != grants[1], enabled and captured)

    def test_repeated_rows_keep_the_prices_selected_by_a_protected_input(self):
        lib = """codes Fee_A = L=1 R=3
codes Fee_B = L=2 R=4
fragment Read(place dst, syntax book, syntax labels)
  static for side in labels
    dst = dst *% 10 +% word(Fee_{book}::{side})
fragment Relay(place dst, syntax key)
  static for (key,lane) in [(A,L),(B,R),(A,L),(A,R),(A,L)]
    expand Read(dst,key,[lane])
pub fragment Quote(place dst, syntax name=A)
  dst = 0
  expand Relay(dst,name)
"""
        app = "import lib (Quote)\npub fn main() -> dst:word\n  static for {`Y`} in [B]\n    expand Quote(dst,"
        pins = []
        for body, expected in ((lib, 24242), (lib.replace("L=2", "L=7"), 74747)):
            for term, value in (("B", 14131), ("`Y`", expected)):
                run = request("run", source=app + term + ")\n", path="app.vive", files={"lib.vive": body}, entry="main")
                self.assertEqual(run["observation"]["result"], value)
            pins.append(request("api", path="lib.vive", source=body)["fingerprint"])
        self.assertNotEqual(*pins)

    def test_rebinding_a_column_keeps_both_values_in_its_guard(self):
        app = "import lib (Quote)\npub fn run() -> dst:word\n  expand Quote(dst,Blue)\n"
        relay = ("pub fragment Quote(place dst, syntax color, static start=0)\n"
                 "  expand Inner(dst,{color},start)\n")
        for form, slot, column, current, tail in (
            ("pub fragment Quote", "i", "i", "i", ""),
            ("fragment Inner", "`i`", "{i}", "{`i`}", relay),
        ):
            body = (f"{form}(place dst, syntax kind, static {slot}=0)\n"
                    f"  dst = 0\n  static for {column} in [0 1]\n"
                    f"    static earlier := {column}\n    static {column} := 1\n"
                    f"    static later := {current}\n    static if earlier != later\n"
                    "      dst = dst +% word(Fee_{kind}_{(later)}::At)\n" + tail)
            pins = []
            for amount in (2, 5):
                lib = f"codes Fee_Blue_1 = At={amount}\n" + body
                run = request("run", path="app.vive", source=app, entry="run", files={"lib.vive": lib})
                self.assertEqual(run["observation"]["result"], amount)
                pins.append(request("api", path="lib.vive", source=lib)["fingerprint"])
            self.assertNotEqual(*pins)

    def test_computed_catalog_and_entry_suffixes_follow_each_row(self):
        fixed = ("codes Fee_Blue_0 = At=2\ncodes Fee_Blue_1 = At=3\n"
                 "pub fragment Read(place dst, syntax kind=Blue)\n"
                 "  static n := 0\n  dst = word(Fee_{kind}_{(n)}::At)\n")
        paired = ("codes Fee_Blue_0 = At_0=2 At_1=3\ncodes Fee_Blue_2 = At_1=4\n"
                  "pub fragment Read(place dst, syntax kind, syntax field)\n"
                  "  dst = 0\n  static for i in [0 1]\n    static n := i\n"
                  "    dst = dst +% word(Fee_{kind}_{(n+i)}::{field}_{(i)})\n")
        opened = ("codes Fee_Blue_0 = At=2\n"
                  "pub fragment Read(place dst, syntax kind, syntax column)\n"
                  "  dst = 0\n  static for {column} in [0]\n"
                  "    static n := {column}\n    dst = word(Fee_{kind}_{(n)}::At)\n")
        edits = ((2, 3), (3, 0))
        for body, args, total, changes in (
            (opened, "Blue,key", 2, ((2, 3),)),
            (paired, "Blue,At", 6, edits),
            (fixed, "Blue", 2, edits),
        ):
            app = f"import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,{args})\n"
            pin = request("api", path="lib.vive", source=body)["fingerprint"]
            for amount, delta in changes:
                edited = body.replace(f"={amount}", "=5")
                run = request("run", source=app, path="app.vive", files={"lib.vive": edited}, entry="run")
                self.assertEqual(run["observation"]["result"], total + delta)
                self.assertEqual(request("api", path="lib.vive", source=edited)["fingerprint"] != pin, bool(delta))

    def test_repeated_cells_keep_their_ordinals_in_a_computed_selector(self):
        wire = """codes Fee_0 = Last=1
codes Fee_1 = Last=2
codes Fee_2 = Last=3
fragment Read(place dst,syntax member)
  static for i,key in [One,One,Two]
    dst = word(Fee_{(i)}::{member})
pub fragment Get(place dst)
  expand Read(dst,Last)
"""
        client = "import wire (Get)\npub fn probe() -> dst:word\n  expand Get(dst)\n"
        pins = []
        for value in (3, 8):
            source = wire.replace("Last=3", f"Last={value}")
            run = request("run", path="app.vive", source=client, files={"wire.vive": source}, entry="probe")
            self.assertEqual(run["observation"]["result"], value)
            pins.append(request("api", path="wire.vive", source=source)["fingerprint"])
        self.assertNotEqual(*pins)

    def test_a_priced_list_keeps_the_chosen_column_and_row_order(self):
        pay = """codes Tag = A=19 B=31
pub fragment Charge(place dst,syntax prices)
  dst = 0
  static for (rate,spare) in prices
    dst = dst *% 2 +% word(rate)
"""
        caller = """import pay (Charge)
codes Tag = A=3 B=7 Idle=9
pub fragment Offer(place dst)
  expand Charge(dst,[(Tag::A,Tag::Idle),(Tag::B,Tag::Idle)])
"""
        app = "import lib (Offer)\npub fn run():word\n  dst := 0\n  expand Offer(dst)\n  return dst\n"

        def approval(reader, source, want):
            files = {"pay.vive": reader, "lib.vive": source}
            seen = request("run", path="app.vive", source=app, files=files, entry="run")
            self.assertEqual(seen["observation"]["result"], want)
            return request("api", path="lib.vive", source=source, files={"pay.vive": reader})["fingerprint"]

        step = "fragment Step(place dst,syntax rate)\n  dst = dst *% 2 +% word(rate)\n"
        forwarded = pay.replace("    dst = dst *% 2 +% word(rate)", "    expand Step(dst,..)")
        reverse = caller.replace("(Tag::A,Tag::Idle),(Tag::B,Tag::Idle)",
                                 "(Tag::B,Tag::Idle),(Tag::A,Tag::Idle)")
        for reader in (pay, step + forwarded):
            pin = approval(reader, caller, 13)
            self.assertNotEqual(pin, approval(reader, caller.replace("A=3", "A=5"), 17))
            self.assertNotEqual(pin, approval(reader, reverse, 17))
            self.assertEqual(pin, approval(reader.replace("A=19", "A=15"), caller.replace("Idle=9", "Idle=8"), 13))

        second = pay.replace("(rate,spare)", "idx,rate").replace(
            "    dst = dst *% 2 +% word(rate)", "    static if idx == 1\n      dst = word(rate)")
        plain = caller.replace("[(Tag::A,Tag::Idle),(Tag::B,Tag::Idle)]", "[Tag::A,Tag::B]")
        pin = approval(second, plain, 7)
        self.assertNotEqual(pin, approval(second, plain.replace("B=7", "B=8"), 8))
        self.assertEqual(pin, approval(second, plain.replace("A=3", "A=5"), 7))

    def test_protected_word_and_literal_column_supply_different_default_scopes(self):
        source = """import price (Take)
codes Names = Paid=1 Spare=2
codes Paid = Fee=15
pub fragment Cost(place dst, static id, static other=1)
%s
    expand Take(dst,other)
  static else
    static for {book} in [Paid]
      expand Take(dst,other)
"""
        reader = """codes Paid = Fee=35
codes Spare = Fee=37
fragment Read(place dst, amount:word={book}::Fee)
  dst = amount
pub fragment Take(place dst, static other)
  expand Read(dst)
"""
        client = """import lib (Cost)
pub fn probe() -> dst:word
  expand Cost(dst,%s)
"""

        def pin(lib, price, choice, expected):
            files = {"price.vive": price}
            run = request("run", path="app.vive", source=client % choice,
                          files={**files, "lib.vive": lib}, entry="probe")
            self.assertEqual(run["observation"]["result"], expected)
            return request("api", path="lib.vive", source=lib, files=files)["fingerprint"]

        provider = source % """  static index := id
  static if id == 1
    static index := id * 2
    static {book} := nameof(Names,index)"""
        baseline = pin(provider, reader, "1+0", 37)
        changed = reader.replace("Fee=35", "Fee=39")
        self.assertEqual(baseline, pin(provider, changed, "2", 15))
        self.assertNotEqual(baseline, pin(provider.replace("Fee=15", "Fee=18"), reader, "2", 18))
        self.assertNotEqual(baseline, pin(provider, reader.replace("Fee=37", "Fee=38"), "1", 38))

        variable = provider.replace("id * 2", "id + other")
        baseline = pin(variable, reader, "1,1", 37)
        self.assertNotEqual(baseline, pin(variable, changed, "1,0", 39))

        syntax = provider.replace("static id,", "syntax id,")
        baseline = pin(syntax, reader, "1", 37)
        self.assertNotEqual(baseline, pin(syntax, changed, "1+0", 39))

        direct = source % "  static if id == 1\n    static {book} := nameof(Names,id)"
        baseline = pin(direct, reader, "1", 35)
        self.assertEqual(baseline, pin(direct.replace("Spare=2", "Spare=3"), reader, "1", 35))
        boolean = direct.replace("static id,", "syntax id,").replace("id == 1", "id == 2")
        baseline = pin(boolean, reader, "2", 37)
        self.assertNotEqual(baseline, pin(boolean, changed, "true||false", 39))

        indirect = source % ("  static {book} := nameof(Names,id)\n"
                             "  static live := id == 1\n  static if live == true")
        baseline = pin(indirect, reader, "1", 35)
        self.assertEqual(baseline, pin(indirect, reader.replace("Fee=37", "Fee=38"), "2", 15))

    def test_exported_defaults_can_read_a_private_callers_protected_words(self):
        client = """import price (Take)
codes Names = Paid=1 Spare=2
codes Kinds = Fee=1
fragment Via(place dst,static id)
  static {book} := nameof(Names,id)
  static {charge} := nameof(Kinds,1)
  expand Take(dst)
pub fn probe() -> dst:word
  expand Via(dst,2)
"""
        provider = """codes Paid = Fee=35
codes Spare = Fee=37
codes Dormant = Other=19
fragment Price(place dst,amount:word={book}::Fee)
  dst = amount
pub fragment Take(place dst)
  expand Price(dst)
"""

        def pin(src, result):
            reply = request("run", path="app.vive", source=client,
                            files={"price.vive": src}, entry="probe")
            self.assertEqual(reply["observation"]["result"], result)
            return request("api", path="price.vive", source=src)["fingerprint"]

        direct = provider.split("fragment Price")[0] + """pub fragment Take(place dst,amount:word={book}::Fee)
  dst = amount
"""
        for src in (direct, provider):
            before = pin(src, 37)
            self.assertNotEqual(before, pin(src.replace("Fee=37", "Fee=39"), 39))
            self.assertNotEqual(before, pin(src.replace("Fee=35", "Fee=36"), 37))
            self.assertEqual(before, pin(src.replace("Other=19", "Other=15"), 37))
        both = provider.replace("::Fee", "::{charge}")
        self.assertNotEqual(pin(both, 37), pin(both.replace("Fee=37", "Fee=39"), 39))

        table = """table Spare
  columns Fee:u16 Other:u16
  37 19
pub fragment Take(place dst,amount:word=word({book}::Fee[0]))
  dst = amount
"""
        before = pin(table, 37)
        self.assertNotEqual(before, pin(table.replace("Fee:u16", "Fee:f64"), 37))
        self.assertEqual(before, pin(table.replace("Other:u16", "Other:f64"), 37))


    def test_a_computed_body_selector_keeps_the_callers_rate_and_selected_fee(self):
        pay = """codes Tag = Rate=3
codes Fee = low1=11 low3=31
pub fragment Charge(place dst,syntax stem,static amount=Tag::Rate)
  dst = word(amount) + word(Fee::{stem}{(amount / 2)})
"""
        lib = """import pay (Charge)
codes Tag = Rate=7
pub fragment Offer(place dst)
  expand Charge(dst,low,Tag::Rate)
"""
        app = """import lib (Offer)
pub fn run():word
  dst := 0
  expand Offer(dst)
  return dst
"""

        def price(provider, caller, want):
            files = {"pay.vive": provider}
            r = request("run", path="app.vive", source=app, entry="run",
                        files={**files, "lib.vive": caller})
            self.assertEqual(r["observation"]["result"], want)
            return request("api", path="lib.vive", source=caller, files=files)["fingerprint"]

        pin = price(pay, lib, 38)
        self.assertNotEqual(pin, price(pay.replace("low3=31", "low3=41"), lib, 48))
        self.assertNotEqual(pin, price(pay, lib.replace("Rate=7", "Rate=6"), 37))
        self.assertEqual(pin, price(pay.replace("low1=11", "low1=12"), lib, 38))

        # The helper uses a literal prefix and reads two earlier static words.
        pay = """codes Fee = low3=31 stem3=71
pub fragment Charge(place dst,syntax stem,static amount)
  static price := (`amount` /
    2)
  dst = word(`amount`) + word(Fee::
    stem{(`price`)})
"""
        lib = """import pay (Charge)
codes Tag = Rate=7
pub fragment Offer(place dst,syntax note=unused)
  static rate := Tag::Rate
  expand Charge(dst,
    low,`rate`)
"""
        pin = price(pay, lib, 78)
        self.assertNotEqual(pin, price(pay.replace("stem3=71", "stem3=63"), lib, 70))
        self.assertNotEqual(pin, price(pay, lib.replace("Rate=7", "Rate=6"), 77))
        self.assertEqual(pin, price(pay.replace("low3=31", "low3=41"), lib, 78))

        plain = "pub fragment Charge(place dst,syntax stem,static amount)\n  dst = `amount`\n"
        implicit = lib.replace("static rate", "static `amount`").replace("`rate`", "..")
        for caller in (lib, implicit):
            self.assertNotEqual(price(plain, caller, 7), price(plain, caller.replace("Rate=7", "Rate=6"), 6))

        # A required syntax input copies the same private word through `..`.
        copied = pay.replace("static amount", "syntax amount").replace("`amount`", "amount")
        pin = price(copied, implicit, 78)
        self.assertNotEqual(pin, price(copied.replace("stem3=71", "stem3=63"), implicit, 70))
        self.assertNotEqual(pin, price(copied, implicit.replace("Rate=7", "Rate=6"), 77))

        plain = "pub fragment Charge(place dst,syntax stem,syntax amount)\n  dst = word(amount)\n"
        for term in ("Tag::Rate", "(rate + 0)"):
            caller = lib.replace("`rate`", term)
            self.assertNotEqual(price(plain, caller, 7), price(plain, caller.replace("Rate=7", "Rate=6"), 6))
        default = plain.replace("syntax amount", "syntax amount=5")
        self.assertEqual(price(default, implicit, 5), price(default, implicit.replace("Rate=7", "Rate=6"), 5))
        shadow = plain.replace("  dst = word(amount)", "  static `amount` := 5\n  dst = word(`amount`)")
        self.assertEqual(price(shadow, lib, 5), price(shadow, lib.replace("Rate=7", "Rate=6"), 5))

        loop = """import pay (Charge)
codes Tag = Rate=7
pub fragment Offer(place dst)
  static for k in [Tag::Rate]
    expand Charge(dst,low,`k`)
"""
        self.assertNotEqual(price(plain, loop, 7), price(plain, loop.replace("Rate=7", "Rate=6"), 6))

        relay = "fragment Next(place dst,syntax amount)\n  dst = word(amount)\n"
        relay += plain.replace("dst = word(amount)", "expand Next(dst,..)")
        self.assertNotEqual(price(relay, implicit, 7), price(relay, implicit.replace("Rate=7", "Rate=6"), 6))
        skipped = plain.replace(
            "dst = word(amount)", "static if {stem}\n    dst = word(amount)\n  static else\n    dst = 5")
        disabled = implicit.replace("low,", "false,")
        self.assertEqual(price(skipped, disabled, 5), price(skipped, disabled.replace("Rate=7", "Rate=6"), 5))

        assigned = "codes F_low = N=7\n" + plain.replace(
            "dst = word(amount)", "static price := F_{stem}::N\n  dst = word(price)")
        pin = price(assigned, implicit, 7)
        self.assertNotEqual(pin, price(assigned.replace("N=7", "N=6"), implicit, 6))
        self.assertEqual(pin, price(assigned, implicit.replace("Rate=7", "Rate=6"), 7))

        labels = implicit.split("  expand")[0] + "  static for k in [low,low]\n    expand Charge(dst,{k},..)\n"
        self.assertEqual(price(assigned, labels, 7), price(assigned, labels.replace("Rate=7", "Rate=6"), 7))

        quoted = assigned.replace("syntax stem", "syntax `stem`").replace("F_{stem}", "F_`stem`")
        self.assertNotEqual(price(quoted, implicit, 7), price(quoted.replace("N=7", "N=6"), implicit, 6))

        member = quoted.replace("F_low = N=7", "Fee = pre_low=7").replace("F_`stem`::N", "Fee::pre_`stem`")
        default = """codes Fee = pre_low=7
pub fragment Charge(place dst,syntax `stem`,n:word=word(Fee::pre_`stem`))
  dst = n
"""
        for provider, caller in ((member, implicit), (default, implicit.replace("low,..", "low"))):
            cheaper = provider.replace("low=7", "low=6")
            self.assertNotEqual(price(provider, caller, 7), price(cheaper, caller, 6))
            self.assertNotEqual(request("api", path="pay.vive", source=provider)["fingerprint"],
                                request("api", path="pay.vive", source=cheaper)["fingerprint"])

        # The caller supplies k on both iterations. Reviewing the
        # assigned word again in the inner scope would charge i and j.
        pair = """codes F_i = N=1
codes F_j = N=2
codes F_k = N=3
fragment Next(place dst,syntax rate)
  dst = dst *% 32 +% word(rate)
pub fragment Charge(place dst,syntax T=i)
  static for T in [i,j]
    static rate := F_{T}::N
    expand Next(dst,..)
"""
        bound = """import pay (Charge)
pub fragment Offer(place dst)
  dst = 0
  static for {`T`} in [k]
    expand Charge(dst,`T`)
"""
        pin = price(pair, bound, 99)
        self.assertNotEqual(pin, price(pair.replace("N=3", "N=4"), bound, 132))
        self.assertEqual(pin, price(pair.replace("N=2", "N=8"), bound, 99))

        # The same two fees are selected in reverse order. The amount
        # consumed by the suffix belongs to the helper's own catalog.
        pay = """codes Fee = low0=31 low1=33
codes Tag = Rate=6
pub fragment Charge(place dst,syntax stem,static amount)
  static for i in [0,1]
    dst = word(Fee::{stem}{((Tag::Rate + i) % 2)})
"""
        self.assertNotEqual(price(pay, lib, 33), price(pay.replace("Rate=6", "Rate=7"), lib, 31))

    def test_a_column_named_by_an_earlier_quote_prices_its_new_layout(self):
        provider = """type Outer = bytes<u64be>
type Inner = bytes<u16le>
type Peer = bytes<u16be>
fragment Put(place data,syntax cell)
  data.{cell}[@0] = 258
fragment Select(place data,syntax T)
  static for (T,`T`) in [(Inner,Peer)]
    expand Put(data,T)
pub fragment Use(place data)
  static for `T` in [Outer]
    expand Select(data,`T`)
"""
        client = "import lib (Use)\npub fn main(edit data:mutbytes):word\n  expand Use(data)\n  return 7\n"
        for operand in ("T", "{T}"):
            source = provider.replace("Put(data,T)", f"Put(data,{operand})")
            edit = source.replace("u16le", "u16be")
            pins = []
            for lib, head in ((source, [2, 1]), (edit, [1, 2])):
                run = request("run", path="app.vive", source=client, files={"lib.vive": lib},
                              entry="main", inputs=["hex:aaaaaaaaaaaaaaaa"])
                self.assertEqual(run["observation"]["mutableBytes"], [head + [170] * 6])
                pins.append(request("api", path="lib.vive", source=lib)["fingerprint"])
            self.assertNotEqual(*pins)

    def test_a_private_selector_keeps_the_supplied_member_in_review(self):
        provider = """codes Fees = First=1 Left=2 Right=3 Spare=7
fragment Give(place dst, syntax key, n:word=word(Fees::{key}))
  dst = n
fragment Select(place dst, syntax T, syntax prior)
  static for (T,`T`) in [(Left,Right)]
    expand Give(dst,prior)
pub fragment Read(place dst, syntax member)
  static for `T` in [member]
    expand Select(dst,`T`,member)
"""
        app = 'import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,Spare)'
        for lib in (provider, provider.replace('syntax member)', 'syntax member=First)')):
            reviews = []
            for value in (7, 8):
                body = lib.replace('Spare=7', f'Spare={value}')
                run = request('run', path='app.vive', source=app, files={'lib.vive': body}, entry='run')
                self.assertEqual(run['observation']['result'], value)
                reviews.append(request('api', path='lib.vive', source=body)['fingerprint'])
            self.assertNotEqual(*reviews)

    def test_joined_catalog_repeats_a_piece_beside_another_open_input(self):
        lib = """codes Book_north_west_dark_blue_dark_blue = N=7
pub fragment Read(place dst,syntax area,syntax tag,n:word=word(Book_{area}_{tag}_{tag}::N))
  dst = n
"""
        app = """import lib (Read)
pub fn run() -> dst:word
  expand Read(dst,north_west,dark_blue)
"""

        def review(source):
            return request("api", path="lib.vive", source=source)["fingerprint"]

        split = lib.replace("syntax area,", "syntax zone,syntax area,").replace("{area}", "{zone}_{area}")
        for provider, client in ((lib, app), (split, app.replace("north_west", "north,west"))):
            seen = request("run", path="app.vive", source=client, files={"lib.vive": provider}, entry="run")
            self.assertEqual(seen["observation"]["result"], 7)
            original = review(provider)
            self.assertNotEqual(original, review(provider.replace("N=7", "N=8")))
            self.assertEqual(original, review("codes Book_north_west_dark_blue_light_blue = N=9\n" + provider))

    def test_a_leading_quote_keeps_the_module_that_supplies_the_price(self):
        lib = """codes i_i_Fee = N=1
codes j_j_Fee = N=2
fragment Charge(place dst,syntax name,price:word=word({name}::N))
  dst = price
pub fragment Read(place dst,syntax `T`=i)
  expand Charge(dst,`T`_`T`_Fee)
"""
        app = "import lib (Read)\ncodes i_i_Fee = N=6\npub fn run() -> dst:word\n"
        for arg, price in (("", 1), (",i", 6)):
            got = request("run", path="app.vive", source=app + f"  expand Read(dst{arg})",
                          files={"lib.vive": lib}, entry="run")
            self.assertEqual(got["observation"]["result"], price)
        base = request("api", path="lib.vive", source=lib)["fingerprint"]
        for n in (1, 2):
            edited = request("api", path="lib.vive", source=lib.replace(f"N={n}", "N=3"))
            self.assertEqual(edited["fingerprint"] != base, n == 1)

    def test_a_joined_quote_supplies_the_same_price_piece_at_a_helper(self):
        lib = """codes Fee_i_i = N=1
codes Fee_j_j = N=2
codes Fee_i_j = N=4
fragment Charge(place dst,syntax name,price:word=word({name}::N))
  dst = price
pub fragment Read(place dst,syntax `T`=i)
  expand Charge(dst,Fee_`T`_`T`)
"""

        def review(owner):
            return request("api", path="lib.vive", source=owner)["fingerprint"]

        base = review(lib)
        for arg, price in (("", 1), (",j", 2)):
            app = f"import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst{arg})"
            got = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="run")
            self.assertEqual(got["observation"]["result"], price)
            self.assertNotEqual(base, review(lib.replace(f"N={price}", "N=3")))
        self.assertEqual(base, review(lib.replace("N=4", "N=3")))

    def test_repeated_input_stays_one_choice_through_a_helper(self):
        lib = """type Cost_Left_Left = u8
type Cost_Left_Right = u16
type Cost_Right_Right = u32
fragment Read(place dst, syntax kind, n:word=word({kind}.max))
  dst = n
fragment Pair(place dst, syntax a, syntax b)
  expand Read(dst,Cost_{a}_{b})
pub fragment Price(place dst, syntax name, syntax peer=name)
  expand Pair(dst,name,name)
"""
        def review(source):
            return request("api", path="lib.vive", source=source)["fingerprint"]

        for key in ("name", "`name`"):
            same = lib.replace("name", key)
            independent = same.replace(f"{key},{key})", f"{key},peer)")
            self.assertEqual(review(same), review(same.replace("u16", "u32")))
            self.assertNotEqual(review(same), review(same.replace("u8", "u32")))
            self.assertNotEqual(review(independent), review(independent.replace("u16", "u32")))

    def test_review_keeps_the_fixed_and_selectable_parts_of_a_name(self):
        lib = """type Cost_Now_Then = u16
type Cost_Then_Then = u8
fragment Read(place dst, syntax kind, limit:word=word({kind}.max))
  dst = limit
pub fragment Choose(place dst, syntax name, syntax side, syntax prior={name})
  static for {name} in [prior]
    static for {side} in [Now]
      expand Read(dst,Cost_{side}_{name})
"""
        call = """import lib (Choose)
pub fn run() -> dst:word
  expand Choose(dst,Slot,Slot,Then)
"""
        def value(source, client):
            run = request("run", path="app.vive", source=client, files={"lib.vive": source}, entry="run")
            return run["observation"]["result"]

        def review(source):
            return request("api", path="lib.vive", source=source)["fingerprint"]

        paired = lib.replace("{name} in [prior]\n    static for {side} in [Now]\n      expand",
                             "({name},{side}) in [(prior,Now)]\n    expand")
        for source, client in ((lib, call), (paired, call.replace("Slot,Slot", "Left,Right"))):
            self.assertEqual(value(source, client), 65535)
            self.assertNotEqual(review(source), review(source.replace("u16", "u32")))
            self.assertEqual(review(source), review(source.replace("u8", "u32")))

        protected = lib.replace("syntax name, syntax side", "syntax {name}, syntax {side}")
        self.assertEqual(value(protected, call.replace("Slot,Slot", "Now,Slot")), 255)
        self.assertNotEqual(review(protected), review(protected.replace("u8", "u32")))

    def test_relaying_a_selected_type_leaves_the_dormant_alias_private(self):
        lib = """type Cost_Now = u16
type Cost_Then = u8
fragment Read(place dst, syntax kind, limit:word=word({kind}.max))
  dst = limit
fragment Relay(place dst, syntax label)
  expand Read(dst,Cost_{label})
pub fragment Choose(place dst, syntax name, syntax prior={name})
  static for {name} in [Now]
    expand Relay(dst,{name})
"""
        def review(source):
            return request("api", path="lib.vive", source=source)["fingerprint"]

        closed = review(lib)
        self.assertEqual(closed, review(lib.replace("u8", "u32")))
        self.assertNotEqual(closed, review(lib.replace("u16", "u32")))
        saved = lib.replace("Relay(dst,{name})", "Relay(dst,prior)")
        self.assertNotEqual(review(saved), review(saved.replace("u8", "u32")))

    def test_a_protected_caller_column_can_supply_a_label_or_suffix(self):
        lib = """type Bytes_Other = u8[4]
codes Toll_Other = Rate=2
codes Fees = Other=1
fragment Give(place dst,syntax key,
    n:word=word(Fees::{key}),m:word=word(Toll_{key}::Rate),z:word=sizeof<Bytes_{key}>())
  dst = n +% m +% z
pub fragment Read(place dst,syntax S=Second)
  static for S in [Right]
    expand Give(dst,S)
"""
        call = """import lib (Read)
type Bytes_Other = u8[99]
codes Toll_Other = Rate=99
codes Fees = Other=99
pub fn run() -> dst:word
  static for {`S`} in [Other]
    expand Read(dst,`S`)
"""
        def value(source):
            run = request('run', path='app.vive', source=call, files={'lib.vive': source}, entry='run')
            return run['observation']['result']

        self.assertEqual(value(lib), 7)
        before = request('api', path='lib.vive', source=lib)
        for original, edit in [('Other=1', 'Other=2'), ('Rate=2', 'Rate=3'), ('[4]', '[5]')]:
            source = lib.replace(original, edit)
            self.assertEqual(value(source), 8)
            after = request('api', path='lib.vive', source=source)
            self.assertNotEqual(before['fingerprint'], after['fingerprint'])

    def test_an_open_list_default_reads_the_nearest_marked_column(self):
        def shop(*columns, param='', caller='{T}', items='items'):
            decl = 'syntax ' + param + ',' if param else ''
            rows = [f'static for {column} in [Fresh]' for column in columns]
            rows.extend([f'static for item in {items}', 'expand Price(dst,item)'])
            body = '\n'.join('  ' * i + row for i, row in enumerate(rows, 1))
            return f"""codes Old = N=2
codes Fresh = N=3
fragment Price(place dst,syntax key,n:word=word({{key}}::N))
  dst = n
fragment Select(place dst,{decl}syntax items=[{{T}}])
{body}
pub fragment Quote(place dst)
  static for {caller} in [Old]
    expand Select(dst)
"""

        def promise(text):
            return request('api', path='lib.vive', source=text)['fingerprint']

        call = "import lib (Quote)\npub fn run() -> dst:word\n  expand Quote(dst)\n"
        sibling = 'codes Spare = N=4\n' + shop('{K}', param='K={T}', caller='({T},{Old})')
        sibling = sibling.replace('in [Old]', 'in [(Old,Spare)]').replace('items=[{T}]', 'items=[{Old}]')
        paired = shop('L', param='K={T},syntax L=K').replace('items=[{T}]', 'items=[({T},`T`)]')
        for lib, selected, unused in [
            (shop('T'), 2, 3),
            (shop('{T}'), 3, 2),
            (shop('T', items='[{T}]'), 3, 2),
            (shop('K', param='K=T'), 2, 3),
            (shop('K', param='K=T', caller='other'), 3, 2),
            (shop('K', param='K={T}'), 3, 2),
            (shop('K', param='K={T}').replace('Select(dst)', 'Select(dst,{T})'), 2, 3),
            ('codes T = N=1\n' + shop('T', caller='T').replace('Select(dst)', 'Select(dst,[`T`])'), 1, 2),
            (shop('{L}', param='K=T,syntax L=K'), 3, 2),
            (shop('{L}', param='K=T,syntax L={K}'), 2, 3),
            (shop('K', param='K={T}').replace('items=[{T}]', 'items=[K]'), 3, 2),
            (sibling, 4, 3),
            (sibling.replace('items=[{Old}]', 'items=[{K}]'), 2, 3),
            (paired.replace('for item in', 'for (item,other) in'), 3, 2),
            (shop('{K}', param='K=T'), 3, 2),
            (shop('{K}', param='{K}=T'), 2, 3),
            (shop('{K}', param='`K`=T'), 3, 2),
            (shop('K', '{K}', param='`K`=T'), 2, 3),
        ]:
            run = request('run', path='app.vive', source=call, files={'lib.vive': lib}, entry='run')
            self.assertEqual(run['observation']['result'], selected)
            base = promise(lib)
            self.assertNotEqual(base, promise(lib.replace(f'N={selected}', 'N=9')))
            self.assertEqual(base, promise(lib.replace(f'N={unused}', 'N=9')))

    def test_a_marked_caller_column_can_choose_a_private_catalog(self):
        lib = """codes Book_j = Value=2
codes Book_k = Value=3
codes Book_m = Value=4
fragment Step(place dst,syntax key,n:word=word(Book_{key}::Value))
  dst = n
fragment Select(place dst,syntax S)
  static for `T` in [j]
    static for S in [k]
      expand Step(dst,{`T`})
pub fragment Read(place dst,syntax choice=Z)
  expand Select(dst,choice)
"""
        app = """import lib (Read)
pub fn probe() -> dst:word
  static for {`T`} in [m]
    expand Read(dst,`T`)
"""
        run = request('run', path='app.vive', source=app, files={'lib.vive': lib}, entry='probe')
        self.assertEqual(run['observation']['result'], 4)
        first = request('api', path='lib.vive', source=lib)['fingerprint']
        changed = request('api', path='lib.vive', source=lib.replace('Value=4', 'Value=5'))
        self.assertNotEqual(first, changed['fingerprint'])

    def test_a_public_input_can_select_a_helper_through_a_private_column(self):
        lib = """codes Fee = first=2 left=3 third=4 unused=5
fragment Read(place dst,syntax key,n:word=word(Fee::{key}))
  dst = n
fragment Choose(place dst,syntax T,syntax P)
  static for {P} in [left]
    static for T in [third]
      expand Read(dst,first)
pub fragment Quote(place dst,syntax X)
  static for X in [first]
    expand Choose(dst,`X`,X)
"""
        caller = "import lib (Quote)\npub fn probe() -> dst:word\n  expand Quote(dst,first)\n"
        def review(source):
            return request('api', path='lib.vive', source=source)['fingerprint']

        copied = lib.replace('syntax X)', 'syntax seed, syntax X={seed})')
        copied = copied.replace('for X in', 'for {X} in').replace('dst,`X`,X', 'dst,{X},X')
        column = copied.replace('syntax seed, syntax X={seed}', 'syntax X')
        marked = caller.replace('expand Quote(dst,first)', 'static for `P` in [third]\n    expand Quote(dst,{`P`})')
        for source, app in ((lib, caller), (lib.replace('syntax X)', 'syntax X=third)'), caller),
                            (copied, caller.replace('first', 'third')), (column, marked)):
            run = request('run', path='app.vive', source=app, files={'lib.vive': source}, entry='probe')
            self.assertEqual(run['observation']['result'], 3)
            self.assertNotEqual(review(source), review(source.replace('left=3', 'left=9')))
            self.assertEqual(review(source), review(source.replace('unused=5', 'unused=6')))

    def test_a_guarded_helper_reads_only_its_selected_pair(self):
        source = """codes T = N=1
codes Old = N=2
codes Fresh = N=3
codes Spare = N=4
fragment Get(place dst,syntax a,syntax b)
  dst = dst *% 100 +% word({a}::N) *% 10 +% word({b}::N)
fragment Enter(place dst,syntax K=T,syntax L={K},syntax items=[(0,{T},`T`),(1,Spare,Spare)])
  static for {L} in [Fresh]
    static for (q,item,peer) in items
      static if q == 0
        expand Get(dst,item,peer)
      static else
        dst = dst +% 10
pub fragment Choose(place dst)
  dst = 0
  static for {T} in [Old]
    expand Enter(dst)
"""
        call = "import lib (Choose)\npub fn run() -> dst:word\n  expand Choose(dst)\n"
        cells = '[(0,{T},`T`),(1,Spare,Spare)]'
        inline = source.replace(',syntax items=' + cells, '').replace(' in items', ' in ' + cells)
        for definition, selected in [(source, 2), (inline, 3)]:
            for row, result, used in [(0, selected * 10 + 11, [1, selected]), (1, 1044, [4]), (2, 20, [])]:
                lib = definition.replace("q == 0", f"q == {row}")
                run = request("run", path="app.vive", source=call, files={"lib.vive": lib}, entry="run")
                self.assertEqual(run["observation"]["result"], result)
                base = request("api", path="lib.vive", source=lib)["fingerprint"]
                for price in (1, 2, 3, 4):
                    edited = request("api", path="lib.vive", source=lib.replace(f"N={price}", "N=9"))
                    self.assertEqual(edited["fingerprint"] != base, price in used)

    def test_a_helper_reviews_the_cell_that_supplied_its_lexical_name(self):
        caller = "import lib (Quote)\npub fn probe() -> dst:word\n  dst = 0\n  expand Quote(dst)\n"
        reader = """codes Fee = first=2 left=3 third=4
type Lane_first = u16
type Lane_left = u8
type Lane_third = u32
pub fragment Read(place dst,syntax key,n:word=word(Fee::{key}),w:word=sizeof<Lane_{key}>())
  dst = dst +% n +% w
"""
        lib = """import reader as h
fragment Choose(place dst,syntax T,syntax P)
  static for {P} in [left]
    static for T in [third]
      expand h.Read(dst,first)
pub fragment Quote(place dst)
  static for {X} in [first]
    expand Choose(dst,{X},X)
"""
        quoted = lib.replace("for {P}", "for P").replace("for {X}", "for X")
        quoted = quoted.replace("Choose(dst,{X},X)", "Choose(dst,`X`,X)")
        multiple = quoted.replace("[third]", "[third,left]")
        component = quoted.replace("[first]", "[`first`]").replace("Read(dst,first)", "Read(dst,`first`)")
        protected = component.replace("for P", "for {P}").replace("for T", "for {T}")

        def review(owner, provider):
            return request('api', path='lib.vive', source=owner, files={'reader.vive': provider})['fingerprint']

        def observe(owner, provider, expected, buyer=caller):
            run = request('run', path='app.vive', source=buyer, entry='probe',
                          files={'lib.vive': owner, 'reader.vive': provider})
            self.assertEqual(run['observation']['result'], expected)
            return review(owner, provider)

        supplied = """import reader as h
codes Labels = first=1
fragment Rows(place dst,syntax cells,syntax first=third)
  static for key in {cells}
    expand h.Read(dst,key)
pub fragment Quote(place dst)
  expand Rows(dst,[first])
"""
        named = supplied.replace("[first]", "Labels")
        body = reader.split('pub fragment')[0] + """pub fragment Read(place dst,syntax key)
  dst = word(Fee::{key}) +% sizeof<Lane_{key}>()
"""
        cases = ((lib, reader, 2, 4, 4), (quoted, reader, 4, 3, 8), (multiple, reader, 4, 2, 12),
                 (supplied, reader, 2, 4, 4), (named, reader, 2, 4, 4),
                 (component, body, 4, 2, 8), (protected, body, 4, 2, 8),
                 (protected, body.replace('syntax key', 'syntax `key`'), 4, 2, 8))
        for owner, provider, selected, dormant, value in cases:
            base = observe(owner, provider, value)
            self.assertNotEqual(base, review(owner, provider.replace(f"={selected}", "=9")))
            self.assertEqual(base, review(owner, provider.replace(f"={dormant}", "=9")))
            self.assertNotEqual(base, review(owner, provider.replace("u16" if selected == 2 else "u32", "u64")))

        owner = protected.replace("fragment Choose", "codes first = N=12\nfragment Choose")
        provider = "codes first = N=2\n" + body.replace("Fee::{key}", "key::N")
        copy = provider.replace("syntax key)", "syntax key,syntax next=key)")
        copy = copy.replace("Lane_{key}", "Lane_{next}")
        cases = ((provider, 16, 'u32', 'u16'), (copy, 16, 'u32', 'u16'),
                 (copy.replace("next=key", "next={key}"), 14, 'u16', 'u32'))
        for source, value, active, dormant in cases:
            base = observe(owner, source, value)
            self.assertNotEqual(base, review(owner.replace("N=12", "N=13"), source))
            self.assertNotEqual(base, review(owner, source.replace(active, "u64")))
            self.assertEqual(base, review(owner, source.replace("N=2", "N=3").replace(dormant, "u64")))

        owner = owner.replace('N=12', 'N=2\ncodes third = N=4')
        forwarded = reader.split('pub fragment')[0] + """fragment Jump(place dst,syntax tag)
  dst = dst +% word({tag}::N) *% 10 +% sizeof<Lane_{tag}>()
pub fragment Read(place dst,syntax key,syntax next={key})
  dst = (word({next}::N) *% 10 +% sizeof<Lane_{next}>()) *% 100
  expand Jump(dst,{next})
"""
        base = observe(owner, forwarded, 2244)
        for value in ('N=2', 'N=4'):
            self.assertNotEqual(base, review(owner.replace(value, 'N=8'), forwarded))
        for width in ('u16', 'u32'):
            self.assertNotEqual(base, review(owner, forwarded.replace(width, 'u64')))
        self.assertEqual(base, review(owner, forwarded.replace('Lane_left = u8', 'Lane_left = u64')))

        siblings = reader.split('pub fragment')[0] + """fragment Jump(place dst,syntax tag)
  dst = dst *% 100 +% word(tag::N) *% 10 +% sizeof<Lane_{tag}>()
fragment Step(place dst,syntax phase,syntax saved={phase},syntax next={saved})
  expand Jump(dst,{next})
pub fragment Read(place dst,syntax key,syntax next={key})
  expand Step(dst,next)
  expand Step(dst,{next})
"""
        base = observe(owner, siblings, 2224)
        for width in ('u16', 'u32'):
            self.assertNotEqual(base, review(owner, siblings.replace(width, 'u64')))

        owner = owner.replace('Quote(place dst)', 'Quote(place dst,syntax first=third)')
        copied = reader.split('pub fragment')[0] + """fragment Jump(place dst,syntax key,syntax leaf=key)
  dst = word({key}::N) *% 10 +% sizeof<Lane_{leaf}>()
pub fragment Read(place dst,syntax key)
  expand Jump(..)
"""
        for source in (copied, copied.replace('Jump(..)', 'Jump(dst,key)')):
            base = observe(owner, source, 44)
            self.assertNotEqual(base, review(owner.replace('N=4', 'N=8'), source))
            self.assertNotEqual(base, review(owner, source.replace('u32', 'u64')))

        both = copied.replace("sizeof<Lane_{leaf}>()", "word(key::N)")
        base = observe(owner, both, 42)
        for value in ("N=2", "N=4"):
            self.assertNotEqual(base, review(owner.replace(value, "N=8"), both))

        unused = reader.split('pub fragment')[0] + """fragment Jump(place dst,syntax key)
  dst = word(key::N) *% 10 +% sizeof<Lane_{key}>()
pub fragment Read(place dst,syntax key,syntax next={key})
  expand Jump(..)
"""
        disabled = unused + "  static if 1 == 0\n    expand Jump(dst,next)\n"
        derived = disabled.replace("next={key})", "next={key},syntax dot=.,syntax gap={dot}{dot},syntax args=gap)")
        for source in (unused, disabled, derived.replace("Jump(..)", "Jump(args)")):
            base = observe(owner, source, 24)
            self.assertEqual(base, review(owner.replace('N=4', 'N=9'), source))
            self.assertNotEqual(base, review(owner, source.replace('u32', 'u64')))

        offer = protected.replace('Quote(place dst)', 'Quote(place dst,syntax X=first)')
        buyer = caller.replace('Quote(dst)', 'Quote(dst,`X`)')
        widths = reader.split('pub fragment')[0] + """pub fragment Read(place dst,syntax key)
  static for i in [left]
    dst = sizeof<Lane_{key}>()
"""
        mixed = widths.replace("type Lane_", "type Lane_left_").replace("sizeof<Lane_", "sizeof<Lane_{i}_")
        for source in (widths, mixed):
            base = observe(offer, source, 4, buyer)
            self.assertNotEqual(base, review(offer, source.replace('u32', 'u64')))
        shadowed = widths.replace('for i', 'for {key}')
        base = observe(offer, shadowed, 1, buyer)
        self.assertEqual(base, review(offer, shadowed.replace('u32', 'u64')))

        computed = """type Lane_first_1 = u16
type Lane_left_1 = u8
type Lane_third_1 = u32
type Lane_third_2 = u64
pub fragment Read(place dst,syntax key,syntax index=0)
  dst = sizeof<Lane_{key}_{(index+1)}>()
"""
        bias = 'codes Bias = N=0\n' + computed.replace('index=0', 'index=Bias::N')
        for source in (computed, bias):
            base = observe(offer, source, 4, buyer)
            self.assertNotEqual(base, review(offer, source.replace('u32', 'u16')))
            self.assertEqual(base, review(offer, source.replace('u64', 'u16')))
        changed = observe(offer, bias.replace('N=0', 'N=1'), 8, buyer)
        self.assertNotEqual(review(offer, bias), changed)

        forwarded = """import reader as h
codes Bias = N=0
pub fragment Quote(place dst,syntax index=Bias::N)
  static for i in [index]
    expand h.Read(dst,third,i)
"""
        other = caller.replace('Quote(dst)', 'Quote(dst,1)')
        base = observe(forwarded, computed, 4)
        self.assertNotEqual(base, observe(forwarded, computed.replace('u64', 'u16'), 2, other))

    def test_a_forwarded_amount_keeps_its_member_and_field_roles(self):
        lib = """codes West columns cost:u8 fee:u8
  Low 2 3
  High 3 2
type Lane_22 = u8
type Lane_23 = u16
type Lane_32 = u32
type Lane_33 = u64
fragment Width(place dst,syntax n)
  dst = sizeof<Lane_{(n)}>()
fragment Read(place dst,syntax x,syntax y,syntax k=West::{x}.cost,syntax l=West::{y}.fee)
  expand Width(dst,k*10+l)
pub fragment Quote(place dst,syntax Part=Low,syntax Next=Low)
  static for Part in [High]
    static for Next in [High]
      expand Read(dst,Part,Next)
"""
        app = """import lib (Quote)
pub fn probe() -> dst:word
  static for {`Part`} in [Low]
    static for {`Next`} in [High]
      expand Quote(dst,`Part`,`Next`)
"""

        def read(src, result, caller=app):
            got = request('run', path='app.vive', source=caller, files={'lib.vive': src}, entry='probe')
            self.assertEqual(got['observation']['result'], result)
            return request('api', path='lib.vive', source=src)['fingerprint']

        direct = lib.replace("expand Read(dst,Part,Next)",
                             "dst = sizeof<Lane_{(West::{Part}.cost*10+West::{Next}.fee)}>()")
        pin = read(direct, 1)
        self.assertNotEqual(pin, read(direct.replace("Low 2 3", "Low 3 3"), 4))
        self.assertNotEqual(pin, read(direct.replace("Lane_22 = u8", "Lane_22 = u64"), 8))
        protected = direct.replace("syntax Part=", "syntax `Part`=").replace("for Part in", "for `Part` in")
        self.assertNotEqual(read(protected, 1), read(protected.replace("Lane_22 = u8", "Lane_22 = u64"), 8))
        shared = direct.replace("West::{Next}", "West::{Part}")
        self.assertEqual(read(shared, 2), read(shared.replace("Lane_22 = u8", "Lane_22 = u64"), 2))

        mixed = lib.split("fragment Width")[0] + """type Lane_12 = u8
type Lane_13 = u16
fragment Read(place dst,syntax x,syntax y,syntax z,syntax k=(West::{x}.{z}*10+West::{y}.fee))
  dst = sizeof<Lane_{(k)}>()
pub fragment Quote(place dst,syntax Part=Low,syntax Next=Low,syntax Col=fee)
  static for Part in [High]
    static for Next in [High]
      static for Col in [cost]
        expand Read(dst,Part,Low,Col)
"""
        buyer = app.replace("{`Next`} in [High]", "{`Col`} in [mask]").replace(",`Next`)", ",Low,`Col`)")
        changed = mixed.replace("Lane_12 = u8", "Lane_12 = u32")
        self.assertNotEqual(read(mixed, 1, buyer), read(changed, 4, buyer))

        relay = direct.replace("pub fragment Quote", "fragment Pick") + """pub fragment Quote(place dst,syntax Part=Low,syntax Next=Low)
  expand Pick(dst,{Part},{Next})
"""
        buyer = app.replace("Part", "P").replace("Next", "Q")
        pin = read(relay, 1, buyer)
        self.assertNotEqual(pin, read(relay.replace("Low 2 3", "Low 3 3"), 4, buyer))
        self.assertNotEqual(pin, read(relay.replace("Lane_22 = u8", "Lane_22 = u32"), 4, buyer))

        pair = lib.replace('syntax n)', 'syntax a,syntax b)').replace('(n)', '(a*10+b)')
        pair = pair.replace('Width(dst,k*10+l)', 'Width(dst,k,l)')
        supplied = pair.replace('Width(dst,k,l)', 'Width(dst,West::{x}.cost,West::{y}.fee)')
        buyer = app.replace("[Low]", "[High.mask]").replace("[High]", "[Low.fee]")
        quoted = lib.replace("expand Read(dst,Part,Next)",
                             "expand Width(dst,West::{Part}*10+West::{Next})")
        quoted = quoted.replace("Part", "`Part`").replace("Next", "`Next`")
        for src in (direct, lib, supplied, quoted):
            whole = src.replace(".cost", "").replace(".fee", "")
            pin = read(whole, 2, buyer)
            self.assertNotEqual(pin, read(whole.replace("Lane_23 = u16", "Lane_23 = u32"), 4, buyer))
            same = whole.replace("West::{Next}", "West::{Part}").replace("West::{y}", "West::{x}")
            same = same.replace("West::{`Next`}", "West::{`Part`}")
            pin = read(same, 1, buyer)
            self.assertEqual(pin, read(same.replace("Lane_23 = u16", "Lane_23 = u32"), 1, buyer))

        for src in (lib, pair, supplied):
            self.assertNotEqual(read(src, 1), read(src.replace('Lane_22 = u8', 'Lane_22 = u32'), 4))
            shared = src.replace('West::{y}', 'West::{x}')
            # The default can name the second column Low. That column
            # supplies High while the first protected column supplies Low.
            renamed = src.replace("Read(dst,Part,Next)", "Read(dst,Part,Low)")
            buyer = app.replace(",`Next`)", ")")
            changed = renamed.replace("Lane_22 = u8", "Lane_22 = u32")
            self.assertNotEqual(read(renamed, 1, buyer), read(changed, 4, buyer))
            literal = src.replace("West::{y}.fee", "West::Low.fee")
            single = "codes East columns cost:u8\n  Low 2\n" + shared.replace("West::{x}.cost", "East::{x}.cost")
            single = single.replace("Part in [High]", "Part in [Low]")
            for source in (shared, literal, single):
                pin = read(source, 2)
                self.assertEqual(pin, read(source.replace('Lane_22 = u8', 'Lane_22 = u32'), 2))
                self.assertNotEqual(pin, read(source.replace('Lane_23 = u16', 'Lane_23 = u32'), 4))

    def test_each_catalog_in_an_arithmetic_argument_keeps_its_scope(self):
        lib = """import reader as h
codes West = Low=2 High=3
pub fragment Quote(place dst,syntax Part=Low)
  static for Part in [High]
    expand h.Read(dst,West,Part)
"""
        reader = """codes West = Low=6 High=7
type Lane_10 = u8
type Lane_12 = u16
type Lane_16 = u32
type Lane_18 = u64
fragment Width(place dst,syntax k)
  dst = sizeof<Lane_{(k*2)}>()
pub fragment Read(place dst,syntax book,syntax pick)
  expand Width(dst,West::Low+{book}::{pick})
"""
        app = """import lib (Quote)
pub fn probe() -> dst:word
  static for {`Part`} in [Low]
    expand Quote(dst,`Part`)
"""
        grouped = reader.replace("West::Low+{book}::{pick}", "(West::Low+{book}::{pick})")
        for src, result in ((reader, 1), (grouped, 4)):
            files = {'reader.vive': src}
            got = request('run', path='app.vive', source=app, files={**files, 'lib.vive': lib}, entry='probe')
            self.assertEqual(got['observation']['result'], result)
            pin = request('api', path='lib.vive', source=lib, files=files)['fingerprint']
            files['reader.vive'] = src.replace('High=7', 'High=0')
            self.assertEqual(pin, request('api', path='lib.vive', source=lib, files=files)['fingerprint'])

    def test_a_protected_label_selects_a_layout_in_each_guarded_catalog(self):
        lib = """codes West = Common=0 Red=1
codes East = Common=3 Blue=2
type Lane_1 = u8
type Lane_2 = u16
type Lane_3 = u32
type Lane_4 = u64
fragment Read(place dst,syntax book,syntax slot,syntax on,syntax tag)
  static for tag in [Common]
    static if {slot} == {on}
      dst = sizeof<Lane_{({book}::{tag}+1)}>()
pub fragment Choose(place dst,syntax on=0,syntax label=Common)
  dst = 0
  static for (book,slot) in [(West,0),(East,1)]
    expand Read(dst,{book},{slot},on,label)
"""
        api = request("api", path="lib.vive", source=lib)
        self.assertEqual(set(api["aliases"]), {"Lane_1", "Lane_2", "Lane_3", "Lane_4"})
        for slot, label, width in [(0, "Red", 2), (1, "Blue", 4)]:
            client = f"""import lib (Choose)
pub fn probe() -> dst:word
  static for {{`label`}} in [{label}]
    expand Choose(dst,{slot},`label`)
"""
            run = request("run", path="app.vive", source=client, files={"lib.vive": lib}, entry="probe")
            self.assertEqual(run["observation"]["result"], width)
        edited = request("api", path="lib.vive", source=lib.replace("Blue=2", "Blue=0"))
        self.assertNotEqual(api["fingerprint"], edited["fingerprint"])
        # A differently named caller column survives braced forwarding.
        braced = lib.replace("on,label)", "on,{label})")
        caller = """import lib (Choose)
pub fn probe() -> dst:word
  static for {`other`} in [Blue]
    expand Choose(dst,1,`other`)
"""
        forwarded = request("api", path="lib.vive", source=braced)
        self.assertEqual(forwarded["aliases"], api["aliases"])
        run = request("run", path="app.vive", source=caller, files={"lib.vive": braced}, entry="probe")
        self.assertEqual(run["observation"]["result"], 4)

    def test_a_protected_caller_selects_the_amount_in_a_private_layout(self):
        lib = """codes West = Low=2 High=3
type Lane_1 = u8
type Lane_3 = u16
type Lane_4 = u32
fragment Jump(place dst,syntax k)
  dst = sizeof<Lane_{(k+1)}>()
pub fragment Quote(place dst,syntax Part=Low)
  static for Part in [High]
    expand Jump(dst,West::{Part})
"""
        caller = """import lib (Quote)
pub fn probe() -> dst:word
  static for {`Part`} in [Low]
    expand Quote(dst,`Part`)
"""
        default = lib.replace("syntax k)", "syntax label,syntax k=West::{label})")
        default = default.replace("Jump(dst,West::{Part})", "Jump(dst,Part)")

        def read(source, expected, app=caller):
            got = request('run', path='app.vive', source=app, files={'lib.vive': source}, entry='probe')
            self.assertEqual(got['observation']['result'], expected)
            return request('api', path='lib.vive', source=source)['fingerprint']

        grouped = default.replace("West::{label}", "((West::{label}))")
        for source in (lib, default, grouped):
            pin = read(source, 2)
            self.assertNotEqual(pin, read(source.replace('u16', 'u64'), 8))
            self.assertNotEqual(pin, read(source.replace('Low=2', 'Low=0'), 1))
            self.assertEqual(pin, read(source.replace('u8', 'u64'), 2))

        body = lib.replace("expand Jump(dst,West::{Part})", "dst = sizeof<Lane_{(West::{Part}+1)}>()")
        count = caller.split("  static for")[0] + "  expand Quote(dst,*.len)\n"
        for src in (lib, default, body):
            limited = src.replace("High=3", "High=5 Spare=70\ntype Lane_6 = u8")
            self.assertEqual(read(limited, 2), read(limited.replace("Lane_4 = u32", "Lane_4 = u64"), 2))
            free = limited.replace("  static for Part in [High]\n  ", "")
            pin = read(free, 4, count)
            self.assertNotEqual(pin, read(free.replace("Lane_4 = u32", "Lane_4 = u64"), 8, count))

        mask = default.replace("Low=2 High=3", "Low=1 High=2").replace("Lane_4", "Lane_5")
        mask = mask.replace("West::{label}", "West::{label}.mask")
        fee = default.replace("West = Low=2 High=3", "West columns fee:u8 cost:u8\n  Low 2 6\n  High 3 7")
        fee = fee.replace("West::{label}", "West::{label}.fee,syntax copy=k").replace("(k+1)", "(copy+1)")
        for source in (mask, fee):
            pin = read(source, 2)
            self.assertNotEqual(pin, read(source.replace("u16", "u64"), 8))
            self.assertEqual(pin, read(source.replace("Lane_1 = u8", "Lane_1 = u64"), 2))

        # A relay can forward the protected column under the name of
        # another public input. An unrelated field still stays private.
        relay = "fragment Via(place dst,syntax x,syntax y)\n  expand Jump(dst,x,y)\n"
        swapped = fee.replace("syntax label,", "syntax Part,syntax Next,").replace("{label}", "{Next}")
        swapped = swapped.replace("pub fragment Quote(", relay + "pub fragment Quote(")
        swapped = swapped.replace("Part=Low)", "Part=Low,syntax Next=Low)").replace("Jump(dst,Part)", "Via(dst,Next,Part)")
        self.assertEqual(read(swapped, 2), read(swapped.replace("Low 2 6", "Low 2 9"), 2))

        pin = read(fee, 2)
        self.assertEqual(pin, read(fee.replace("Low 2 6", "Low 2 9"), 2))
        self.assertNotEqual(pin, read(fee.replace("Low 2 6", "Low 0 6"), 1))

        operand = """import lib (Quote)
codes Spare columns fee:u8
  X 1
pub fn probe() -> dst:word
  expand Quote(dst,Low.cost+Spare::X)
"""
        # This protected binder leaves the plain public operand free.
        whole = fee.replace("for Part in", "for `Part` in").replace("Low 2 6", "Low 2 1")
        self.assertNotEqual(read(whole, 2, operand), read(whole.replace("Low 2 1", "Low 2 2"), 4, operand))

        explicit = default.replace("Jump(dst,Part)", "Jump(dst,Part,(West::High))")
        pin = read(explicit, 4)
        self.assertEqual(pin, read(explicit.replace("u16", "u64"), 4))
        self.assertNotEqual(pin, read(explicit.replace("u32", "u64"), 8))

        repeated = lib.replace("Lane_1", "Lane_5").replace("(k+1)", "(k+l-1)")
        repeated = repeated.replace("syntax k)", "syntax k,syntax l)")
        repeated = repeated.replace("West::{Part}", "West::{Part},West::{Part}")
        pin = read(repeated, 2)
        self.assertEqual(pin, read(repeated.replace("u32", "u64"), 2))
        high = caller.replace("[Low]", "[High]")
        self.assertNotEqual(pin, read(repeated.replace("u8", "u64"), 8, high))

    def test_a_local_column_completes_a_forwarded_layout_name(self):
        lib = """type Book_Fresh_T = u16
type Book_Fresh_Y = u32
fragment Get(place dst,syntax tag,syntax code)
  static for v in tag
    dst = sizeof<{code}_{v}>()
fragment Enter(place dst,static q,syntax K={T})
  static for K in [Fresh]
    static if q == 1
      expand Get(dst,[T],Book_{T})
pub fragment Choose(place dst,static q=1)
  dst = 0
  static for {T} in [Old]
    expand Enter(dst,q)
"""
        caller = 'import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst)\n'
        run = request('run', path='app.vive', source=caller, files={'lib.vive': lib}, entry='probe')
        self.assertEqual(run['observation']['result'], 2)

        def review(source):
            return request('api', path='lib.vive', source=source)['fingerprint']

        base = review(lib)
        self.assertNotEqual(base, review(lib.replace('u16', 'u64')))
        self.assertEqual(base, review(lib.replace('u32', 'u64')))

    def test_independent_inputs_keep_their_own_member_and_layout(self):
        caller = "import lib (Quote)\npub fn probe() -> dst:word\n  expand Quote(dst)\n"
        for a, b, operand, args in (("{T}", "T", "{P}", "P,T"), ("`T`", "P", "{T}", "T,T")):
            lib = f"""codes Fee = T=3 Left=5 Right=7
type Lane_T = u16
fragment Read(place dst,syntax key,n:word=word(Fee::{{key}}),w:word=sizeof<Lane_{{key}}>())
  dst = n +% w
fragment Choose(place dst,syntax T,syntax P)
  static for {a} in [Left]
    static for {b} in [Right]
      expand Read(dst,{operand})
pub fragment Quote(place dst)
  expand Choose(dst,{args})
"""
            base = request('api', path='lib.vive', source=lib)['fingerprint']
            for owner, value in ((lib, 5), (lib.replace('T=3', 'T=13'), 15),
                                 (lib.replace('Left=5 Right=7', 'Left=15 Right=17'), 5)):
                run = request('run', path='app.vive', source=caller, files={'lib.vive': owner}, entry='probe')
                self.assertEqual(run['observation']['result'], value)
                self.assertEqual(request('api', path='lib.vive', source=owner)['fingerprint'] == base, value == 5)

    def test_protected_syntax_keeps_its_column_in_composed_defaults(self):
        source = """codes i_Fee = Amount=7
codes j_Fee = Amount=9
type Cell_i = u8
type Cell_j = u16
fragment Apply(place dst,syntax {key},
    n:word=word({key}_Fee::Amount),m:word=Cell_{key}.bit_width)
  dst = n +% m
fragment Relay(place dst,syntax name)
  expand Apply(dst,name)
pub fragment Give(place dst)
  static for col in [i]
    static for {col} in [j]
      expand Relay(dst,col)
"""
        def review(text):
            return request('api', path='lib.vive', source=text)['fingerprint']

        distinct = source.replace('for col in', 'for `col` in').replace('Relay(dst,col)', 'Relay(dst,{`col`})')
        plain = source.replace('syntax {key}', 'syntax key')
        protected = plain.replace('syntax name)', 'syntax {name})').replace('Apply(dst,name)', 'Apply(dst,{name})')
        caller = "import lib (Give)\npub fn probe() -> dst:word\n  expand Give(dst)\n"
        for lib in (source, distinct, plain, protected):
            result = request('run', path='main.vive', source=caller, files={'lib.vive': lib}, entry='probe')
            self.assertEqual(result['observation']['result'], 15)
            base = review(lib)
            self.assertEqual(review(lib.replace('=9', '=8').replace('= u16', '= u32')), base)
            self.assertNotEqual(review(lib.replace('=7', '=8')), base)
            self.assertNotEqual(review(lib.replace('= u8', '= u16')), base)

        public = plain.split('pub fragment Give')[0] + """pub fragment Give(place dst,syntax col=i)
  static for {col} in [j]
    expand Relay(dst,col)
"""
        base = review(public)
        self.assertNotEqual(review(public.replace('=7', '=8')), base)
        self.assertEqual(review(public.replace('=9', '=8')), base)
        self.assertNotEqual(review(public.replace('= u16', '= u32')), base)
        override = caller.replace('pub fn', 'codes j_Fee = Amount=13\npub fn').replace('Give(dst)', 'Give(dst,j)')
        result = request('run', path='main.vive', source=override, files={'lib.vive': public}, entry='probe')
        self.assertEqual(result['observation']['result'], 29)

        quoted = 'codes col = Amount=11\n' + source.replace('Relay(dst,col)', 'Apply(dst,`col`)')
        quoted = quoted.replace('Cell_{key}.bit_width', 'word({key}::Amount)')
        row = request('api', path='lib.vive', source=quoted)['templates']['Give']
        while 'selections' in row:
            row = row['selections'][0]
        defaults = row['expansions'][0]['inputs'][-2:]
        self.assertEqual([x['default'] for x in defaults], ['word(j_Fee::Amount)', 'word(`col`::Amount)'])
        for edit in ['=9', '=11']:
            self.assertNotEqual(review(quoted), review(quoted.replace(edit, '=8')))

    def test_a_rebound_name_keeps_its_type_scope_and_the_helpers_catalog(self):
        cells = """type Right = u8[64]
codes Fees = Right=2 S=17
fragment Apply(place dst,syntax key,n:word=word(Fees::{key}),m:word=sizeof<{key}>())
  dst = n +% m
pub fragment Relay(place dst,syntax item)
  static for {item} in [Pick]
    expand Apply(dst,item)
"""
        lib = """import cells (Relay)
type Right = u8[4]
type S = u8[9]
pub fragment Read(place dst,syntax S=Second)
  static for S in [Right]
    expand Relay(dst,S)
"""
        call = """import lib (Read)
pub fn run() -> dst:word
  static for {`S`} in [Other]
    expand Read(dst,{`S`})
"""

        def observe(source, helper):
            files = {'cells.vive': helper}
            report = request('api', path='lib.vive', source=source, files=files)
            run = request('run', path='app.vive', source=call, entry='run', files={**files, 'lib.vive': source})
            return run['observation']['result'], report['fingerprint']

        literal = lib.replace('Relay(dst,S)', 'Relay(dst,`S`)')
        self.assertEqual(observe(literal, cells)[0], 26)
        plain = cells.replace("for {item}", "for item")
        value, review = observe(literal, plain)
        self.assertEqual(value, 26)
        self.assertEqual(observe(literal, plain.replace("Right=2", "Right=3")), (value, review))
        raised, changed = observe(literal, plain.replace("S=17", "S=18"))
        self.assertEqual(raised, 27)
        self.assertNotEqual(changed, review)

        value, review = observe(lib, cells)
        self.assertEqual(value, 6)
        self.assertEqual(observe(lib, cells.replace('[64]', '[65]')), (value, review))
        for outer, inner in [(lib.replace('[4]', '[5]'), cells), (lib, cells.replace('Right=2', 'Right=3'))]:
            result, edited = observe(outer, inner)
            self.assertEqual(result, 7)
            self.assertNotEqual(edited, review)

    def test_private_columns_can_supply_different_parts_of_a_default(self):
        client = 'import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)\n'
        columns = """codes First = T=7 Right=81
codes Alt = T=82 Right=83
fragment Give(place dst,syntax book,syntax item,n:word=word({book}::{item}))
  dst = n
pub fragment Read(place dst)
  static for {`T`} in [Right]
    static for ({`AltKey`},S) in [(Alt,First)]
      expand Give(dst,S,T)
"""
        earlier = """codes Fees = First=7 Right=81
fragment Give(place dst,n:word)
  dst = n
pub fragment Read(place dst)
  static for {T} in [First]
    static for (T,{Other}) in [(Left,Right)]
      static count := Fees::{T}
      expand Give(dst,word(count))
"""
        mixed = """codes T = Price=7
codes Right = Price=81
type Bytes_Right = u8[2]
fragment Give(place dst,syntax {key},n:word=word({key}::Price),m:word=sizeof<Bytes_{key}>())
  dst = n +% m
pub fragment Read(place dst)
  static for T in [First]
    static for ({T},_,_) in [(Right,Left,Left)]
      expand Give(dst,`T`)
"""

        def observe(lib):
            value = request('run', source=client, path='app.vive', entry='run', files={'lib.vive': lib})
            return value['observation']['result'], request('api', source=lib, path='lib.vive')['fingerprint']

        for lib, expected in [(columns, 7), (earlier, 7), (mixed, 9)]:
            value, review = observe(lib)
            self.assertEqual(value, expected)
            self.assertEqual(observe(lib.replace('=81', '=91')), (value, review))
            for old, new in [('=7', '=8'), ('[2]', '[3]')]:
                if old in lib:
                    result, edited = observe(lib.replace(old, new))
                    self.assertEqual(result, expected + 1)
                    self.assertNotEqual(edited, review)

    def test_one_default_can_read_columns_that_share_a_caller_name(self):
        price = 'n:word=word({book}::{item})'
        plain = 'syntax book,syntax item,' + price
        slots = 'syntax {book},syntax {item},' + price
        size = 'syntax {book},syntax item,n:word=sizeof<{book}_{item}>()'
        for inputs, declaration, params, rows, args, call in [
            (plain, 'codes A = Price=7\ncodes B = Price=9', '`S`,syntax T=`S`',
             '`S` in [A]\n    static for T in [B]', '{S},Price', '{T}'),
            (plain, 'codes Ink_Left = Price=7', 'T=First,syntax S=Second',
             'T in [Left]\n    static for {S} in [Ink_{First}]', '{S},Price', 'First,Second'),
            (plain, 'codes Ink_Chosen = Left=7', 'T=First,syntax {S}=Second',
             '{`T`} in [Left]\n    static for ({S},{`S`}) in [(End,Ink_{T})]', '{`S`},{`T`}', 'Chosen,Pick'),
            (plain, 'codes Left = Price=3\ncodes End = Price=7', 'T=First,syntax S=Second',
             '{T} in [Left]\n    static for (S,{Other}) in [(End,Right)]', 'S,Price', 'Pick,Pick'),
            (plain, 'codes Left = Right=7', '{S}=Second', '({S},{`S`}) in [(Left,Right)]', '{S},{`S`}', 'Right'),
            (slots, 'codes Left = End=7', 'T=First,syntax {S}=Second',
             '{`T`} in [Left]\n    static for ({S},S) in [(End,T)]', 'S,T', '{`T`},{`T`}'),
            (size, 'type Left_Front = u8[7]', 'T=First,syntax `S`=Second',
             '({`T`},T) in [(Front,Left)]\n    static for ({`S`},S) in [(End,`Pick`)]', '{`S`},{`T`}', 'End,End'),
        ]:
            source = f"""{declaration}
fragment Give(place dst,{inputs})
  dst = n
pub fragment Read(place dst,syntax {params})
  static for {rows}
      expand Give(dst,{args})
"""
            client = f'import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,{call})\n'
            reviews = []
            for value, lib in [(7, source), (8, source.replace('7', '8'))]:
                run = request('run', path='app.vive', source=client, files={'lib.vive': lib}, entry='run')
                self.assertEqual(run['observation']['result'], value)
                reviews.append(request('api', path='lib.vive', source=lib)['fingerprint'])
            self.assertNotEqual(*reviews)

    def test_a_static_binding_can_read_an_input_and_a_selected_column(self):
        def check(definition, body, app):
            reviews = []
            for n in (8, 16):
                labels = ' '.join(f'M{i}' for i in range(n))
                source = definition.format(n=n, labels=labels) + body
                run = request('run', source=app, files={'lib.vive': source}, entry='run', path='app.vive')
                self.assertEqual(run['observation']['result'], n)
                reviews.append(request('api', source=source, path='lib.vive')['fingerprint'])
            self.assertNotEqual(*reviews)
            return reviews[0]

        for definition, params, rows, term, call in [
            ('type Bytes_First_Left = u{n}', 'T=First',
             '(`Alt`,{T}) in [(Front,Left)]\n    static for ({`Key`},S) in [(End,T)]',
             'Bytes_{S}_{T}.bit_width', None),
            ('codes End = T={n}', '`T`=First,syntax `S`=Second',
             '(`T`,T) in [(Front,Left)]\n    static for ({`S`},{Slot}) in [(End,T)]', '{`S`}::`T`',
             '  static for (`T`,`S`) in [(First,Second)]\n    expand Read(dst,`S`,`T`)'),
            ('type First_First = range<0,{n},u16>', 'T=First', '{S} in [T]',
             '{T}_{S}.max.bits', None),
            ('type Bytes_Second_Second = u{n}', 'T=First', '(`T`,{`S`}) in [(Left,Pick)]',
             'Bytes_{T}_{S}.bit_width', '  static for (T,S) in [(First,Second)]\n    expand Read(dst,S)'),
            ('type Front = u{n}\ntype Pick = u32', '`T`=First', '(`T`,T,`S`) in [(Front,Left,Pick)]',
             '`T`.bit_width', '  static for `S` in [Second]\n    expand Read(dst,`S`)'),
            ('type Front = u32\ntype Pick = u{n}', '`T`=First', '(`T`,T,`S`) in [(Front,Left,Pick)]',
             '`S`.bit_width', '  static for `S` in [Second]\n    expand Read(dst,`S`)'),
            ('codes First_First = {labels}', 'T=First', '{S} in [T]',
             '{S}_{T}::*.len', None),
            ('codes First_First = Price={n}', '`T`=First', '{S} in [`T`]',
             '{S}_{`T`}::Price', None),
            ('codes T = T=7\ncodes Second = T={n}', 'T=First,syntax `S`=Second',
             '(`T`,{T},{S}) in [(Front,Left,{`T`})]', '{`S`}::T', None),
            ('type S = u{n}', 'T=`S`',
             '({`T`},T) in [(Front,Left)]\n    static for S in [End]', '`S`.bit_width', None),
            ('type Bytes_T_Left = u{n}', '`T`=T,syntax `S`=S',
             '({`Alt`},T) in [(Front,Left)]\n    static for ({`Other`},S) in [(End,`T`)]',
             'Bytes_{S}_{T}.bit_width', None),
            ('type Front = u{n}', 'T=Right,syntax S=Right',
             '({T},{`Alt`}) in [(Front,Left)]\n    static for (S,{Other}) in [(End,`First`)]',
             '{T}.bit_width', None),
            ('codes Front = Front={n} End=33', 'T=Right,syntax S=Right',
             '({T},{`Alt`}) in [(Front,Left)]\n    static for (S,{Other}) in [(End,`First`)]',
             '{T}::{T}', None),
            ('codes Front = Front=33 End={n}', 'T=Right,syntax S=Right',
             '({T},{`Alt`}) in [(Front,Left)]\n    static for (S,{Other}) in [(End,`First`)]',
             '{T}::{S}', None),
        ]:
            body = f"""
fragment Give(place dst,n:word)
  dst = n
pub fragment Read(place dst,syntax {params})
  static for {rows}
      static count := {term}
      expand Give(dst,word(count))
"""
            app = 'import lib (Read)\npub fn run() -> dst:word\n' + (call or '  expand Read(dst)')
            before = check(definition, body, app)
            if term == '{S}_{T}::*.len':
                self.assertEqual(before, check('codes Other_Second = Extra\n' + definition, body, app))
            if call is None:
                helper = body.replace('pub fragment Read', 'fragment Nested')
                nested = helper + 'pub fragment Read(place dst)\n  expand Nested(dst)\n'
                before = check(definition, nested, app)
                if term in ('{T}::{S}', '{T}::{T}'):
                    self.assertEqual(before, check(definition + ' Left=22', nested, app))

        forwarded = """
fragment Give(place dst,n:word)
  dst = n
fragment Nested(place dst,syntax `T`=First)
  static for {`T`} in [Pick]
    static count := `S`.bit_width
    expand Give(dst,word(count))
pub fragment Read(place dst,syntax {`key`})
  expand Nested(dst,{`key`})
"""
        check('type Pick = u{n}', forwarded, 'import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,`S`)')

        family = """
pub family Read name T=First
  static for `S` in [T]
    static count := Pair_{S}_{T}::Fee
    pub fn {name}(v:word[Pair_{S}_{T}::Size]):word => word(count) +% v[0]
"""
        app = 'import lib (Read)\ninstantiate Read selected\npub fn run():word => selected([0])?'
        before = check('codes Pair_First_First = Fee={n} Size=1', family, app)
        lib = 'codes Pair_First_First = Fee=8 Size=2' + family
        self.assertNotEqual(before, request('api', source=lib, path='lib.vive')['fingerprint'])
        with self.assertRaisesRegex(Diagnostic, 'requires 2 positional elements'):
            request('run', source=app, files={'lib.vive': lib}, entry='run', path='app.vive')

    def test_review_of_independent_defaults_keeps_both_prices_in_each_row(self):
        source = """codes Fees = A=1 B=2 C=3 D=4 East=10 West=11 North=12 South=13
fragment Count(place out,syntax a,syntax b,syntax c,syntax d,
    w:word=word(Fees::{a}),x:word=word(Fees::{b}),y:word=word(Fees::{c}),z:word=word(Fees::{d}))
  out = w +% x +% y +% z
pub fragment Read(place out,syntax A=`A`,syntax B=`B`,syntax C=`C`,syntax D=`D`)
  static for (Alpha,{A}) in [(E,East)]
    static for (Beta,{B}) in [(W,West)]
      static for (Gamma,{C}) in [(N,North)]
        static for (Delta,{D}) in [(S,South)]
          expand Count(out,`A`,`B`,`C`,`D`)
"""
        report = request('api', source=source, path='lib.vive')['templates']['Read']
        while 'selections' in report:
            report = report['selections'][0]
        prices = {v for use in report['expansions'] for v in use.get('constants', {}).values()}
        self.assertEqual(prices, {1, 2, 3, 4, 10, 11, 12, 13})
        for inputs, expected in [('', 46), (',A,B,C,D', 10)]:
            app = f'import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst{inputs})'
            run = request('run', path='app.vive', source=app, files={'lib.vive': source}, entry='run')
            self.assertEqual(run['observation']['result'], expected)

    def test_one_name_tuple_can_supply_a_forwarded_column(self):
        library = """codes Fee_right = right=5
codes Unused = right=9
fragment Price(place dst, syntax xs)
  static for (book,label) in {xs}
    dst = word(Fee_{book}::{label})
fragment Inner(place dst, syntax {`rows`}=left)
  static for {rows} in [rows]
    static for {`rows`} in [right]
      expand Price(dst,[(rows,`rows`)])
pub fragment Read(place dst, syntax alias)
  expand Inner(dst,{alias})
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,(rows))"
        pin = request("api", path="lib.vive", source=library)["fingerprint"]
        for fee in (5, 9):
            source = library.replace(f"right={fee}", "right=7")
            result = request("run", path="app.vive", source=app, files={"lib.vive": source}, entry="run")
            self.assertEqual(result["observation"]["result"], 7 if fee == 5 else 5)
            self.assertEqual(request("api", path="lib.vive", source=source)["fingerprint"] != pin, fee == 5)

    def test_tuple_columns_must_be_distinct_after_substitution(self):
        source = """fragment Enter(place dst,syntax {K})
  static for (T,{K}) in [(2,3)]
    dst = word(T) *% 10 +% word({K})
pub fn run() -> dst:word
  expand Enter(dst,Other)
"""
        run = request('run', path='app.vive', source=source, entry='run')
        self.assertEqual(run['observation']['result'], 23)
        with self.assertRaisesRegex(Diagnostic, 'duplicate family parameter'):
            request('run', path='app.vive', source=source.replace('Other', 'T'), entry='run')

    def test_review_keeps_columns_that_are_distinct_after_substitution(self):
        for row, term, aliases, result in [
            ('(Key,`T`) in [(Left,Right)]', 'Key.bit_width + `T`.bit_width', {'Left', 'Right'}, 24),
            ('Key, `T` in [Right]', '`T`.bit_width', {'Right'}, 16),
        ]:
            source = f"""type Left = u8
type Right = u16
record Limits max:word derive copy forget
fragment Assign(place out,x:word)
  out = x
pub fragment Read(place dst, `T`:Limits)
  static for {row}
    static k := {term}
    expand Assign(dst,k)
"""
            api = request('api', path='app.vive', source=source)
            self.assertEqual(set(api['aliases']), aliases)
            client = source + 'pub fn run() -> dst:word\n  x := Limits(17)\n  expand Read(dst,x)'
            self.assertEqual(request('run', path='app.vive', source=client, entry='run')['observation']['result'], result)
            wider = source.replace('Right = u16', 'Right = u32')
            self.assertNotEqual(request('api', path='app.vive', source=wider)['fingerprint'], api['fingerprint'])

    def test_forwarded_type_and_catalog_cells_keep_distinct_origins(self):
        link = """type T = f64
codes C columns cells:u8
  Item 20
pub fragment Link(place dst,syntax pick,syntax batch)
  static for t p in batch
    expand pick(dst,{t}.from_bits,{p}::Item.cells)
"""
        src = """import link (Link)
type T = f32
codes C columns cells:u8
  Item 4
pub fragment Use(place dst,syntax pick,syntax `T`=C,syntax rows=[T `T`])
  expand Link(dst,pick,rows)
"""
        def api(body, provider=link):
            return request('api', path='wire.vive', source=body, files={'link.vive': provider})

        before = api(src)
        self.assertEqual(set(before.get('aliases', {})), {'T'})
        self.assertNotEqual(before, api(src.replace('f32', 'f64')))
        self.assertNotEqual(before, api(src.replace('Item 4', 'Item 9')))
        self.assertEqual(before, api(src, link.replace('Item 20', 'Item 22')))

    def test_type_cells_keep_their_suppliers_in_statement_rows(self):
        helper = """type Key = u16
pub fragment Width(place dst,syntax t,syntax batch=[t])
"""
        wire = """import helper (Width)
type Key = u8
pub fragment Give(place dst,syntax K=Key)
  expand Width(dst,K)
"""
        app = 'import wire (Give)\npub fn main() -> dst:word\n  expand Give(dst)'
        rows = [(f'  static for v in {cells}\n    dst = v.bit_width', bits)
                for cells, bits in (('batch', 8), ('[t]', 8), ('[Key]', 16))]
        rows.append(('  static for Key in [u64]\n    static for v in batch\n      dst = v.bit_width', 8))
        for body, bits in rows:
            files = {'helper.vive': helper + body}
            api = request('api', path='wire.vive', source=wire, files=files)
            self.assertEqual(set(api.get('aliases', {})), {'Key'} if bits == 8 else set())
            result = request('run', path='app.vive', source=app, files={**files, 'wire.vive': wire}, entry='main')
            self.assertEqual(result['observation']['result'], bits)

    def test_an_overridable_list_cell_keeps_the_default_layout_owner(self):
        source = """bytefields T_Tag 2 tag:u8@0
bytefields Old_Tag 4 tag:u8@0
fragment Read(place dst,syntax key)
  dst = {key}_Tag.extent
fragment Enter(place dst,syntax T,syntax items)
  static for item in items
    expand Read(dst,item)
pub fragment Choose(place dst,syntax offer=T)
  expand Enter(dst,Old,[offer])
"""
        call = """import lib (Choose)
bytefields Old_Tag 7 tag:u8@0
pub fn probe() -> dst:word
  expand Choose(dst)
"""
        for caller, expected in ((call, 2), (call.replace("Choose(dst)", "Choose(dst,Old)"), 7)):
            result = request('run', path='app.vive', source=caller, files={'lib.vive': source}, entry='probe')
            self.assertEqual(result['observation']['result'], expected)
        old = request('api', path='lib.vive', source=source)
        self.assertNotEqual(old, request('api', path='lib.vive', source=source.replace("2 tag", "9 tag")))
        self.assertEqual(old, request('api', path='lib.vive', source=source.replace("4 tag", "9 tag")))

    def test_a_forwarded_cell_and_a_hole_keep_their_own_suppliers(self):
        lib = """import helper (Enter)
bytefields T 2 tag:u8@0
bytefields Old 4 tag:u8@0
pub fragment Choose(place dst,syntax offer=T)
  expand Enter(dst,Old,[offer,{role}])
"""
        helper = """bytefields Fresh 6 tag:u8@0
fragment Get(place dst,syntax q)
  dst = dst *% 16 +% q.extent
pub fragment Enter(place dst,syntax T,syntax items)
  static for {role} in [T]
    static for item in items
      expand Get(dst,item)
"""
        call = "import lib (Choose)\npub fn probe() -> dst:word\n  dst = 0\n  expand Choose(dst)"

        def review(src, reader):
            return request('api', path='lib.vive', source=src, files={'helper.vive': reader})

        for reader, last in ((helper, 4), (helper.replace('[T]', '[Fresh]'), 6)):
            files = {'lib.vive': lib, 'helper.vive': reader}
            result = request('run', path='app.vive', source=call, files=files, entry='probe')
            self.assertEqual(result['observation']['result'], 2 * 16 + last)
            old = review(lib, reader)
            edits = {2: review(lib.replace('2 tag', '9 tag'), reader),
                     4: review(lib.replace('4 tag', '9 tag'), reader),
                     6: review(lib, reader.replace('6 tag', '9 tag'))}
            self.assertEqual({size for size, view in edits.items() if view != old}, {2, last})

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
                self.assertEqual(set(view['aliases']), {alias})
                run = request('run', path='lib.vive', source=sender, files=files, entry='run')
                self.assertEqual(run['observation']['result'], bits)

    def test_a_forwarded_list_can_select_the_callers_catalog_and_type(self):
        lib = """codes New_Row = Fee=41
type New_RowT = u8[53]
fragment Read(place dst,syntax cells)
  static for id in cells
    dst = word({id}_Row::Fee) *% 100 +% sizeof<{id}_RowT>()
pub fragment Enter(place dst,syntax list,syntax {item}=item)
  static for {item} in list
    static for {item} in [Fresh]
      expand Read(dst,[`Slot`])
"""
        app = """import lib (Enter)
codes New_Row = Fee=14
type New_RowT = u8[24]
pub fragment Quote(place dst,syntax price)
  dst = 0
  expand Enter(dst,[New],{price})
"""
        client = 'import app (Quote)\npub fn probe() -> dst:word\n  expand Quote(dst,`Slot`)'

        def review(app, lib, expected):
            files = {'app.vive': app, 'lib.vive': lib}
            run = request('run', path='main.vive', source=client, files=files, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            return request('api', path='app.vive', source=app, files={'lib.vive': lib})['fingerprint']

        pin = review(app, lib, 1424)
        self.assertNotEqual(pin, review(app.replace('=14', '=38'), lib, 3824))
        self.assertNotEqual(pin, review(app.replace('[24]', '[32]'), lib, 1432))
        self.assertEqual(pin, review(app, lib.replace('[53]', '[16]'), 1424))

    def test_a_list_and_a_layout_prefix_keep_their_original_row(self):
        source = """bytefields Lane_A_X 1 id:u8@0
bytefields Lane_A_Y 2 id:u8@0
bytefields Lane_A_label 3 id:u8@0
bytefields Lane_B_X 4 id:u8@0
bytefields Lane_B_Y 5 id:u8@0
bytefields Lane_B_label 6 id:u8@0
fragment Take(place dst,n:word)
  dst = 10 *% dst +% n
fragment Read(place dst,syntax cells,syntax book)
  static for v in cells
    expand Take(dst,Lane_{book}_{v}.extent)
pub fragment Choose(place dst)
  dst = 0
  static for (code,label,live) in [(A,X,0),(B,Y,1)]
"""
        app = 'import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst)'

        def review(call, expected, layouts):
            lib = source + call
            run = request('run', source=app, path='app.vive', files={'lib.vive': lib}, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            view = request('api', source=lib, path='lib.vive')
            self.assertEqual({t['name'] for t in view['byteLayouts']}, layouts)
            return view

        view = review('    expand Read(dst,[label],code)', 15, {'Lane_A_X', 'Lane_B_Y'})
        reads = view['templates']['Choose']['selections'][0]['expansions']
        self.assertEqual([r['selections'][0]['expansions'][0]['references'] for r in reads],
                         [['Lane_A_X'], ['Lane_B_Y']])
        review('    static if 2 == 2\n      expand Read(dst,[label],code)',
               15, {'Lane_A_X', 'Lane_B_Y'})
        review('    static if 2 == 3\n      dst = 999\n    static else\n      expand Read(dst,[label],code)',
               15, {'Lane_A_X', 'Lane_B_Y'})
        review('    static if {live} == 1\n      expand Read(dst,[label,`label`],code)',
               56, {'Lane_B_Y', 'Lane_B_label'})
        review('    static if {live} == 1\n      static for phase in [1,2]\n'
               '        expand Read(dst,[label],code)', 55, {'Lane_B_Y'})

    def test_a_selected_row_keeps_earlier_words_from_each_iteration(self):
        lib = """bytefields Lane_A_X_1 3 tag:u8@0
bytefields Lane_B_X_0 4 tag:u8@0
bytefields Lane_B_Y_0 7 tag:u8@0
bytefields Lane_B_Y_1 8 tag:u8@0
fragment Add(place dst,n:word)
  dst = 10 *% dst +% n
fragment Read(place dst,syntax cells,syntax book,syntax phase)
  static for v in cells
    expand Add(dst,Lane_{book}_{v}_{phase}.extent)
pub fragment Choose(place dst)
  dst = 0
  static for n in [0,1]
    static for (code,label,live) in [(A,X,0),(B,Y,1)]
      static if {live} == 1
        static z := {n}
        expand Read(dst,[label],code,z)
"""
        app = 'import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst)'

        def review(lib, expected):
            run = request('run', source=app, path='app.vive', files={'lib.vive': lib}, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            return request('api', source=lib, path='lib.vive')['fingerprint']

        pin = review(lib, 78)
        self.assertNotEqual(pin, review(lib.replace('Lane_B_Y_0 7', 'Lane_B_Y_0 9'), 98))
        self.assertEqual(pin, review(lib.replace('Lane_B_X_0 4', 'Lane_B_X_0 9'), 78))

    def test_a_list_preserves_the_columns_used_by_a_helper_default(self):
        lib = """codes Spare = Fee=17
fragment Charge(place dst,syntax left,syntax rows,syntax right,n:word=word({left}_{right}::Fee))
  dst = dst *% 100 +% n
  static if 0 == 1
    static for id in rows
      dst = word({id}::Fee)
pub fragment Read(place dst,syntax list,syntax {item})
  static for ({item},tag) in list
    static for {item} in [Fresh]
      expand Charge(dst,{Slot},[Spare],tag)
"""
        app = """import lib (Read)
codes Old_A = Fee=11
codes New_B = Fee=14
pub fragment Quote(place dst,static enabled,syntax price=Slot)
  dst = 0
  static if enabled == 1
    expand Read(dst,[(Old,A),(New,B)],{price})
"""
        client = 'import app (Quote)\npub fn probe() -> dst:word\n  expand Quote(dst,1,`Slot`)'

        def review(app, lib, expected):
            files = {'app.vive': app, 'lib.vive': lib}
            run = request('run', path='main.vive', source=client, files=files, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            return request('api', path='app.vive', source=app, files={'lib.vive': lib})['fingerprint']

        pin = review(app, lib, 1114)
        self.assertNotEqual(pin, review(app.replace('=11', '=29'), lib, 2914))
        self.assertNotEqual(pin, review(app.replace('=14', '=28'), lib, 1128))
        self.assertEqual(pin, review(app, lib.replace('=17', '=28'), 1114))

    def test_a_public_name_can_select_an_earlier_protected_column(self):
        charge = """codes Old_Tag = Fee=11
codes Rate_item = Fee=13
fragment Charge(place dst,syntax a,syntax b=Rate_New,x:word=word({a}::Fee),y:word=word({b}::Fee))
  dst = x *% 100 +% y
"""
        cases = [
            ('Old', '  expand Bill(dst,New)', """pub fragment Read(place dst,syntax list,syntax `item`)
  static for {`item`} in list
    static for `item` in [Fresh]
      expand Charge(dst,{`item`}_Tag,Rate_{item})
"""),
            ('Old', '  expand Bill(dst,`New`)', """pub fragment Read(place dst,syntax list,syntax {item})
  static for {item} in list
    static for {item} in [Fresh]
      expand Charge(dst,{New}_Tag)
"""),
            ('Old_Tag', '  static for pick in [name]\n    expand Bill(dst,pick)', """pub fragment Read(place dst,syntax list,syntax `item`)
  static for `item` in list
    static for {item} in [Fresh]
      expand Charge(dst,name)
"""),
            ('Old', '  expand Bill(dst,price)', """pub fragment Read(place dst,syntax list,syntax {`price`}=New)
  static for {`price`} in [Fresh]
    static for {`price`} in list
      expand Charge(dst,{price}_Tag)
"""),
            ('Old_Tag', '  expand Bill(dst,`name`)', """pub fragment Read(place dst,syntax list,syntax `price`=New)
  static for `price` in [Fresh]
    static for `price` in list
      expand Charge(dst,{price})
"""),
            ('Old', '  expand Bill(dst,`name`)', """pub fragment Read(place dst,syntax list,syntax `price`=New)
  static for `price` in [Fresh]
    static for `price` in list
      expand Charge(dst,{price}_Tag)
"""),
        ]
        for cell, call, read in cases:
            client = f'import app (Bill)\npub fn run() -> dst:word\n{call}\n'
            def review(fee, rate):
                app = f"""import lib (Read)
codes Old_Tag = Fee={fee}
pub fragment Bill(place dst,syntax name=item)
  expand Read(dst,[{cell}],{{name}})
"""
                lib = f'codes Rate_New = Fee={rate}\n' + charge + read
                files = {'app.vive': app, 'lib.vive': lib}
                result = request('run', path='main.vive', source=client, files=files, entry='run')
                self.assertEqual(result['observation']['result'], fee * 100 + rate)
                return request('api', path='app.vive', source=app, files={'lib.vive': lib})['fingerprint']

            with self.subTest(call=call):
                original = review(21, 12)
                self.assertNotEqual(original, review(31, 12))
                self.assertNotEqual(original, review(21, 14))

    def test_an_open_leading_segment_can_select_two_files_in_one_loop(self):
        provider = """type A_left = u8
type B_left = u32
pub fragment Take(place dst,syntax rows,syntax key)
  dst = 0
  static for {Slot} in [B]
    static for {Slot} in [A,key]
"""
        sender = """import lib (Take)
type A_left = u16
pub fragment Read(place dst)
"""
        app = 'import wire (Read)\npub fn go() -> dst:word\n  expand Read(dst)'
        for operand, body in (
            ('{Slot}_left', '      dst = dst *% 100 +% {rows}.bit_width'),
            ('[{Slot}_left]', '      static for item in rows\n        dst = dst *% 100 +% {item}.bit_width'),
        ):
            wire = sender + f'  expand Take(dst,{operand},A)'
            files = {'lib.vive': provider + body, 'wire.vive': wire}
            view = request('api', path='wire.vive', source=wire, files=files)
            self.assertEqual(set(view['aliases']), {'A_left', 'lib.A_left'})
            run = request('run', path='app.vive', source=app, files=files, entry='go')
            self.assertEqual(run['observation']['result'], 816)

    def test_mixed_list_cells_keep_their_suppliers_after_interpolation(self):
        reader = """type A_left = u16
type B_right = u8
fragment Add(place dst,syntax T,n:word={T}.bit_width)
  dst = dst +% n
pub fragment Read(place dst,syntax stem,syntax rows=[B_right,{stem}_{Side}],syntax key=left)
  static for {Side} in [key]
    static for item in rows
"""
        source = """import lib (Read)
type A_left = u32
pub fragment Get(place dst)
  expand Read(dst,A)
pub fn run() -> dst:word
  dst = 0
  expand Get(dst)
"""
        for body in ('expand Add(dst,{item})',
                     'static for arg in [{item}]\n        expand Add(dst,{arg})'):
            files = {'lib.vive': reader + '      ' + body}
            view = request('api', path='app.vive', source=source, files=files)
            self.assertEqual(set(view['aliases']), {'lib.B_right', 'A_left'})
            run = request('run', path='app.vive', source=source, files=files, entry='run')
            self.assertEqual(run['observation']['result'], 40)

    def test_forwarded_list_keeps_a_completed_name(self):
        header = """type A_left = u8
type A_right = u16
fragment Width(place dst,syntax T,n:word=({T}.bit_width))
  dst = n
fragment Read(place dst,syntax rows)
  static for Side in [right]
    static for item in rows
      expand Width(dst,{item})
"""
        default = """fragment Choose(place dst,syntax stem=A,syntax rows=[{stem}_{Side}])
  static for {Side} in [left]
    expand Read(..)
pub fragment Get(place dst)
  expand Choose(dst)
"""
        supplied = """pub fragment Get(place dst)
  static for Side in [left]
    expand Read(dst,[A_{Side}])
"""
        delayed = """fragment Choose(place dst,syntax rows=[A_{Side}],syntax side=left)
  static for {Side} in [side]
    static for item in rows
      expand Width(dst,{item})
pub fragment Get(place dst)
  expand Choose(dst)
"""
        for body in (default, supplied, delayed):
            source = header + body + 'pub fn run() -> dst:word\n  expand Get(dst)'
            view = request('api', path='lib.vive', source=source)
            self.assertEqual(set(view['aliases']), {'A_left'})
            run = request('run', path='lib.vive', source=source, entry='run')
            self.assertEqual(run['observation']['result'], 8)

    def test_a_list_default_keeps_earlier_inputs_and_open_holes(self):
        source = """type Wide = u16
type Narrow = u8
type Extra = u32
fragment Width(place dst,syntax key,n:word=key.bit_width)
  dst = dst *% 100 +% n
fragment Choose(place dst,syntax T,syntax saved=[T,{Q}])
  static for T in [Narrow]
    static for {Q} in [Extra]
      static for item in saved
        expand Width(dst,item)
pub fragment Read(place dst)
  dst = 0
  expand Choose(dst,Wide)
pub fn run() -> dst:word
  expand Read(dst)
"""
        for rows, alias, result in (('saved', 'Wide', 1632), ('[T,{Q}]', 'Narrow', 832)):
            text = source.replace('in saved', 'in ' + rows)
            view = request('api', path='lib.vive', source=text)
            self.assertEqual(set(view['aliases']), {alias, 'Extra'})
            run = request('run', path='lib.vive', source=text, entry='run')
            self.assertEqual(run['observation']['result'], result)

    def test_list_types_follow_the_written_argument(self):
        source = """type Base = u16
type Picked = u8
fragment Width(place dst,syntax types)
  static for item in types
    dst = item.bit_width
pub fragment Read(place dst,syntax K=Base,syntax selected=Picked)
  static for {K} in [selected]
"""
        for cell, alias, bits in (('K', 'Base', 16), ('{K}', 'Picked', 8)):
            text = source + f'    expand Width(dst,[{cell}])\npub fn run() -> dst:word\n  expand Read(dst)'
            view = request('api', path='lib.vive', source=text)
            self.assertEqual(set(view.get('aliases', {})), {alias})
            run = request('run', path='lib.vive', source=text, entry='run')
            self.assertEqual(run['observation']['result'], bits)

    def test_numeric_syntax_defaults_keep_their_suppliers(self):
        cast = """type Local = f64
type Box<T> = T
pub fragment Cast(place dst,syntax ty,syntax op=Box<ty>.from_bits)
  x := op(0x40400000)?
  dst = word(x)?
"""
        head = """import cast (Cast)
type Local = f32
pub fragment Read(place dst,syntax repr=Local)
"""
        cases = [('x:{repr} := 1.0\n  dst = x.bits', 1065353216),
                 ('dst = {repr}.fraction_bits', 23), ('expand Cast(dst,repr)', 3)]
        for body, want in cases:
            src = head + '  ' + body + '\n'
            api = request('api', path='lib.vive', source=src, files={'cast.vive': cast})
            self.assertIn('Local', api['aliases'])
            self.assertNotIn('cast.Local', api['aliases'])
            app = 'import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)'
            value = request('run', path='app.vive', source=app, files={'lib.vive': src, 'cast.vive': cast}, entry='run')
            self.assertEqual(value['observation']['result'], want)
        private = head + '  dst = sizeof<Local>()\n'
        self.assertFalse(request('api', path='lib.vive', source=private, files={'cast.vive': cast}).get('aliases'))
        typed = "type name = f64\ntype Local = f32\npub fragment F(place dst,syntax {}=Local)\n"
        for key in ('name', '`name`'):
            src = typed.format(key) + '  x:`name` := 1.0\n  dst = x.bits\n'
            self.assertEqual('Local' in request('api', path='lib.vive', source=src).get('aliases', {}), key == '`name`')

    def test_live_input_can_own_a_numeric_member_name(self):
        source = """type Lane = u8
type Byte = u8
type Guard = u8
type Spare = u16
record Limits max:word derive copy forget
fragment Sum(place dst,first:u8,second:word)
  dst = word(first)+second
pub fragment Read(place dst, Lane:Limits, Guard:Limits, n:word=`Lane`.max)
  static for `Guard` in [Spare]
    static if {Guard}.bit_width == 8
      expand Sum(dst,Byte.max,n)
    static else
      dst = n
"""
        client = source + 'pub fn run() -> dst:word\n  r := Limits(17)\n  expand Read(dst,r,r)'
        self.assertEqual(request('run', path='app.vive', source=client, entry='run')['observation']['result'], 272)
        self.assertEqual(set(request('api', path='app.vive', source=source)['aliases']), {'Byte', 'Guard'})
        wider = client.replace('Guard = u8', 'Guard = u16')
        self.assertEqual(request('run', path='app.vive', source=wider, entry='run')['observation']['result'], 17)
        with self.assertRaises(Diagnostic):
            request('run', path='app.vive', source=client.replace('Byte = u8', 'Byte = u16'), entry='run')

    def test_a_live_field_and_a_lexical_type_can_share_a_name(self):
        source = """type Out = u8
type Lane = u16
type Byte = u8
type Alias<X> = X
type LaneMask = u8
record Limits max:word derive copy forget
fragment Sum(place out, x:word, y:word)
  out = x + y
pub fragment Read(place Out, Lane:Limits, static Byte=3,
                  n:word=(sizeof<Out>() + word(Alias<Lane>.max)
                          + word(`Byte`.max) + Lane.max + word({Lane}Mask.max)))
  static for Lane in [word]
    expand Sum(Out,n,word(`Lane`.max))
"""
        api = request('api', path='app.vive', source=source)
        read = api['templates']['Read']
        self.assertEqual(read['references'], ['Out', 'Alias', 'Lane', 'Byte', 'LaneMask'])
        self.assertEqual(read['selections'][0]['expansions'][0]['references'], ['Lane'])
        wider = source.replace('LaneMask = u8', 'LaneMask = u16')
        self.assertNotEqual(request('api', path='app.vive', source=wider)['fingerprint'], api['fingerprint'])
        client = source + 'pub fn run() -> dst:word\n  r := Limits(17)\n  expand Read(dst,r)'
        result = request('run', path='app.vive', source=client, entry='run')
        self.assertEqual(result['observation']['result'], 1 + 2 * 65535 + 2 * 255 + 17)

    def test_applied_static_properties_reach_local_and_imported_types(self):
        source = """import tags as T
type Count = u8
type Alias<X> = X
fragment Give(place out,n:word)
  out = n
pub fragment Read(place dst,syntax Tags=T)
  static bits := Alias<Count>.bit_width
  static if Alias<{Tags}.A>.bit_width<12
    expand Give(dst,bits)
  static else
    expand Give(dst,32)
"""
        client = 'import model (Read)\npub fn go() -> dst:word\n  expand Read(dst)'
        fingerprints = set()
        for count, tag, answer in [('u8', 'u8', 8), ('u16', 'u8', 16), ('u8', 'u16', 32)]:
            model = source.replace('Count = u8', 'Count = ' + count)
            files = {'tags.vive': 'pub type A = ' + tag}
            view = request('api', path='model.vive', source=model, files=files)
            fingerprints.add(view['fingerprint'])
            read = view['templates']['Read']
            self.assertEqual(read['bindings'], ['static bits := Alias<Count>.bit_width'])
            self.assertEqual(read['selections'][0]['selector'], 'static if Alias<{Tags}.A>.bit_width < 12')
            files['model.vive'] = model
            result = request('run', path='app.vive', source=client, files=files, entry='go')
            self.assertEqual(result['observation']['result'], answer)
        self.assertEqual(len(fingerprints), 3)

    def test_an_applied_type_keeps_a_protected_input_distinct_from_a_column(self):
        source = """type Id<X> = X
type Left = u16
type Right = u8
fragment Assign(place out,n:word)
  out = n
pub fragment Read(place dst, syntax `T`=Left, syntax Names=[Right])
  static for {`T`} in Names
    static bits := Id<`T`>.bit_width + Id<{`T`}>.bit_width
    expand Assign(dst,bits)
"""
        view = request('api', path='model.vive', source=source)
        self.assertEqual(set(view['aliases']), {'Id', 'Left', 'Right'})
        client = 'import model (Read)\npub fn go() -> dst:word\n  expand Read(dst)'
        row = request('run', path='app.vive', source=client, files={'model.vive': source}, entry='go')
        self.assertEqual(row['observation']['result'], 24)

    def test_quoted_list_item_keeps_its_literal_and_assembled_type(self):
        provider = """type item = u8
type item_Rate = u64
type Old = u8
type Old_Rate = u8
fragment Width(place dst, syntax key, a:word={key}.bit_width, b:word={key}_Rate.bit_width)
  dst = a *% 100 +% b
fragment Via(place dst, syntax route)
  expand Width(dst,{route})
pub fragment Read(place dst, syntax list)
  static for COLUMN in list
    expand Via(dst,`item`)
"""
        caller = """import lib (Read)
type Old = u16
type Old_Rate = u32
pub fragment Quote(place dst)
  expand Read(dst,[Old])
pub fn run() -> dst:word
  expand Quote(dst)
"""
        plain = provider.replace('COLUMN', 'item')
        marked = provider.replace('COLUMN', '{`item`}')
        paired = plain.replace('    expand Via', '    static for {`item`} in [Fresh]\n      expand Via')
        for reader, types, result in (
            (plain, {'lib.item', 'Old_Rate'}, 832),
            (paired, {'lib.item', 'Old_Rate'}, 832),
            (provider.replace('COLUMN', '`item`'), {'Old', 'Old_Rate'}, 1632),
            (marked, {'lib.item', 'lib.item_Rate'}, 864),
        ):
            files = {'lib.vive': reader}
            view = request('api', path='app.vive', source=caller, files=files)
            self.assertEqual(set(view['aliases']), types)
            run = request('run', path='app.vive', source=caller, files=files, entry='run')
            self.assertEqual(run['observation']['result'], result)

        relay = marked.replace(
            'expand Width(dst,{route})', 'static for route in [Fresh]\n    expand Width(dst,route)')
        files = {'lib.vive': relay}
        view = request('api', path='app.vive', source=caller, files=files)
        self.assertLessEqual({'Old', 'Old_Rate'}, set(view['aliases']))
        run = request('run', path='app.vive', source=caller, files=files, entry='run')
        self.assertEqual(run['observation']['result'], 1632)

    def test_marked_and_unmarked_columns_keep_separate_suppliers(self):
        provider = """type Fresh = u8
type Fresh_Rate = u8
type Old = u64
type Old_Rate = u32
fragment Width(place dst,syntax a,syntax b,syntax c,x:word={a}.bit_width,y:word={b}.bit_width,z:word={c}_Rate.bit_width)
  dst = (x *% 100 +% y) *% 100 +% z
"""
        client = """import lib (Read)
type Old = u16
type Old_Rate = u64
type Fresh = u32
type Fresh_Rate = u16
pub fragment Get(place dst)
  expand Read(dst,[Old])
pub fn run() -> dst:word
  expand Get(dst)
"""
        for name, earlier, suffix, bits in [
            ('item', '', 'Old_Rate', 64),
            ('`item`', '', 'lib.Fresh_Rate', 8),
            ('item', ',syntax {item}=Old', 'lib.Fresh_Rate', 8),
        ]:
            header = f'pub fragment Read(place dst,syntax rows{earlier})\n'
            rows = [f'{name} in [Fresh]', f'{{{name}}} in rows']
            for outer, inner in (rows, rows[::-1]):
                body = f'  static for {outer}\n    static for {inner}\n      expand Width(dst,{name},{{item}},`item`)'
                files = {'lib.vive': provider + header + body}
                view = request('api', path='app.vive', source=client, files=files)
                self.assertEqual(set(view['aliases']), {'lib.Fresh', 'Old', suffix})
                result = request('run', path='app.vive', source=client, files=files, entry='run')
                self.assertEqual(result['observation']['result'], 81600 + bits)
                if earlier:
                    lib = files['lib.vive']
                    for source, imported, expected in [
                        (client.replace('Old = u16', 'Old = u32'), lib, 83208),
                        (client, lib.replace('Old = u64', 'Old = u32'), 81608),
                    ]:
                        edit = dict(path='app.vive', source=source, files={'lib.vive': imported})
                        result = request('run', entry='run', **edit)
                        self.assertEqual(result['observation']['result'], expected)
                        api = request('api', **edit)
                        self.assertEqual(api['fingerprint'] != view['fingerprint'], expected != 81608)

    def test_forwarded_column_keeps_the_other_type_argument_quoted(self):
        model = """type T = u16
type Other = u8
type LowBits = u8
type HighBits = u32
record Pair<A,B> left:A right:B derive copy forget
fragment Get(place dst, syntax T, syntax P, n:word=(sizeof<Pair<`T`,{P}Bits>>()))
  dst = n
pub fragment Build(place dst, syntax tag=High)
  static for {tag} in [Low]
    expand Get(dst, Other, tag)
"""
        for formal, reached in [('T', 'T'), ('`T`', 'Other')]:
            with self.subTest(formal=formal):
                source = model.replace('syntax T,', f'syntax {formal},')
                marked = source.replace('Other, tag)', 'Other, {tag})')
                for lib, bits in [(source, 'HighBits'), (marked, 'LowBits')]:
                    view = request('api', path='model.vive', source=lib)
                    self.assertEqual(set(view['aliases']), {reached, bits})

    def test_a_selected_constructor_and_a_literal_loan_keep_their_positions(self):
        header = 'type Item<T> = T\npub family Build name slice=Item\n  pub type name = '
        literal = request('api', path='model.vive', source=header + 'u8[]')
        self.assertNotIn('Item', literal.get('aliases', {}))
        views = []
        client = 'import model (Build)\ninstantiate Build(Row)\npub fn go():word => sizeof<Row>()'
        for row, other, size in [('slice<u8>', 'u8[]', 1), ('u8[]', 'slice<u8>', 16)]:
            text = header + row + '\n  pub type Other = ' + other
            views.append(request('api', path='model.vive', source=text)['fingerprint'])
            run = request('run', path='app.vive', source=client, files={'model.vive': text}, entry='go')
            self.assertEqual(run['observation']['result'], size)
        self.assertNotEqual(*views)

    def test_an_input_can_select_a_constructor_with_two_type_arguments(self):
        types = """type Lane = u8
type Count = u16
record Pair<A,B> x:A y:B derive copy forget
"""
        model = """pub fragment Build(place dst, syntax array=Pair, n:word=(sizeof<array<Lane,Count>>()))
  dst = n
"""
        literal = model.replace('syntax array=Pair', 'static Count=2')
        literal = literal.replace('array<Lane,Count>', '`array`<Lane,`Count`>')
        family = 'pub family Build name array=Pair\n  pub type name = array<Lane,Count>\n'
        short = family.replace('array<Lane,Count>', 'Lane[2]')
        both = {'Lane', 'Count'}
        for text, reached in [(model, both), (family, both), (literal, {'Lane'}), (short, {'Lane'})]:
            view = request('api', path='model.vive', source=types + text)
            self.assertEqual(set(view['aliases']), reached)

    def test_a_fragment_needs_the_whole_caller_place(self):
        lib = """fragment Store(place slot)
  slot = 99
pub fragment Offer(syntax stem,syntax key={stem}2)
  static for where in [key]
    expand Store(where)
"""
        app = """import lib (Offer)
record Pair left left2:word derive copy forget
pub fn main():word
  right2 := 23
  row := Pair(11,29)
  static for part in [right]
    expand Offer(%s)
  return right2 +% row.left2
"""
        def result(actual):
            run = request('run', path='app.vive', source=app.replace('%s', actual),
                          files={'lib.vive': lib}, entry='main')
            return run['observation']['result']

        for actual, root in [('right', 'right2'), ('part', 'right2')]:
            with self.subTest(actual=actual), self.assertRaisesRegex(Diagnostic, f"needs an input for '{root}'"):
                result(actual)
        with self.assertRaisesRegex(Diagnostic, 'must form one name'):
            result('row.left')
        self.assertEqual(result('part,{part}2'), 128)
        self.assertEqual(result('row.left,row.left2'), 122)

    def test_explicit_operators_keep_partial_and_whole_place_reads_distinct(self):
        source = """fragment Read(place dst,syntax first,syntax last,n:word={first}{last})
  dst = n
bytefields right2 9 tag:u8@0
record View extent:word derive copy forget
pub fn main() -> answer:word
  held := 71
  right2 := View(23)
  expand Read(answer,%s)
"""
        for inputs in ('held+%right,2.extent+%held', 'right2,.extent+%held'):
            with self.assertRaisesRegex(Diagnostic, 'must form one name'):
                request('run', path='app.vive', source=source % inputs, entry='main')
        explicit = source.replace('syntax first,syntax last,n:word={first}{last}',
                                  'syntax stem,syntax add,syntax before=0,syntax name={stem}2,'
                                  'n:word=({before}+%{name}.extent+%{add})')
        for inputs, want in [('right,held,held', 151), ('right,held,0,right2', 94)]:
            run = request('run', path='app.vive', source=explicit.replace('%s', inputs), entry='main')
            self.assertEqual(run['observation']['result'], want)

    def test_a_completed_default_keeps_the_scope_of_the_selected_input(self):
        lib = """type Cell = u16
fragment Count(place dst,syntax T,syntax amount=size_{T})
  static {amount} := {T}.bit_width
  dst = {amount}
pub fragment Relay(place dst,syntax T)
  static size_Cell := 3
  static for `T` in [Cell]
    expand Count(dst,%s)
    dst = dst +%% size_Cell
"""
        app = """import lib (Relay)
type Cell = u32
pub fn main() -> dst:word
  static for {`T`} in [Cell]
    expand Relay(dst,{`T`})
"""
        for tag, size in (("{T}", 32), ("{`T`}", 16)):
            for args in (tag, tag + ",size_" + tag):
                run = request("run", path="app.vive", source=app, files={"lib.vive": lib % args}, entry="main")
                self.assertEqual(run["observation"]["result"], size + 3)

    def test_a_complete_numeric_operand_keeps_its_literal_syntax(self):
        source = """fragment Read(place dst,syntax a,syntax b,n:f32={a}{b})
  dst = word(f32(12) + n)
pub fn main() -> r:word
  expand Read(r,%s)
"""
        for args, expected in (("1,.5", 13), ("1,e+2", 112), ("-,1", 11)):
            run = request("run", path="main.vive", source=source % args, entry="main")
            self.assertEqual(run["observation"]["result"], expected)
        with self.assertRaisesRegex(Diagnostic, "must form one name"):
            request("run", path="main.vive", source=source.replace("f32", "word") % "2,+1", entry="main")

    def test_a_generated_heading_checks_the_enabled_arm(self):
        lib = """codes Fee = slot_A=7
pub family Make name part kw=n
  static for keyword in [kw]
    pub f{keyword} name() -> dst:word
      static if false
        dst = word(Fee::slot_{part})
      static else
        dst = 42
"""
        app = "import lib (Make)\ninstantiate Make(Out,A+1)\npub fn main() -> n:word\n  n = Out()?\n"

        def run(lib, app):
            result = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="main")
            return result["observation"]["result"]

        self.assertEqual(run(lib, app), 42)
        active = lib.replace("if false", "if true")
        with self.assertRaisesRegex(Diagnostic, "must form one name"):
            run(active, app)
        self.assertEqual(run(active.replace("{part})", "{part}+1)"), app.replace("A+1", "A")), 8)

    def test_a_range_keeps_the_supplier_of_its_endpoint(self):
        def count(selection, actual="", active=True):
            lib = """codes Bound = N=3
fragment Add(place dst,syntax span)
  static for i in {span}
    dst = dst +% 1
pub fragment Count(place dst,static hi=Bound::N,syntax xs=0..Bound::N,syntax mark=..)
  dst = 0
"""
            indent = "  " if active else "    "
            if not active:
                lib += "  static if 0 == 1\n"
            lib += f"{indent}expand Add(dst,{selection})\n"
            app = f"import lib (Count)\ncodes Bound = N=5\npub fn run() -> r:word\n  expand Count(r{actual})\n"
            run = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="run")
            return run["observation"]["result"]

        for selection in ("0..{hi}", "{xs}"):
            self.assertEqual(count(selection), 3)
            self.assertEqual(count(selection, ",Bound::N,0..Bound::N"), 5)
        self.assertEqual(count("0{mark}{hi}", active=False), 0)
        with self.assertRaisesRegex(Diagnostic, "must form one name"):
            count("0{mark}{hi}")

    def test_a_partial_place_keeps_nominal_scope_and_worker_bindings(self):
        lib = """bytefields right2 7 tag:u8@0
pub fragment Read(place dst,syntax name,n:word={name}2.extent)
  static for key in [{name}2]
    task := fn({key}:word) -> result:word
      return key
    dst = task(n)?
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
pub fragment Select(place dst,place items,syntax stem,syntax key=%s)
  dst = read(..)?
"""
        app = """import lib (Select)
pub fn main() -> answer:word
  right2 := 1
  data:word[2] := [7,11]
  static for prefix in [right]
    expand Select(answer,data,prefix%s)
"""
        for default, actual, want, why in [
            ('{stem}2', 'right2', 1, "no visible place 'key'"),
            ('items[{stem}2]', 'data[right2]', 11, "needs an input for 'right2'"),
        ]:
            args = dict(path='app.vive', files={'lib.vive': lib % default}, entry='main')
            with self.assertRaisesRegex(Diagnostic, why):
                request('run', source=app % '', **args)
            run = request('run', source=app % (',' + actual), **args)
            self.assertEqual(run['observation']['result'], want)

    def test_a_static_copy_can_use_the_new_place_its_helper_declares(self):
        lib = """fragment Issue(syntax name)
  using name := owner.new(1)?
  name[0] = 3
pub fragment Make(syntax stem, syntax other, syntax target={other}{(0)})
  expand Issue({stem}{(0)})
  target[0] = target[0] +% 1
"""
        app = """import lib (Make)
pub fn main() -> answer:word
  static expand key in [root next]
    expand Make({key},ARG)
  return root0[0] *% 10 +% next0[0]
"""
        def run(arg):
            return request('run', source=app.replace('ARG', arg), path='app.vive',
                           files={'lib.vive': lib}, entry='main')['observation']['result']

        self.assertEqual(run('{key}'), 44)
        self.assertEqual(run('root,root0'), 53)
        with self.assertRaisesRegex(Diagnostic, "needs an input for 'root0'"):
            run('root')

    def test_a_fragment_needs_the_whole_name_of_a_lexical_worker(self):
        lib = """pub fragment Run(place dst,syntax stem,syntax call={stem}_read)
  dst = call(0)?
"""
        app = """import lib (Run)
%s
pub fn main() -> answer:word
  held := 23
  row_read := fn(x:word) -> value:word
    return held
  static for name in [row]
    expand Run(answer,name%s)
"""
        def result(top, arg):
            run = request('run', source=app % (top, arg), path='app.vive',
                          files={'lib.vive': lib}, entry='main')
            return run['observation']['result']

        top = 'fn row_read(x:word):word => 7'
        self.assertEqual(result(top, ''), 7)
        self.assertEqual(result(top, ',{name}_read'), 23)
        with self.assertRaisesRegex(Diagnostic, "pass the whole name 'row_read'"):
            result('', '')

    def test_an_imported_write_respects_the_selected_field_loan(self):
        writer = """pub fragment Put(syntax dst)
  static for {key} in [second]
    dst[0] = 7
fragment CopyByte(syntax src, syntax dst)
  dst[0] = src[0]
pub fragment Transfer(place row, syntax key, syntax prior=row.{key})
  static for {key} in [second]
    expand CopyByte(prior,row.{key})
"""
        app = """import lib (Put, Transfer)
record Pair first second:u8[2] derive copy forget
fragment Fill(place row)
  static for {key} in [first]
    expand %s
pub fn run():word
  pair := Pair([1,2],[3,4])
  kept:bytes := pair.%s[..]
  expand Fill(pair)
  return word(pair.%s[0]) * 10 + word(kept[0])
"""
        def run(call, target, loan):
            source = app % (call, loan, target)
            return request('run', path='app.vive', source=source, files={'lib.vive': writer}, entry='run')

        for call, target, other, expected in [
            ('Put(row.{key})', 'first', 'second', 73),
            ('Transfer(row,{key})', 'second', 'first', 11),
        ]:
            self.assertEqual(run(call, target, other)['observation']['result'], expected)
            with self.assertRaisesRegex(Diagnostic, 'live read span'):
                run(call, target, target)

    def test_caller_row_can_change_a_type_suffix_beside_a_live_place(self):
        source = """type T = u8
type BitsSmall = u8
type BitsWide = u16
fragment Assign(place out,n:word)
  out = n
pub fragment Read(place T,syntax Names=[Small],n:word=sizeof<T>())
  static for {T} in Names
    expand Assign(T,n+word(Bits{T}.bit_width))
"""
        api = request('api', path='lib.vive', source=source)
        self.assertEqual(set(api['aliases']), {'T', 'BitsSmall', 'BitsWide'})
        client = 'import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,[Wide])'
        result = request('run', path='app.vive', source=client, files={'lib.vive': source}, entry='run')
        self.assertEqual(result['observation']['result'], 17)

    def test_rebinding_a_joined_place_keeps_the_saved_source(self):
        source = """fragment Copy(place dst, syntax key, syntax prior={key})
  static for key in [dst]
    key[0] = prior[0]
pub fn run(edit Place_A:mutbytes, edit target:mutbytes)
  static for {Head} in [Place]
    expand Copy(target,{Head}_A)
"""
        args = dict(path='copy.vive', entry='run', inputs=['hex:aa', 'hex:bbcc'])
        result = request('run', source=source, **args)
        self.assertEqual(result['observation']['mutableBytes'], [[170], [170, 204]])
        with self.assertRaisesRegex(Diagnostic, 'expected mutbytes'):
            request('run', source=source.replace('edit target:mutbytes', 'target:bytes'), **args)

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

    def test_inherited_and_written_types_can_have_the_same_spelling(self):
        for parameters, setting, written, inherited in [
            ('Lane=Other', 'places x:Lane', '`Lane`', 'Other'),
            ('`Lane`=Other', 'places x:Lane', '`Lane`', 'Lane'),
            ('slot=x Lane=Other', 'places: Other\n  signature: slot:`Lane`', 'Lane', 'Lane'),
            ('slot=x', 'places: Other\n  signature: slot:Lane', 'Other', 'Lane'),
            ('`slot`=x', 'places: Other\n  places {slot}:Lane', 'Other', 'Lane'),
        ]:
            provider = f"""type Lane = u8
type Other = u8
pub family Build {parameters}
  {setting}
  pub fn Use(x, y:{written}):word => word(x +% 1)
"""
            wider = provider.replace(f'type {inherited} = u8', f'type {inherited} = u16')
            views = []
            for types, answer in [(provider, 0), (wider, 256)]:
                files = dict(path='app.vive', files={'lib.vive': types})
                view = request('api', source='pub import lib (Build)', **files)
                self.assertEqual(set(view['aliases']), {'lib.Lane', 'lib.Other'})
                views.append(view['fingerprint'])
                worker = request('run', source='import lib (Build)\ninstantiate Build',
                                 entry='Use', inputs=[255, 3], **files)
                self.assertEqual(worker['observation']['result'], answer)
            self.assertNotEqual(*views)

    def test_a_loop_does_not_rebind_an_enclosing_place_type(self):
        source = """type Lane = u16
type Other = u8
pub family Build name=Use
  places: Lane
  places name:Other
  static for Lane in [Other]
    pub fn name(x):word => word(x +% 1)
"""
        files = dict(path='app.vive', files={'lib.vive': source})
        view = request('api', source='pub import lib (Build)', **files)
        self.assertEqual(set(view['aliases']), {'lib.Lane'})
        worker = request('run', source='import lib (Build)\ninstantiate Build', entry='Use', inputs=[255], **files)
        self.assertEqual(worker['observation']['result'], 256)

    def test_family_default_width_tracks_actual_instantiations(self):
        files = {'data.vive': """type Width = u16
places: Width
pub family Typed name
  pub fn name(x):word => word(x)
"""}
        common = dict(path='root.vive', files=files)
        query = dict(common, source='pub import data (Typed as Copy)')
        call = dict(common, source='import data (Typed)\ninstantiate Typed(value_of)',
                    entry='value_of', inputs=[70000])
        role = files['data.vive']
        self.assertEqual(request('api', **query)['templates']['Copy']['roles']['default'], 'data.Width')
        literal = role.replace('places: Width\n', '').replace('name(x)', 'name(x:Width)')
        default = literal.replace('Typed name', 'Typed name T=Width').replace('x:Width', 'x:T')
        for source in (role, literal, default):
            files['data.vive'] = source
            old = request('api', **query)
            with self.assertRaisesRegex(Diagnostic, 'outside u16'):
                request('run', **call)
            files['data.vive'] = source.replace('u16', 'u32')
            self.assertNotEqual(request('api', **query)['fingerprint'], old['fingerprint'])
            self.assertEqual(request('run', **call)['observation']['result'], 70000)

        # T defaults to the alias before the worker introduces its own Width.
        captured = default.replace('fn name(', 'fn name<Width:integer>(')
        generic = captured.replace('x:T', 'x:Width')
        for source, uses_alias in ((captured, True), (generic, False)):
            before = request('api', path='data.vive', source=source)
            after = request('api', path='data.vive', source=source.replace('u16', 'u32'))
            self.assertEqual(before['fingerprint'] != after['fingerprint'], uses_alias)

        use = call['source'] + '\npub fn read(x:u16):word => value_of<u8>(x)?'
        files['data.vive'] = captured
        reply = request('run', **common, source=use, entry='read', inputs=[257])
        self.assertEqual(reply['observation']['result'], 257)
        files['data.vive'] = generic
        with self.assertRaisesRegex(Diagnostic, 'expected u8, found u16'):
            request('api', **common, source=use)

    def test_template_input_can_count_a_private_catalog(self):
        decl = """codes Book = West=8 East=1
pub family Make name member
  pub fn name(v:u8[Book::{member}.len]):word => v[0]
"""
        shared = dict(path='app.vive', files={'lib.vive': decl})
        query = dict(shared, source='pub import lib (Make)')
        call = dict(shared, source='import lib (Make)\ninstantiate Make(read, *)\n'
                    'pub fn main():word\n  xs:u8[2] := [7,9]\n  return read(xs)?\n', entry='main')
        old = request('api', **query)
        self.assertEqual(request('run', **call)['observation']['result'], 7)
        shared['files']['lib.vive'] = decl.replace('East=1', 'East=1 North=9')
        with self.assertRaisesRegex(Diagnostic, 'expected array<u8,3>'):
            request('run', **call)
        self.assertNotEqual(request('api', **query)['fingerprint'], old['fingerprint'])

    def test_template_worker_exposes_the_private_names_a_caller_can_select(self):
        decl = """codes Names columns label:bytes
  First "a"
table Prices
  columns extra:u8
  3
codes Fee = Base=1
pub family Make name key field
  pub fn name():word
    return Names::{key}.label[0] +% Prices::{field}[0] +% Fee::Base
"""
        shared = dict(path='app.vive', files={'lib.vive': decl})
        query = dict(shared, source='pub import lib (Make)')
        call = dict(shared, source='import lib (Make)\ninstantiate Make(read, First, extra)\n'
                    'pub fn main():word => read()?\n', entry='main')
        old = request('api', **query)
        self.assertEqual(request('run', **call)['observation']['result'], 101)
        for changed in (decl.replace('First', 'Last'), decl.replace('extra', 'price')):
            shared['files']['lib.vive'] = changed
            with self.assertRaises(Diagnostic):
                request('run', **call)
            self.assertNotEqual(request('api', **query)['fingerprint'], old['fingerprint'])
        shared['files']['lib.vive'] = decl.replace('Base=1', 'Base=2')
        self.assertEqual(request('api', **query)['fingerprint'], old['fingerprint'])

    def test_a_template_row_can_forward_an_imported_table(self):
        prices = 'pub table Price_A u8 offsets End u8\n  7 8\n  9\n'
        decl = """import prices as db
pub fragment Read(place out, syntax key)
  static for source in [db.Price_{key}]
    expand Sum(out, source)
fragment Sum(place out, syntax price, syntax verb=for, syntax section=rows)
  total := 0
  verb value in price.{section}[0]
    total +%= value
  out = total
"""
        shared = dict(path='app.vive', files={'lib.vive': decl, 'prices.vive': prices})
        query = dict(shared, source='pub import lib (Read)')
        call = dict(shared, source='import lib (Read)\npub fn main()-> n:word\n'
                    '  expand Read(n, A)\n', entry='main')
        old = request('api', **query)
        self.assertEqual(request('run', **call)['observation']['result'], 15)
        shared['files']['prices.vive'] = prices.replace(' offsets End u8', '')
        with self.assertRaisesRegex(Diagnostic, 'table with offsets'):
            request('run', **call)
        self.assertNotEqual(request('api', **query)['fingerprint'], old['fingerprint'])

    def test_forwarded_name_can_select_a_bare_price_operand(self):
        text = """codes Book_apple = Buy=5
codes Book_pear = Buy=6
codes Book_plum = Buy=7
fragment Price(place out, syntax {key}, n:word=word(Book_{key}::Buy))
  out = n
fragment Choose(place out, syntax col)
  static for {col} in [pear]
    expand Price(out, apple)
pub fragment Quote(place out, syntax {name}=another)
  expand Choose(out,{name})
"""
        quoted = text.replace("syntax col)", "syntax {col})").replace(
            "for {col} in", "for col in").replace("Price(out, apple)", "Price(out, `col`)")
        for lib, expected in ((text, 5), (quoted, 6)):
            client = "import lib (Quote)\npub fn main() -> n:word\n  expand Quote(n)\n"
            for arg, value in (("n", expected), ("n, apple", 6)):
                run = request("run", source=client.replace("Quote(n)", f"Quote({arg})"),
                              path="app.vive", entry="main", files={"lib.vive": lib})
                self.assertEqual(run["observation"]["result"], value)
            pin = request("api", path="lib.vive", source=lib)["fingerprint"]
            for price in (6, 7):
                changed = request("api", path="lib.vive", source=lib.replace(f"Buy={price}", "Buy=9"))
                self.assertEqual(changed["fingerprint"] != pin, price == 6)

    def test_rebinding_a_column_keeps_the_original_supplied_name(self):
        text = """codes First = Buy=7
codes Second = Buy=8
fragment Price(place out, syntax book, n:word=word({book}::Buy))
  out = n
fragment Choose(place dst, syntax col)
  static for col in [First]
    static for col in [Second]
      expand Price(dst,apple)
pub fragment Quote(place out)
  expand Choose(out,apple)
"""
        app = "import lib (Quote)\npub fn main()-> n:word\n  expand Quote(n)\n"
        peer = text.replace("syntax col)", "syntax col, syntax second)")
        peer = peer.replace("for col in [Second]", "for second in [Second]")
        peer = peer.replace("Choose(out,apple)", "Choose(out,apple,apple)")
        holes = peer.replace("apple,apple", "{apple},{apple}")
        selected = peer.replace("expand Choose(out,apple,apple)",
                                "static for {`second`} in [second]\n    expand Choose(out,{`second`},{`second`})")
        cases = ((text, "apple", 7), (text, "{apple}", 8),
                 (holes, "col", 7), (holes, "second", 8), (selected, "{second}", 8),
                 (peer, "second", 8), (peer, "apple", 8),
                 (peer.replace("for col in", "for {col} in"), "{apple}", 7))
        for body, operand, value in cases:
            src = body.replace("Price(dst,apple)", f"Price(dst,{operand})")
            run = request("run", path="app.vive", source=app, files={"lib.vive": src}, entry="main")
            self.assertEqual(run["observation"]["result"], value)
            pin = request("api", path="lib.vive", source=src)["fingerprint"]
            for price in (7, 8):
                changed = request("api", path="lib.vive", source=src.replace(f"Buy={price}", "Buy=19"))
                self.assertEqual(changed["fingerprint"] != pin, price == value)

    def test_an_open_name_can_select_an_independent_byte_layout(self):
        source = """type Left = bytes<u24be>
type Right = bytes<u16be>
type First = bytes<u24le>
fragment Give(place dst,place src,syntax T)
  dst = src.{T}[0]
pub fragment Read(place dst,place src,syntax T=First)
  static for {T} in [Left]
    static for {`T`} in [Right]
      expand Give(..)
"""
        call = """import lib (Read)
pub fn run() -> dst:word
  data:u8[3] := [1,2,3]
  src:bytes := data[..]
  expand Read(dst,src%s)
"""
        repeated = source.replace("for {T}", "for {`T`}")
        for body in (source, source.replace("Give(..)", "Give(dst,src,T)"), repeated):
            for choice, expected in (("", 197121), (",{`T`}", 258)):
                read = request("run", path="app.vive", source=call % choice, entry="run",
                               files={"lib.vive": body})
                self.assertEqual(read["observation"]["result"], expected)
            self.assertEqual(set(request("api", path="lib.vive", source=body)["aliases"]),
                             {"First", "Right"})

    def test_a_marked_override_can_choose_the_other_column(self):
        text = """codes First = Buy=7
codes Second = Buy=8
codes Spare = Buy=9
fragment Price(place out, syntax book, n:word=word({book}::Buy))
  out = n
"""
        marked = """pub fragment Quote(place out, syntax `col`=First)
  static for `col` in [First]
    static for {`col`} in [Second]
      expand Price(out,{col})
"""
        other = marked.replace("for `col` in [First]", "for {`col`} in [First]")
        other = other.replace("for {`col`} in [Second]", "for `col` in [Second]")
        peer = """fragment Choose(place dst, syntax col, syntax name)
  static for {col} in [Second]
    expand Price(dst,name)
pub fragment Quote(place out,syntax left=pear,syntax right=First)
  expand Choose(out,left,right)
"""
        outer = """pub fragment Quote(place out,syntax col=pear)
  static for {apple} in [First]
    static for {col} in [Second]
      expand Price(out,{apple})
"""
        repeated = """fragment Choose(place dst, syntax col, syntax name)
  static for col in [First]
    static for col in [Second]
      static for col in [First]
        expand Price(dst,name)
pub fragment Quote(place out,syntax left=pear,syntax right=First)
  expand Choose(out,left,right)
"""
        relayed = """fragment Enter(place dst, syntax M, syntax items=[{T}])
  static for {M} in [First]
    static for item in items
      expand Price(dst,item)
fragment Relay(place dst, syntax K=T, syntax L={K})
  expand Enter(dst,L)
pub fragment Quote(place out,syntax col=Other)
  static for col in [Second]
    expand Relay(out)
"""
        cases = ((relayed, "{T}"), (relayed.replace("for col", "for {col}"), "T"),
                 (marked, "{col}"), (other, "{col}"), (peer, "apple,{apple}"),
                 (outer, "apple"), (repeated, "`First`,{First}"))
        for body, override in cases:
            source = text + body
            for arg, value in (("n", 7), (f"n,{override}", 8)):
                client = f"import lib (Quote)\npub fn main() -> n:word\n  expand Quote({arg})\n"
                run = request("run", source=client, path="app.vive", files={"lib.vive": source}, entry="main")
                self.assertEqual(run["observation"]["result"], value)
            pin = request("api", path="lib.vive", source=source)["fingerprint"]
            for price in (7, 8, 9):
                changed = request("api", path="lib.vive", source=source.replace(f"Buy={price}", "Buy=19"))
                self.assertEqual(changed["fingerprint"] != pin, price != 9)

    def test_helper_default_reviews_the_issued_catalog_and_index(self):
        helper = """codes Left_Book = Buy=12
table Rates
  columns Left:u8 Right:u8
  3 4
pub fragment Price(place dst, syntax book, n:word=(word({book}_Book::Buy) +% Rates::{book}[0]))
  dst = n
"""
        lib = """import helper (Price)
codes Left_Book = Buy=7
codes Right_Book = Buy=8
fragment Relay(place dst, syntax `col`)
  static for {`col`} in [Right]
    expand Price(dst,`col`)
pub fragment Quote(place dst)
  expand Relay(dst,`Left`)
"""
        app = "import lib (Quote)\npub fn main() -> n:word\n  expand Quote(n)\n"
        run = request("run", source=app, path="app.vive", entry="main",
                      files={"lib.vive": lib, "helper.vive": helper})
        self.assertEqual(run["observation"]["result"], 10)

        def pin(src, dep):
            return request("api", path="lib.vive", source=src, files={"helper.vive": dep})["fingerprint"]

        original = pin(lib, helper)
        self.assertNotEqual(pin(lib.replace("Buy=7", "Buy=9"), helper), original)
        self.assertNotEqual(pin(lib, helper.replace("Left:u8", "Other:u8")), original)
        hidden = helper.replace("Buy=12", "Buy=13").replace("Right:u8", "Spare:u8")
        self.assertEqual(pin(lib.replace("Buy=8", "Buy=11"), hidden), original)

    def test_one_default_reads_same_named_catalogs_from_two_callers(self):
        leaf = """pub fragment Price(place dst, syntax key, n:word=word({key}::Buy))
  dst = dst *% 10 +% n
"""
        relay = """import leaf (Price)
codes Rates = Buy=3
pub fragment Quote(place dst, syntax book)
  static for key in [Rates,book]
    expand Price(dst,key)
"""
        lib = """import relay (Quote)
codes Rates = Buy=4
pub fragment Pair(place dst)
  expand Quote(dst,Rates)
"""
        app = "import lib (Pair)\npub fn main() -> n:word\n  n = 0\n  expand Pair(n)\n"

        def pin(caller, middle):
            return request("api", path="lib.vive", source=caller,
                           files={"relay.vive": middle, "leaf.vive": leaf})["fingerprint"]

        repeated = relay.replace("key in [Rates,book]", "(key,kind) in [(Rates,X),(Rates,X),(book,X),(Rates,X)]")
        for body, price in ((relay, 34), (repeated, 3343)):
            files = {"lib.vive": lib, "relay.vive": body, "leaf.vive": leaf}
            run = request("run", source=app, path="app.vive", files=files, entry="main")
            self.assertEqual(run["observation"]["result"], price)
            before = pin(lib, body)
            self.assertNotEqual(pin(lib.replace("Buy=4", "Buy=5"), body), before)
            self.assertNotEqual(pin(lib, body.replace("Buy=3", "Buy=5")), before)

    def test_a_private_input_alias_keeps_the_inner_column_in_a_syntax_default(self):
        lib = """codes Left_Offer = Price=21
codes Right_Offer = Price=13
fragment Price(place dst,syntax key,syntax n=word({key}_Offer::Price))
  dst = n
fragment Relay(place dst,syntax root,syntax key=root)
  static for key in [Left]
    expand Price(dst,{key})
pub fragment Read(place dst)
  static for {key} in [Right]
    expand Relay(dst,{key})
"""
        app = 'import lib (Read)\npub fn main() -> dst:word\n  expand Read(dst)'

        def observe(source):
            run = request('run', path='app.vive', entry='main', source=app, files={'lib.vive': source})
            return run['observation']['result'], request('api', path='lib.vive', source=source)['fingerprint']

        value, approval = observe(lib)
        self.assertEqual(value, 21)
        self.assertEqual(observe(lib.replace('Price=13', 'Price=99')), (21, approval))
        value, changed = observe(lib.replace('Price=21', 'Price=99'))
        self.assertEqual(value, 99)
        self.assertNotEqual(changed, approval)

    def test_indexed_default_keeps_the_table_selected_by_a_private_caller(self):
        lib = """table Price_Left u8
  7
table Price_Right u8
  8
fragment Get(place dst, syntax book, n:word=word(Price_{book}[0]))
  dst = n
fragment Relay(place dst, syntax col)
  static for `col` in [Right]
    expand Get(dst,{col})
pub fragment Quote(place dst)
  expand Relay(dst,Left)
"""
        app = "import lib (Quote)\npub fn main() -> n:word\n  expand Quote(n)\n"
        result = request("run", path="app.vive", entry="main", source=app, files={"lib.vive": lib})
        self.assertEqual(result["observation"]["result"], 7)

        def pin(text):
            return request("api", path="lib.vive", source=text)["fingerprint"]

        self.assertNotEqual(pin(lib.replace("Price_Left", "Spare")), pin(lib))
        self.assertEqual(pin(lib.replace("Price_Right", "Spare")), pin(lib))

    def test_marked_column_prices_the_catalog_named_by_its_cell(self):
        lib = """codes item = Fee=17
codes Other = Fee=12
fragment Get(place dst, syntax key, n:word=word({key}::Fee))
  dst = n
pub fragment Quote(place dst, place item)
  static for {item} in [item]
    static for item in [Other]
      expand Get(dst,{item})
"""
        app = "import lib (Quote)\npub fn main(src:bytes) -> n:word\n  expand Quote(n,src)\n"

        def observe(body, value):
            result = request("run", path="app.vive", source=app, files={"lib.vive": body},
                             entry="main", inputs=["hex:02"])
            self.assertEqual(result["observation"]["result"], value)
            return request("api", path="lib.vive", source=body)["fingerprint"]

        pin = observe(lib, 17)
        self.assertNotEqual(observe(lib.replace("Fee=17", "Fee=8"), 8), pin)
        self.assertEqual(observe(lib.replace("Fee=12", "Fee=8"), 17), pin)

        buf = lib.replace("codes item = Fee=17", "table item u8\n  17").replace("{key}::Fee", "{key}[0]")
        self.assertEqual(observe(buf, 2), observe(buf.replace("table item", "table Spare"), 2))

    def test_public_defaults_preserve_another_callers_selection(self):
        helper = """codes rate = Local=6
pub fragment Price(place dst, syntax plan, syntax book, n:word=(word({book}_Book::Buy) +% word({plan}::Local)))
  dst = n
"""
        lib = """import helper (Price)
codes i_Book = Buy=11
codes j_Book = Buy=12
codes col_Book = Buy=13
fragment Relay(place dst, syntax source, syntax col)
  static for {col} in [j]
    expand Price(dst,source,col)
pub fragment Quote(place dst, syntax rate, syntax name=`i`)
  expand Relay(dst,rate,name)
"""
        other = lib.replace("for {col}", "for col").replace("source,col)", "source,`col`)")
        other = other.replace("name=`i`", "name=i")
        for body, calls in ((lib, [("", 11)]), (other, [("", 13), (",`col`", 12)])):
            def pin(provider, leaf=helper):
                return request("api", path="lib.vive", source=provider, files={"helper.vive": leaf})["fingerprint"]

            original = pin(body)
            self.assertEqual(pin(body, helper.replace("Local=6", "Local=9")), original)
            for arg, value in calls:
                app = ("import lib (Quote)\ncodes Plan = Local=1\n"
                       f"pub fn main() -> n:word\n  expand Quote(n,Plan{arg})\n")
                run = request("run", source=app, path="app.vive", entry="main",
                              files={"lib.vive": body, "helper.vive": helper})
                self.assertEqual(run["observation"]["result"], value + 1)
                self.assertNotEqual(pin(body.replace(f"Buy={value}", "Buy=99")), original)

    def test_quoted_component_uses_the_supplied_column_in_either_scope(self):
        source = """codes Book_pear = Buy=7
codes Book_lime = Buy=8
codes col = Buy=9
fragment Price(place out, syntax book,n:word=word(Book_{book}::Buy))
  out = n
pub fragment Quote(place out, syntax {`col`}=pear)
  static for col in [pear]
    static for {col} in [lime]
      expand Price(out,`col`)
"""
        reverse = source.replace("for col in [pear]", "for {col} in [pear]")
        reverse = reverse.replace("for {col} in [lime]", "for col in [lime]")
        app = "import lib (Quote)\npub fn main()-> n:word\n  expand Quote(n)\n"
        for body, value in ((source, 8), (reverse, 7), (source.replace("Book_{book}", "{book}"), 9)):
            run = request("run", path="app.vive", source=app, files={"lib.vive": body}, entry="main")
            self.assertEqual(run["observation"]["result"], value)
            pin = request("api", path="lib.vive", source=body)["fingerprint"]
            for price in (7, 8, 9):
                changed = request("api", path="lib.vive", source=body.replace(f"Buy={price}", "Buy=19"))
                self.assertEqual(changed["fingerprint"] != pin, price == value)

    def test_review_joins_a_quoted_component_with_an_open_catalog_slot(self):
        text = """codes Book_apple_b_b = Buy=7
codes Book_apple_c_c = Buy=8
codes Book_apple_b_c = Buy=9
fragment Price(place out, syntax book, syntax {`side`}, n:word=word(Book_{book}_{`side`}_{`side`}::Buy))
  out = n
pub fragment Quote(place out, syntax flavor=b)
  expand Price(out,`apple`,flavor)
"""
        app = "import lib (Quote)\npub fn main()-> n:word\n  expand Quote(n,c)\n"
        fixed = text.replace("`apple`,flavor", "`apple`,b")
        for src, answer in ((text, 8), (fixed, 7)):
            run = request("run", source=app, path="app.vive", files={"lib.vive": src}, entry="main")
            self.assertEqual(run["observation"]["result"], answer)
            pin = request("api", path="lib.vive", source=src)["fingerprint"]
            for price in (7, 8, 9):
                changed = request("api", path="lib.vive", source=src.replace(f"Buy={price}", "Buy=19"))
                self.assertEqual(changed["fingerprint"] != pin, price in (7, answer))

    def test_open_catalog_columns_keep_joint_choices(self):
        lib = """codes Low = Low=90 High=2
codes High = Low=3 High=91
fragment Emit(syntax slots)
  static for slots in [(Low,High)]
    Entry {Book}::{Kind}
pub family Make(name,lhs,rhs)
  static codes Cell_{name} columns price:u8
    expand Emit((lhs,rhs))
  pub fn {name}(i:word):word
    return Cell_{name}::price[i]
"""
        app = "import lib (Make)\ninstantiate Make(first,Book,Kind)\ninstantiate Make(second,Kind,Book)\n"

        def observe(source):
            pin = request("api", path="lib.vive", source=source)["fingerprint"]
            values = [request("run", path="app.vive", source=app, files={"lib.vive": source},
                              entry=entry, inputs=[0])["observation"]["result"] for entry in ("first", "second")]
            return pin, values

        nested = lib.replace("Emit((lhs,rhs))", "Emit(lhs,rhs)").replace(
            "fragment Emit(syntax slots)\n  static for slots in [(Low,High)]\n    Entry {Book}::{Kind}",
            "fragment Price(syntax fee={Book}::{Kind})\n  Entry fee\n"
            "fragment Emit(syntax first, syntax last)\n  static for {first} in [Low]\n"
            "    static for {last} in [High]\n      expand Price()")
        routed = lib.replace("name,lhs,rhs)", "name,lhs,rhs,flag=true)").replace(
            "syntax slots)", "syntax slots,syntax flag)").replace("Emit((lhs,rhs))", "Emit((lhs,rhs),flag)").replace(
            "    Entry {Book}::{Kind}",
            "    expand Route(flag)\nfragment Route(syntax flag)\n"
            "  static if flag\n    expand Price({Book},{Kind})\n"
            "  static else\n    expand Price({Book},{Side})\n"
            "fragment Price(syntax book,syntax item)\n  Entry {book}::{item}")
        for source in (lib, nested, routed):
            pin, values = observe(source)
            self.assertEqual(values, [2, 3])
            self.assertEqual(observe(source.replace("=90", "=80").replace("=91", "=81")), (pin, values))
            for before, after, expected in [("High=2", "High=7", [7, 3]), ("Low=3", "Low=8", [2, 8])]:
                changed, results = observe(source.replace(before, after))
                self.assertEqual(results, expected)
                self.assertNotEqual(changed, pin)

    def test_fixed_name_suffixes_use_the_spelling_or_the_computed_amount(self):
        literal = """type Frame4K = u32
type FrameHD = u16
fragment Bits(place dst,syntax stem,syntax size)
  dst = {stem}{size}.bit_width
pub fragment Read(place dst)
  expand Bits(dst,Frame,4K)
"""
        computed = """codes Amount = Tag=3
type Frame6 = u32
type Frame4 = u16
fragment Bits(place dst,syntax size,syntax key=Frame{(size*2)})
  dst = {key}.bit_width
pub fragment Read(place dst)
  expand Bits(dst,Amount::Tag)
"""
        program = "import lib (Read)\ncodes Amount = Tag=2\npub fn main() -> dst:word\n  expand Read(dst)\n"

        def pin(text):
            return request("api", path="lib.vive", source=text)["fingerprint"]

        for provider in (literal, computed, computed.replace("Amount::Tag", "(Amount::Tag)")):
            with self.subTest(call=provider.splitlines()[-1]):
                result = request("run", path="app.vive", source=program, files={"lib.vive": provider}, entry="main")
                self.assertEqual(result["observation"]["result"], 32)
                original = pin(provider)
                self.assertEqual(original, pin(provider.replace("u16", "u8")))
                self.assertNotEqual(original, pin(provider.replace("u32", "u64")))
        self.assertNotEqual(pin(computed), pin(computed.replace("Tag=3", "Tag=2")))
        for slot, term, actual in (("book=Amount", "book::Tag", "Amount"), ("k=3", "{k}", "2")):
            opened = computed.replace("Read(place dst)", f"Read(place dst,syntax {slot})")
            opened = opened.replace("Amount::Tag", term)
            caller = program.replace("Read(dst)", f"Read(dst,{actual})")
            result = request("run", path="app.vive", source=caller, files={"lib.vive": opened}, entry="main")
            self.assertEqual(result["observation"]["result"], 16)
            self.assertNotEqual(pin(opened), pin(opened.replace("u16", "u8")))

    def test_a_computed_catalog_keeps_the_module_supplying_its_prefix(self):
        def observe(index, params, price, spare):
            files = {
                "step.vive": f"codes right3 = Fee={spare}\n"
                             f"pub fragment Step(place dst, {params})\n"
                             "  dst = n\n",
                "lib.vive": f"import step (Step)\ncodes right3 = Fee={price}\n"
                            f"pub fragment Read(place dst, syntax index={index})\n  expand Step(dst,right,index)\n",
            }
            pin = request("api", path="lib.vive", files=files)["fingerprint"]
            source = "import lib (Read)\npub fn main() -> result:word\n  expand Read(result)\n"
            result = request("run", path="main.vive", files=files, source=source, entry="main")
            self.assertEqual(result["observation"]["result"], price)
            return pin

        for index, params in (
            (2, "syntax stem, syntax i, n:word=word(stem{(i+1)}::Fee)"),
            (2, "syntax `stem`, syntax i, n:word=word(`stem`{(i+1)}::Fee)"),
            (3, "syntax stem, syntax i, syntax label=stem{i}, n:word=word({label}::Fee)"),
        ):
            original = observe(index, params, 11, 23)
            self.assertNotEqual(original, observe(index, params, 12, 23))
            self.assertEqual(original, observe(index, params, 11, 24))

    def test_an_open_computed_member_prices_decimal_spellings(self):
        def observe(price=11, offset=1, padded=23, shadow=27):
            provider = f"""codes Offset = Base={offset}
codes Price = Fee3=7 Fee4={price} Fee5=19 Fee04={padded} Spare4={shadow}
""" + """fragment Step(place dst, syntax Fee, syntax amount)
  dst = word(Price::Fee{({amount}+Offset::Base)})
pub fragment Read(place dst, syntax i=2)
  expand Step(dst,Spare,i)
"""
            source = "import lib (Read)\npub fn main() -> result:word\n  expand Read(result,3)\n"
            result = request("run", path="main.vive", source=source, files={"lib.vive": provider}, entry="main")
            self.assertEqual(result["observation"]["result"], price if offset == 1 else 19)
            return request("api", path="lib.vive", source=provider)["fingerprint"]

        original = observe()
        self.assertNotEqual(original, observe(price=12))
        self.assertNotEqual(original, observe(offset=2))
        self.assertEqual(original, observe(padded=24))
        self.assertEqual(original, observe(shadow=28))

    def test_a_computed_default_does_not_read_the_unfinished_member(self):
        def review(prefix, selected):
            lib = f"codes Fee = Base={prefix} Base1={selected}\n"
            lib += """pub fragment Read(place dst, static i, price:word=word(Fee::Base{(i)}))
  dst = price
"""
            app = "import lib (Read)\npub fn main() -> r:word\n  expand Read(r,1)\n"
            run = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="main")
            self.assertEqual(run["observation"]["result"], selected)
            return request("api", path="lib.vive", source=lib)["fingerprint"]

        original = review(5, 17)
        self.assertEqual(original, review(7, 17))
        self.assertNotEqual(original, review(5, 18))

    def test_a_whole_member_input_can_select_a_stored_column(self):
        def review(price, argument, kind="word"):
            lib = f"""codes Fee columns rank:{kind}
  Item {price}
fragment Step(place dst, syntax key, n:word=word(Fee::{{key}}))
  dst = n
pub fragment Read(place dst, syntax choice=Item)
  expand Step(dst,{argument})
"""
            app = """import lib (Read)
codes Fee columns rank:word
  Item 71
pub fn main() -> n:word
  expand Read(n,Item.rank)
"""
            result = request("run", path="main.vive", files={"lib.vive": lib}, source=app, entry="main")
            self.assertEqual(result["observation"]["result"], price if argument == "choice" else 0)
            return request("api", path="lib.vive", source=lib)["fingerprint"]

        self.assertNotEqual(review(11, "choice"), review(13, "choice"))
        self.assertEqual(review(11, "Item"), review(13, "Item"))
        self.assertNotEqual(review(11, "choice", "f32"), review(11, "choice", "f64"))

    def test_a_syntax_operand_can_finish_a_code_selection(self):
        def review(selector, amount, other, kind="u8", key="field"):
            term = f"word(Fee::{selector})"
            if selector == "rank field":
                fn = f"pub fragment Read(place dst,syntax field,n:word={term})\n  dst = n"
                arg = ",[0]"
            elif selector == "{`field`}.{field}":
                fn = f"pub fragment Read(place dst,syntax `field`)\n  static for `field` in [Item]\n    dst = {term}"
                arg = ",rank"
            elif selector == "Item dot field":
                fn = (f"fragment Pick(place dst,syntax dot,syntax field)\n  dst = {term}\n"
                      "pub fragment Read(place dst)\n  expand Pick(dst,.,rank)")
                arg = ""
            else:
                fn = f"pub fragment Read(place dst,syntax {key})\n  dst = {term}"
                arg = ",.rank"
            src = f"codes Fee columns rank:{kind}\n  Item {amount}\n  Other {other}\n{fn}\n"
            buyer = f"import lib (Read)\npub fn main() -> r:word\n  expand Read(r{arg})\n"
            run = request("run", path="main.vive", source=buyer, files={"lib.vive": src}, entry="main")
            self.assertEqual(run["observation"]["result"], 16777216 if kind == "f32" else amount)
            return request("api", path="lib.vive", source=src)["fingerprint"]

        for selector in ("Item {field}", "Item field", "Item\n    {field}", "Item dot field", "{`field`}.{field}"):
            original = review(selector, 11, 3)
            self.assertNotEqual(original, review(selector, 17, 3))
            self.assertEqual(original, review(selector, 11, 5))
        self.assertNotEqual(review("Item {field}", 11, 3, key="`field`"),
                            review("Item {field}", 17, 3, key="`field`"))
        self.assertNotEqual(review("rank field", 16777217, 3, "f32"),
                            review("rank field", 16777217, 3, "f64"))

    def test_a_relayed_suffix_can_change_a_default_member_to_a_column(self):
        seller = """import step (Pay)
fragment Carry(place dst,syntax tail)
  expand Pay(dst,{tail})
pub fragment Read(place dst,syntax tail=.rank)
  expand Carry(..)
"""
        buyer = """import seller (Read)
codes Fee columns Item:u8 rank:u8
  Item 11 13
pub fn main() -> r:word
  expand Read(r%s)
"""

        def observe(source, prices):
            files = {"seller.vive": seller, "step.vive": source}
            for tail, price in zip(("", ",[0]"), prices):
                result = request("run", path="app.vive", source=buyer % tail, files=files, entry="main")
                self.assertEqual(result["observation"]["result"], price)
            return request("api", path="seller.vive", source=seller, files=files)["templates"]

        for default, term in [("Fee::Item", "`book` tail"), ("Fee", "{`book`}::Item {tail}")]:
            step = f"""codes Fee columns Item:f64 rank:u8
  Item 16777217 5
  Quiet 9 7
pub fragment Pay(place dst,syntax tail,syntax `book`={default},q:word=word({term}))
  dst = q
"""
            pin = observe(step, (5, 16777217))
            self.assertNotEqual(pin, observe(step.replace("f64", "f32"), (5, 16777216)))
            self.assertNotEqual(pin, observe(step.replace("16777217 5", "16777217 8"), (8, 16777217)))
            self.assertEqual(pin, observe(step.replace("Quiet 9 7", "Quiet 9 8"), (5, 16777217)))

    def test_a_partial_code_selection_does_not_read_an_ordinal(self):
        app = "import lib (Read)\npub fn main() -> r:word\n  expand Read(r)\n"

        def review(rows, want):
            lib = """codes Fee columns rank:u8 weight:u8
%s
fragment Step(place dst,syntax op=.weight+Fee::Item.,n:word=word(Fee::Item {op} rank))
  dst = n
pub fragment Read(place dst)
  expand Step(dst)
""" % rows
            run = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="main")
            self.assertEqual(run["observation"]["result"], want)
            return request("api", path="lib.vive", source=lib)["fingerprint"]

        original = review("  Item 5 11\n  Other 1 4", 16)
        self.assertEqual(original, review("  Other 1 4\n  Item 5 11", 16))
        self.assertNotEqual(original, review("  Item 7 11\n  Other 1 4", 18))

    def test_a_list_retains_two_static_suppliers_of_the_same_name(self):
        def review(root, leaf):
            outer = f"""import leaf (Get)
table Low3
  columns Value:{root}
  16777217
pub fragment Read(place dst,static key,syntax other)
  expand Get(dst,key,other)
"""
            inner = f"""table Low3
  columns Value:{leaf}
  16777225
pub fragment Get(place dst,syntax first,static key)
  expand Use(dst,[key,first])
fragment Use(place dst,syntax cells)
  total:word := 0
  static for label in cells
    total=total + word({{label}}{{(1+2)}}::Value[0])
  dst=total
"""
            app = """import lib (Read)
codes Keys = Low=1
pub fn main() -> answer:word
  expand Read(answer,nameof(Keys,1),nameof(Keys,1))
"""
            files = {"lib.vive": outer, "leaf.vive": inner}
            run = request("run", path="main.vive", source=app, files=files, entry="main")
            pin = request("api", path="lib.vive", source=outer, files=files)["fingerprint"]
            return run["observation"]["result"], pin

        base, leaf, root = review("f64", "f64"), review("f64", "f32"), review("f32", "f64")
        self.assertEqual((base[0], leaf[0], root[0]), (33554442, 33554441, 33554441))
        self.assertEqual(len({base[1], leaf[1], root[1]}), 3)

    def test_an_index_can_address_a_byte_within_a_supplied_member(self):
        def review(member):
            lib = f"""codes Fee columns data:bytes
  {member} "p"
pub fragment Read(place dst, syntax key, n:word=word(Fee::{{key}}[0]))
  dst = n
"""
            app = f"import lib (Read)\npub fn main() -> n:word\n  expand Read(n,{member}.data)\n"
            result = request("run", path="main.vive", source=app, files={"lib.vive": lib}, entry="main")
            self.assertEqual(result["observation"]["result"], 112)
            return request("api", path="lib.vive", source=lib)["fingerprint"]

        self.assertNotEqual(review("Item"), review("Else"))

    def test_a_member_can_select_a_file_table_column(self):
        def review(kind, spare, declarations, term, member):
            lib = f"""table Price_A
  columns fee_A:{kind} fee_B:{spare}
  16777217 1
pub family Make name mark key
{declarations}  pub fn name():word => word(Price_{{mark}}::{term})
"""
            app = f"import lib (Make)\ninstantiate Make(read,A,{member})\npub fn main():word => read()?\n"
            result = request("run", path="main.vive", source=app, files={"lib.vive": lib}, entry="main")
            self.assertEqual(result["observation"]["result"], 16777216 if kind == "f32" else 16777217)
            return request("api", path="lib.vive", source=lib)["fingerprint"]

        indexed = ("", "{key}", "fee_A[0]")
        named = ("  codes Price_{mark} columns fee_{mark}:word\n    Item 5\n", "Item.{key}", "fee_A")
        row = ("  codes Price_{mark} columns fee_A:word fee_B:word\n    Item_{mark} 5 6\n",
               "Item_{key}.fee_{key}", "A")
        suffix = (named[0], "Item {key}", ".fee_A")
        for form in (indexed, named, row, suffix):
            self.assertNotEqual(review("f64", "u8", *form), review("f32", "u8", *form))
        for form in (named, row, suffix):
            self.assertEqual(review("f64", "u8", *form), review("f64", "f32", *form))

    def test_a_completed_byte_read_keeps_its_selected_member(self):
        step = """pub fragment Step(place dst,syntax first,syntax second,syntax item=Next.data)
  dst=word(first) +% word(second::{item}[0])
"""
        lib = """import step (Step)
codes Rates columns data:bytes
  Item "p"
  Next "q"
pub fragment Read(place dst,syntax book=Rates)
  expand Step(dst,Rates::Item.data[0],book)
"""
        api = request("api", path="lib.vive", source=lib, files={"step.vive": step})
        use, = api["templates"]["Read"]["expansions"]
        self.assertCountEqual([k.split("::")[-1] for k in use["columnTypes"]], ["Item.data", "Next.data"])

    def test_equal_column_types_keep_their_distinct_suppliers(self):
        step = """pub fragment Step(place dst,syntax first,syntax second,syntax column=fee[0])
  dst=word(first) +% word(second::{column})
"""
        mid = """import step (Step)
table Rates
  columns fee:f64
  16777225
pub fragment Mid(place dst,syntax first,syntax book=Rates)
  expand Step(dst,first,book)
"""
        lib = """import mid (Mid)
table Rates
  columns fee:f64
  16777217
pub fragment Read(place dst,syntax first=Rates::fee[0])
  expand Mid(dst,first)
"""
        def columns(a, b):
            files = {"step.vive": step, "mid.vive": mid.replace("f64", b)}
            api = request("api", path="lib.vive", source=lib.replace("f64", a), files=files)
            use, = api["templates"]["Read"]["expansions"]
            return use["expansions"][0]["columnTypes"]

        same = columns("f64", "f64")
        left, right = columns("f32", "f64"), columns("f64", "f32")
        self.assertEqual(list(same.values()), ["f64", "f64"])
        self.assertEqual(left.keys(), same.keys())
        self.assertEqual(right.keys(), same.keys())
        self.assertNotEqual(left, right)

    def test_an_omitted_index_selects_one_column_of_the_supplied_table(self):
        step = """pub fragment Step(place dst,syntax book,syntax field=fee[0])
  dst=word(book::{field})
"""
        lib = """import helper (Step)
table Rates
  columns fee:f64 other:u8
  1 2
pub fragment Read(place dst,syntax book=Rates)
  expand Step(dst,book)
"""
        api = request("api", path="lib.vive", source=lib, files={"helper.vive": step})
        use, = api["templates"]["Read"]["expansions"]
        self.assertEqual(use["columnTypes"], {"book::fee": "f64"})

    def test_a_declaration_family_reviews_a_qualified_member(self):
        def review(price):
            lib = f"""codes Fee columns rank:word
  Item {price}
pub family Make name key
  pub fn name():word => word(Fee::{{key}})
"""
            main = "import lib (Make)\ninstantiate Make(read,Item.rank)\npub fn main():word => read()?\n"
            result = request("run", path="main.vive", files={"lib.vive": lib}, source=main, entry="main")
            self.assertEqual(result["observation"]["result"], price)
            return request("api", path="lib.vive", source=lib)["fingerprint"]

        self.assertNotEqual(review(11), review(13))

    def test_a_fixed_member_keeps_the_stored_column_spelling(self):
        def review(value, field):
            src = f"""codes Fee columns mask:word
  Item {value}
fragment Step(place dst, syntax key)
  dst = word(Fee::{{key}})
pub fragment Read(place dst)
  static for cell in [Item.{field}]
    expand Step(dst,{{cell}})
"""
            main = "import lib (Read)\npub fn main() -> n:word\n  expand Read(n)\n"
            result = request("run", path="main.vive", source=main, files={"lib.vive": src}, entry="main")
            self.assertEqual(result["observation"]["result"], 1 if field == "mask" else value)
            return request("api", path="lib.vive", source=src)["fingerprint"]

        self.assertNotEqual(review(11, "`mask`"), review(13, "`mask`"))
        self.assertEqual(review(11, "mask"), review(13, "mask"))

    def test_a_static_name_keeps_the_catalog_of_the_capturing_fragment(self):
        app = """import lib (Read)
codes Keys = Low=1
pub fn main() -> n:word
  expand Read(n,nameof(Keys,1))
"""

        def review(first, second, slot, selector, price, spare):
            values = {"static": price, "syntax": spare}
            lib = f"""import middle (Pass)
codes Low_5 = Value={values[first]}
pub fragment Read(place dst, {first} choice)
  expand Pass(dst,choice)
"""
            middle = f"""import last (Get)
codes Low_5 = Value={values[second]}
pub fragment Pass(place dst, {second} key)
  expand Get(dst,key)
"""
            last = f"""codes Low_5 = Value=37
pub fragment Get(place dst, syntax {slot}, n:word=word({selector}::Value))
  dst = n
"""
            files = {"middle.vive": middle, "last.vive": last}
            result = request("run", path="main.vive", source=app, files={**files, "lib.vive": lib}, entry="main")
            self.assertEqual(result["observation"]["result"], price)
            return request("api", path="lib.vive", source=lib, files=files)["fingerprint"]

        for roles in (("static", "syntax", "tag", "{tag}_{(2+3)}"), ("syntax", "static", "`tag`", "`tag`_5")):
            original = review(*roles, 22, 33)
            self.assertNotEqual(original, review(*roles, 23, 33))
            self.assertEqual(original, review(*roles, 22, 34))

    def test_a_label_swap_between_static_suppliers_changes_both_approvals(self):
        app = """import lib (Read)
codes Keys = High=1
pub fn main() -> n:word
  expand Read(n,nameof(Keys,1),nameof(Keys,1))
"""

        def prices(first, second):
            lib = f"""import last (Get)
codes High_Cost = Paid={first} Spare={second}
codes Low_Cost = Paid=1 Spare=2
pub fragment Read(place dst,static key,syntax other)
  expand Get(dst,key,other)
"""
            last = f"""codes High_Cost = Paid={second} Spare={first}
codes Low_Cost = Paid=2 Spare=1
type Paid = u8
type Spare = u16
pub fragment Get(place dst,syntax a,static b)
  static one := nameof({{a}}_Cost,1)
  static two := nameof({{b}}_Cost,1)
  dst = sizeof<{{one}}>() *% 3 +% sizeof<{{two}}>()
"""
            files = {"last.vive": last}
            result = request("run", path="main.vive", source=app, files={**files, "lib.vive": lib}, entry="main")
            self.assertEqual(result["observation"]["result"], 3 * first + second)
            report = request("api", path="lib.vive", source=lib, files=files)["templates"]["Read"]
            return set(report["expansions"][0]["constants"].items())

        old, new = prices(1, 2), prices(2, 1)
        self.assertTrue(old - new)
        self.assertTrue(new - old)

    def test_a_caller_catalog_can_select_another_lexical_type_through_a_list(self):
        app = """import lib (Read)
codes Low_Cost = Outside=1
pub fn main() -> n:word
  expand Read(n,Low)
"""
        lib = """codes Low_Cost = Local=1
type Local = u8
type Outside = u16
pub fragment Read(place dst,syntax item)
"""
        local = """  expand Relay(dst,item)
fragment Relay(place dst,syntax key)
  expand Use(dst,[(1,key)])
fragment Use(place dst,syntax cells)
  static for (j,x) in cells
    static label := nameof({x}_Cost,1)
    dst = sizeof<{label}>()
"""
        default = """  static for (j,x) in [(1,item)]
    expand Take(dst,nameof({x}_Cost,1))
fragment Take(place dst,static label,n:word=sizeof<{label}>())
  dst = n
"""
        for body in (local, default):
            source = lib + body
            for size, width in ((2, "u16"), (4, "u32")):
                text = source.replace("u16", width)
                run = request("run", path="main.vive", source=app, files={"lib.vive": text}, entry="main")
                self.assertEqual(run["observation"]["result"], size)
                api = request("api", path="lib.vive", source=text)
                self.assertEqual(api["aliases"]["Outside"]["resolved"]["kind"], width)

    def test_a_guarded_label_keeps_the_supplier_of_its_list_cell(self):
        app = """import lib (Read)
codes Keys = High=1
pub fn main() -> n:word
  expand Read(n,nameof(Keys,1),nameof(Keys,1))
"""
        prices = "codes High_Cost = Paid=1 Spare=2\ncodes High_Rate = Fee=9\n"
        lib = "import relay (Pass)\n" + prices + """pub fragment Read(place dst,static key,syntax other)
  expand Pass(dst,key,other,other)
"""
        relay = "import inner (Relay)\n" + prices + """pub fragment Pass(place dst,syntax a,static key,syntax next)
  expand Relay(dst,a,key,next)
"""
        inner = prices + """type Paid = u8
type Spare = u16
pub fragment Relay(place dst,syntax first,syntax second,static key)
  expand Use(dst,[(1,first),(2,second),(3,key)])
fragment Use(place dst,syntax cells)
  static for (j,cell) in cells
    static if j == 2
"""
        inline = """      static label := nameof({cell}_Cost,1)
      dst = sizeof<{label}>() +% word({cell}_Rate::Fee)
"""
        call = """      expand Take(dst,nameof({cell}_Cost,1),cell)
fragment Take(place dst,static label,syntax arg,n:word=word({arg}_Rate::Fee))
  dst = sizeof<{label}>() +% n
"""
        for body in (inline, call):
            files = {"lib.vive": lib, "relay.vive": relay, "inner.vive": inner + body}
            original = request("api", path="lib.vive", source=lib, files=files)
            self.assertNotIn("vvlocal_", str(original["templates"]))
            for file in files:
                selected = file == "relay.vive"
                for old, new, expected in (("Paid=1 Spare=2", "Paid=2 Spare=1", 11), ("Fee=9", "Fee=8", 9)):
                    changed = {**files, file: files[file].replace(old, new)}
                    run = request("run", path="main.vive", source=app, files=changed, entry="main")
                    self.assertEqual(run["observation"]["result"], expected if selected else 10)
                    review = request("api", path="lib.vive", source=changed["lib.vive"], files=changed)
                    self.assertEqual(review["fingerprint"] != original["fingerprint"], selected)

    def test_a_forwarded_static_input_keeps_an_omitted_price_open(self):
        def observe(price):
            lib = f"codes Prices1 = slot3=11 slot4={price}\n"
            lib += """fragment Step(place dst, static shelf=1, static k=3, n:word=word(Prices{shelf}::slot{k}))
  dst = n
pub fragment Read(place dst, static amount=3)
  expand Step(dst,1,{amount})
"""
            main = "import lib (Read)\npub fn main() -> result:word\n  expand Read(result,4)\n"
            result = request("run", path="main.vive", source=main, files={"lib.vive": lib}, entry="main")
            self.assertEqual(result["observation"]["result"], price)
            return request("api", path="lib.vive", source=lib)["fingerprint"]

        self.assertNotEqual(observe(13), observe(14))

    def test_a_projected_column_prices_its_resolved_name(self):
        price = """codes Base_Tag = A=2
codes Cost = A=2
fragment Price(syntax fee)
  Key fee
fragment Write(syntax column)
  static for {column} in [Cost]
    expand Price({Base_Tag}::A)
pub family Make(name)
  static codes Cell columns k:u8
    static for root in [Base]
      expand Write({root}_Tag)
  pub fn {name}(i:word):word
    return Cell::k[i]
"""

        def observe(source):
            pin = request("api", path="price.vive", source=source)["fingerprint"]
            result = request("run", path="app.vive", source="import price (Make)\ninstantiate Make(probe)\n",
                             files={"price.vive": source}, entry="probe", inputs=[0])
            return pin, result["observation"]["result"]

        private = "codes Other = A=3\n" + price.replace(
            "static for {column} in [Cost]\n    expand",
            "static for Base_Tag in [Cost]\n    static for {column} in [Other]\n      expand")
        claimed = "codes Other = A=3\n" + price.replace(
            "Write(syntax column)", "Write(syntax column, syntax Base_Tag=Cost)").replace(
            "for {column} in [Cost]", "for column in [(Other,Other)]").replace(
            "Write({root}_Tag)", "Write((Base_Tag,Tail))")
        for source in (price, private, claimed):
            pin, value = observe(source)
            self.assertEqual(value, 2)
            unused = source.replace("Base_Tag = A=2", "Base_Tag = A=8").replace("Other = A=3", "Other = A=9")
            self.assertEqual(observe(unused), (pin, 2))
            edited, result = observe(source.replace("Cost = A=2", "Cost = A=8"))
            self.assertEqual(result, 8)
            self.assertNotEqual(edited, pin)

    def test_supplied_rows_keep_the_issuer_of_same_named_catalogs(self):
        def rates(n):
            return f'codes Low = Low={n}\ncodes Low_Code columns text:bytes\n  Low "{n}"\n'

        helper = rates(7) + """pub fragment Visit(syntax names,syntax rows)
  static for names in rows
"""
        direct = "    Entry {Book}::{Kind} ({Volume}_Code::{Item}.text)\n"
        forwarded = """    expand Relay()
fragment Relay()
  expand Row()
fragment Row(syntax fee={Book}::{Kind},syntax piece={Volume}_Code::{Item})
  Entry fee (piece.text)
"""
        relay = "import helper (Visit)\n" + rates(3) + """pub fragment Quote(syntax names,syntax prior,syntax previous=prior)
  expand Visit(names,[(previous,Low,previous,Low)])
"""
        lib = "import relay (Quote)\n" + rates(2) + """pub family Make(name,a,b,c,d)
  static codes Cell columns price:u8 data:bytes
    expand Quote((a,b,c,d),Low)
  pub fn {name}(i:word):word
    return 256 *% Cell::price[i] +% Cell::Entry.data[0]
"""

        def pin(files):
            return request("api", path="app.vive", source="pub import lib (Make)", files=files)["fingerprint"]

        for body in (direct, forwarded):
            files = {"helper.vive": helper + body, "relay.vive": relay, "lib.vive": lib}
            before = pin(files)
            for path, value in (("helper.vive", 7), ("relay.vive", 3), ("lib.vive", 2)):
                edits = ((f"Low={value}", "Low=5", 256), (f'"{value}"', '"5"', 1))
                for old, new, scale in edits:
                    changed = {**files, path: files[path].replace(old, new)}
                    for labels, n in (("Book,Kind,Volume,Item", 2), ("Kind,Book,Item,Volume", 3)):
                        call = f"import lib (Make)\ninstantiate Make(probe,{labels})"
                        run = request("run", path="app.vive", source=call, files=changed, entry="probe", inputs=[0])
                        expected = 256 * n + ord(str(n)) + (scale * (5 - n) if value == n else 0)
                        self.assertEqual(run["observation"]["result"], expected)
                    self.assertEqual(pin(changed) != before, value != 7)

        # Only the numeric columns vary. The byte piece is always supplied by the caller.
        fixed = lib.replace("name,a,b,c,d", "name,a,b").replace("(a,b,c,d)", "(a,b,Volume,Item)")
        files = {"helper.vive": helper + forwarded, "relay.vive": relay, "lib.vive": fixed}
        self.assertEqual(pin(files), pin({**files, "helper.vive": files["helper.vive"].replace('"7"', '"5"')}))
        self.assertNotEqual(pin(files), pin({**files, "lib.vive": fixed.replace('"2"', '"5"')}))

    def test_a_projected_guard_retains_the_column_and_lexical_suppliers(self):
        helper = """codes Gate_Switch columns cost:u8 cold:u8
  Tag_On 0 9
codes Bias = Mark=0
pub fragment Visit(syntax names,syntax rows)
  static for names in rows
    static if {Book}_Switch :: Tag_{Kind} . cost == Bias::Mark
      Pick 7
    static else
      Pick 8
"""
        lib = """import helper (Visit)
codes Gate_Switch columns cost:u8 cold:u8
  Tag_On 1 9
codes Bias = Mark=1
pub family Make(name)
  static codes Choices columns price:u8
    expand Visit((Book,Kind),[(`Gate`,On)])
  pub fn {name}(i:word):word
    return Choices::price[i]
"""
        def inspect(files):
            pin = request("api", path="app.vive", source="pub import lib (Make)", files=files)
            run = request("run", path="app.vive", source="import lib (Make)\ninstantiate Make(probe)",
                          files=files, entry="probe", inputs=[0])
            return pin["fingerprint"], run["observation"]["result"]

        call = """expand Select({Book}_Switch::Tag_{Kind}.cost,Bias::Mark)
fragment Select(syntax amount,syntax threshold)
    static if amount == threshold"""
        protected = """expand Select({Book},{Kind})
fragment Select(syntax `a`,syntax `b`)
    static if `a`_Switch::Tag_`b`.cost == Bias::Mark"""
        test = "static if {Book}_Switch :: Tag_{Kind} . cost == Bias::Mark"
        member = """expand Select({Book}_Switch::Tag_{Kind},Bias::Mark)
fragment Select(syntax row,syntax threshold,syntax field=cost)
  expand Decide(({row}.{field} + 0),threshold)
fragment Decide(syntax amount,syntax threshold)
    static if amount == threshold"""
        suffix = member.replace("field=cost", "`suffix`=st").replace("{field}", "co`suffix`")
        direct = """expand Select({Book}_Switch::Tag_{Kind},Bias::Mark)
fragment Select(syntax row,syntax threshold,syntax field=cost)
  static for `field` in [cold]
    static if {row}.{field} == threshold"""
        shadow = suffix.replace("  expand Decide(", "  static for {`suffix`} in [ld]\n    expand Decide(")
        spaced = test.replace(" :: ", " {sep} ")
        forwarded = call.replace("{Book}_Switch::Tag_{Kind}.cost", "({Book}_Switch {sep} Tag_{Kind} {dot} cost)")
        for form in (test, call, protected, member, suffix, direct, shadow, spaced, forwarded):
            source = helper.replace(test, form)
            if "{sep}" in form:
                source = source.replace("syntax rows)", "syntax rows,syntax sep=::,syntax dot=.)")
            files = {"lib.vive": lib, "helper.vive": source}
            before, value = inspect(files)
            self.assertEqual(value, 8)
            for path, old, new, active in (
                ("lib.vive", "On 1", "On 0", True),
                ("lib.vive", "On 1 9", "On 1 8", False),
                ("helper.vive", "On 0", "On 1", False),
                ("lib.vive", "Mark=1", "Mark=0", False),
                ("helper.vive", "Mark=0", "Mark=1", True),
            ):
                pin, value = inspect({**files, path: files[path].replace(old, new)})
                self.assertEqual((pin != before, value), (active, 7 if active else 8))

    def test_public_separator_default_can_instead_name_a_member(self):
        helper = """pub fragment Visit(syntax names,syntax rows,syntax mode,syntax op)
  static for names in rows
    static if mode == 0
      static if {Book} {op} {Kind} == 1
        Pick 7
      static else
        Pick 8
    static else
      static if {Book} :: {op} == 4
        Pick 7
      static else
        Pick 8
"""
        lib = """import helper (Visit)
codes Fee = First=1 Later=4
pub family Make(name,mode,op=::)
  static codes Choices columns cost:u8
    expand Visit((Book,Kind),[(Fee,First)],mode,op)
  pub fn {name}(i:word):word
    return Choices::cost[i]
"""
        def inspect(definition):
            files = {"lib.vive": definition, "helper.vive": helper}
            pin = request("api", path="app.vive", source="pub import lib (Make)", files=files)
            results = [request("run", path="app.vive", files=files, entry="probe", inputs=[0],
                               source=f"import lib (Make)\ninstantiate Make(probe,{args})")
                       for args in ("0", "1,Later")]
            return pin["fingerprint"], [run["observation"]["result"] for run in results]

        before, original = inspect(lib)
        after, edited = inspect(lib.replace("Later=4", "Later=6"))
        self.assertEqual((original, edited), ([7, 7], [7, 8]))
        self.assertNotEqual(before, after)

    def test_a_projected_member_can_vary_in_only_one_catalog_row(self):
        lib = """import helper (Visit)
codes Fee columns rank:u8
  Item 2
  Spare 3
codes Tide columns rank:u8
  Item 4
  Spare 5
pub family Make(name,op=.,which=Item)
  static codes Cell columns price:u8
    expand Visit((Book,Kind,Id),[(Fee,which,A),(Tide,Item,B)],op)
  pub fn {name}(i:word):word
    return Cell::price[i]
"""
        guard = "static if ({Book}::{Kind} op rank) == 3"
        helper = """codes Fee columns rank:u8
  Item 6
pub fragment Visit(syntax names,syntax rows,syntax op)
  static for names in rows
    """ + guard + """
      Pick{Id} 7
    static else
      Pick{Id} 8
"""
        nested = helper.replace(guard, """expand Decide(({Book}::{Kind} op rank),{Id})
fragment Decide(syntax amount,syntax Id)
    static if amount == 3""")
        buyer = "import lib (Make)\ninstantiate Make(probe,.,Spare)"

        def inspect(provider, visitor, relay=None):
            files = {"lib.vive": provider, "helper.vive": visitor}
            if relay:
                files["relay.vive"] = relay
            pin = request("api", path="app.vive", source="pub import lib (Make)", files=files)
            run = request("run", path="app.vive", source=buyer, files=files, entry="probe", inputs=[0])
            return pin["fingerprint"], run["observation"]["result"]

        for visitor in (helper, nested):
            before, value = inspect(lib, visitor)
            changed, edited = inspect(lib.replace("Spare 3", "Spare 9"), visitor)
            self.assertEqual((value, edited), (7, 8))
            self.assertNotEqual(before, changed)
            self.assertEqual(inspect(lib.replace("Spare 5", "Spare 9"), visitor), (before, 7))
            self.assertEqual(inspect(lib, visitor.replace("Item 6", "Item 9")), (before, 7))

        relay = """import helper (Visit)
codes Fee columns rank:u8
  Item 4
  Spare 5
pub fragment Quote(syntax first, syntax kind, syntax pass)
  expand Visit((Book,Kind,Id),[(first,kind,A),(Fee,kind,B)],pass)
"""
        via = lib.replace("helper (Visit)", "relay (Quote)").replace(
            "Visit((Book,Kind,Id),[(Fee,which,A),(Tide,Item,B)],op)", "Quote(Fee,which,op)")
        before, _ = inspect(via, nested, relay)
        self.assertNotEqual(before, inspect(via.replace("Spare 3", "Spare 9"), nested, relay)[0])
        self.assertNotEqual(before, inspect(via, nested, relay.replace("Spare 5", "Spare 9"))[0])

        # The relay writes the row, but the catalog comes from Make's default.
        offered = via.replace("which=Item)", "which=Item,book=Fee)").replace("Quote(Fee,", "Quote(book,")
        single = relay.replace("[(first,kind,A),(Fee,kind,B)]", "[(first,Spare,A)]")
        before, value = inspect(offered, nested, single)
        changed, edited = inspect(offered.replace("Spare 3", "Spare 9"), nested, single)
        self.assertEqual((value, edited), (7, 8))
        self.assertNotEqual(before, changed)
        self.assertEqual(inspect(offered, nested, single.replace("Spare 5", "Spare 9")), (before, 7))

    def test_projected_syntax_keeps_each_part_of_a_completed_read_in_scope(self):
        helper = """pub fragment Visit(syntax names,syntax rows,syntax op)
  static for names in rows
    expand Decide(({Book} {op} {Kind}))
fragment Decide(syntax value)
  static if value == 5
    Pick 7
  static else
    Pick 8
"""
        lib = """import helper (Visit)
codes Fee = First=1 Later=2
pub family Make(name,op=::)
  static codes Choices columns cost:u8
    expand Visit((Book,Kind),[(Fee,First)],op)
  pub fn {name}(i:word):word
    return Choices::cost[i]
"""
        buyer = "import lib (Make)\ncodes Fee = First=3\ninstantiate Make(probe,::Later+Fee::)"
        def inspect(definition, visitor, client):
            files = {"lib.vive": definition, "helper.vive": visitor}
            pin = request("api", path="app.vive", source="pub import lib (Make)", files=files)
            run = request("run", path="app.vive", source=client, files=files, entry="probe", inputs=[0])
            return pin["fingerprint"], run["observation"]["result"]

        omitted = lib.replace("Make(name,op=::)", "Make(name)").replace("],op)", "])")
        fixed = "codes Fee = First=3\n" + helper.replace("syntax op)", "syntax op=::Later+Fee::)")
        plain = "import lib (Make)\ninstantiate Make(probe)"
        for provider, visitor, client in ((lib, helper, buyer), (omitted, fixed, plain)):
            before, original = inspect(provider, visitor, client)
            after, edited = inspect(provider.replace("Later=2", "Later=4"), visitor, client)
            self.assertEqual((original, edited), (7, 8))
            self.assertNotEqual(before, after)
            if visitor == fixed:
                self.assertNotEqual(before, inspect(omitted, fixed.replace("First=3", "First=4"), plain)[0])

        offered = lib.replace("op=::", "op=::Later+Aux::").replace(
            "pub family", "codes Aux = First=3 Spare=4\npub family")
        supplied = "import lib (Make)\ncodes Aux = First=6\ninstantiate Make(probe,::Later+Aux::)"
        approval, value = inspect(offered, helper, plain)
        self.assertEqual(value, 7)
        self.assertEqual(inspect(offered, helper, supplied), (approval, 8))
        changed, value = inspect(offered.replace("First=3", "First=6"), helper, plain)
        self.assertEqual(value, 8)
        self.assertNotEqual(approval, changed)
        self.assertEqual(inspect(offered.replace("Spare=4", "Spare=5"), helper, plain), (approval, 7))

        prices = """codes Fee columns weight:u8
  First 2
codes Aux columns rank:u8
  First 3"""
        columns = lib.replace("codes Fee = First=1 Later=2", prices).replace(
            "op=::", "op=.weight+Aux::First.")
        direct = """pub fragment Visit(syntax names,syntax rows,syntax op)
  static for names in rows
    static if ({Book}::{Kind} {op} rank) == 5
      Pick 7
    static else
      Pick 8
"""
        before, original = inspect(columns, direct, plain)
        after, edited = inspect(columns.replace("First 3", "First 4"), direct, plain)
        self.assertEqual((original, edited), (7, 8))
        self.assertNotEqual(before, after)

        # The inserted and local terms both spell Fee::First.
        names = omitted.replace("Later=2", "Later=2 Extra=4").replace(
            "])", "],::Later+Fee::Extra+Fee::)")
        nested = """codes Fee = First=3
pub fragment Visit(syntax names,syntax rows,syntax op)
  static for names in rows
    expand Decide({op},{Book},{Kind})
fragment Decide(syntax pass,syntax row,syntax kind)
  static if (row pass kind + Fee::First) == 10
    Pick 7
  static else
    Pick 8
"""
        forwarded = nested.replace(
            "static if (row pass kind + Fee::First)",
            "expand Sum((row pass kind + Fee::First))\nfragment Sum(syntax value)\n  static if value")
        for visitor in (nested, forwarded):
            approval, result = inspect(names, visitor, plain)
            self.assertEqual(result, 7)
            for home, reader in ((names.replace("First=1", "First=5"), visitor),
                                 (names.replace("Extra=4", "Extra=3"), visitor),
                                 (names, visitor.replace("First=3", "First=4"))):
                changed, result = inspect(home, reader, plain)
                self.assertEqual(result, 8)
                self.assertNotEqual(approval, changed)

    def test_projected_quoted_components_keep_their_selected_catalogs(self):
        labels = """codes Low_Price = Tag_High=3
codes Low_Data columns text:bytes
  Tag_High "P"
"""
        helper = labels.replace("=3", "=7").replace('"P"', '"Q"') + """pub fragment Emit(syntax names,syntax rows)
  static for names in rows
"""
        direct = "    Entry {Book}_Price::Tag_{Kind} ({Book}_Data::Tag_{Kind}.text)\n"
        via = """    expand Row({Book},{Kind})
fragment Row(syntax a,syntax b)
  Entry {a}_Price::Tag_{b} ({a}_Data::Tag_{b}.text)
"""
        quoted = """    expand Row({Book},{Kind})
fragment Row(syntax `a`,syntax `b`)
  Entry `a`_Price::Tag_`b` (`a`_Data::Tag_`b`.text)
"""
        provider = "import helper (Emit)\n" + labels + """pub family Make(name)
  static codes Cell columns fee:u8 text:bytes
    expand Emit((Book,Kind),[(`Low`,`High`)])
  pub fn {name}(i:word):word
    return 256 *% Cell::fee[i] +% Cell::Entry.text[0]
"""
        call = "import lib (Make)\ninstantiate Make(probe)"
        shadow = via.replace("  Entry", "  static for a in [Low]\n    Entry")
        hole = quoted.replace("  Entry", "  static for {`a`} in [Low]\n    Entry")
        pair = via.replace("syntax a,", "syntax `a`,").replace("  Entry", "  static for (a,`a`) in [(Low,Low)]\n    Entry")
        nested = via.replace("syntax b)", "syntax {`b`})").replace(
            "  Entry", "  static for b in [High]\n    static for `b` in [Low]\n      Entry")
        for body in (direct, via, quoted, shadow, hole, pair, nested):
            files = {"helper.vive": helper + body, "lib.vive": provider}
            run = request("run", path="app.vive", source=call, files=files, inputs=[0], entry="probe")
            self.assertEqual(run["observation"]["result"], 3 * 256 + ord("P"))
            api = dict(path="app.vive", source="pub import lib (Make)")
            approval = request("api", files=files, **api)["fingerprint"]
            for path, old in (("lib.vive", "=3"), ("lib.vive", '"P"'), ("helper.vive", "=7"), ("helper.vive", '"Q"')):
                changed = files[path].replace(old, "=4" if old.startswith("=") else '"X"')
                pin = request("api", files={**files, path: changed}, **api)["fingerprint"]
                self.assertEqual(pin != approval, path == "lib.vive")

    def test_a_private_default_and_explicit_operand_can_use_different_books(self):
        helper = """codes Low = Fee=7
codes Low_Code columns text:bytes
  Fee "X"
pub fragment Visit(syntax names,syntax rows,syntax Book=Low)
  static for names in rows
    expand Row({Book}::{Kind})
fragment Row(syntax price,syntax piece={Book}_Code::{Kind})
  Entry price (piece.text)
"""
        lib = """import helper (Visit)
codes Low = Fee=2
codes Low_Code columns text:bytes
  Fee "A"
pub family Make(name)
  static codes Cell columns amount:u8 data:bytes
    expand Visit((Book,Kind),[(Low,Fee)])
  pub fn {name}(i:word):word
    return 256 *% Cell::amount[i] +% Cell::Entry.data[0]
"""
        for column in ("Book", "`Book`"):
            files = {"lib.vive": lib.replace("(Book,", "(" + column + ","), "helper.vive": helper}
            call = "import lib (Make)\ninstantiate Make(probe)"
            run = request("run", path="app.vive", source=call, files=files, entry="probe", inputs=[0])
            self.assertEqual(run["observation"]["result"], 256 * 7 + ord("A"))
            api = dict(path="app.vive", source="pub import lib (Make)")
            before = request("api", files=files, **api)["fingerprint"]
            for path, old in (("helper.vive", "=7"), ("helper.vive", '"X"'), ("lib.vive", "=2"), ("lib.vive", '"A"')):
                edit = files[path].replace(old, "=4" if old.startswith("=") else '"Y"')
                pin = request("api", files={**files, path: edit}, **api)["fingerprint"]
                self.assertEqual(pin != before, old in ("=7", '"A"'))

    def test_catalog_hole_prefers_an_explicit_enclosing_column(self):
        source = """codes Low = Buy=3
codes High = Buy=7
pub family Make(name)
  static codes Fees columns fee:u8
    static for {Book} in [Low]
      static for Book in [High]
        Entry {Book}::Buy
  pub fn {name}(i:word):word
    return word(Fees::fee[i])
"""
        app = "import lib (Make)\ninstantiate Make(probe)"
        run = request("run", path="app.vive", source=app, files={"lib.vive": source}, entry="probe", inputs=[0])
        self.assertEqual(run["observation"]["result"], 3)
        pin = lambda s: request("api", path="lib.vive", source=s)["fingerprint"]
        self.assertNotEqual(pin(source), pin(source.replace("=3", "=4")))
        self.assertEqual(pin(source), pin(source.replace("=7", "=4")))

    def test_forwarded_byte_piece_keeps_the_omitted_member(self):
        source = """codes Low columns text:bytes
  High "A"
fragment Write(syntax part)
  Entry (part)
fragment Quote(syntax piece={Book}::{Kind}OTHER)
  expand Write(VALUE)
fragment Emit(syntax names)
  static for names in [(`Low`,`High`)]
    expand Quote()
pub family Make(name)
  static codes Data columns text:bytes
    expand Emit((Book,Kind))
  pub fn {name}():word
    return Data::Entry.text[0]
"""
        call = "import lib (Make)\ninstantiate Make(probe)"
        for other, field in (("", "piece.text"), (",syntax data=piece.text", "data")):
            provider = source.replace("OTHER", other).replace("VALUE", field)
            pins = []
            for letter in "AB":
                lib = provider.replace('"A"', f'"{letter}"')
                run = request("run", path="app.vive", source=call, files={"lib.vive": lib}, entry="probe")
                self.assertEqual(run["observation"]["result"], ord(letter))
                pins.append(request("api", path="lib.vive", source=lib)["fingerprint"])
            self.assertNotEqual(*pins)

    def test_equal_statement_rows_keep_both_private_prices(self):
        helper = """codes A = B=3
pub fragment Sum(place dst,syntax fields,syntax prior,syntax rows=[(prior,B),(A,B)])
  static for {fields} in rows
    dst +%= word({Book}::{Item})
"""
        lib = """import helper (Sum)
codes A = B=2
pub fragment Read(place dst)
  expand Sum(dst,(Book,Item),A)
"""
        app = "import lib (Read)\npub fn probe() -> dst:word\n  dst = 0\n  expand Read(dst)"
        files = {"helper.vive": helper, "lib.vive": lib}
        api = dict(path="app.vive", source="pub import lib (Read)")
        before = request("api", files=files, **api)["fingerprint"]
        for path, price, expected in (("lib.vive", 2, 10), ("helper.vive", 3, 9)):
            changed = {**files, path: files[path].replace(f"B={price}", "B=7")}
            run = request("run", path="app.vive", source=app, files=changed, entry="probe")
            self.assertEqual(run["observation"]["result"], expected)
            self.assertNotEqual(request("api", files=changed, **api)["fingerprint"], before)

    def test_forwarded_column_keeps_its_catalog(self):
        reader = """codes Rates columns fee:f32
  fee 11
pub fragment Read(place out, syntax item)
  out = item[0]
"""
        quote = """import reader (Read)
codes Rates columns fee:u8
  fee 7
pub fragment Quote(place out, syntax cell=Rates::fee)
  expand Read(out, cell)
"""
        files = {'reader.vive': reader, 'lib.vive': quote}
        api = dict(path='app.vive', files=files, source='pub import lib (Quote)')
        call = dict(api, source='import lib (Quote)\npub fn main()-> n:word\n  expand Quote(n)\n', entry='main')
        old = request('api', **api)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 7)
        files['reader.vive'] = reader.replace('fee:f32', 'fee:u8')
        self.assertEqual(request('api', **api)['fingerprint'], old)
        files['lib.vive'] = quote.replace('fee:u8', 'fee:f32')
        with self.assertRaises(Diagnostic):
            request('run', **call)
        self.assertNotEqual(request('api', **api)['fingerprint'], old)

    def test_syntax_inputs_can_supply_a_selector_and_its_index(self):
        decl = """codes Rates columns fee:u8
  Day 3
  Night 9
pub fragment Quote(place out, syntax book=Rates, syntax suffix=:fee[1])
  out = {book}:{suffix}
"""
        files = {'lib.vive': decl}
        api = dict(path='app.vive', files=files, source='pub import lib (Quote)')
        call = dict(api, source='import lib (Quote)\npub fn main()-> n:word\n  expand Quote(n)\n', entry='main')
        old = request('api', **api)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 9)
        files['lib.vive'] = decl.replace('fee:u8', 'fee:f32')
        with self.assertRaises(Diagnostic):
            request('run', **call)
        self.assertNotEqual(request('api', **api)['fingerprint'], old)

    def test_iteration_and_a_scalar_bound_can_select_different_tables(self):
        decl = """import "rates.vive" as T
table T u8 offsets End u8
  4 8
pub fragment Quote(place out, syntax list=T.rows)
  n := 0
  for i in (list)[0]..13
    n +%= i
  for v in ((list)[0])
    n +%= v
  out = n
"""
        rates = 'pub table rows u16\n  11\n'
        files = {'lib.vive': decl, 'rates.vive': rates}
        api = dict(path='app.vive', files=files, source='pub import lib (Quote)')
        call = dict(api, source='import lib (Quote)\npub fn main()-> n:word\n  expand Quote(n)\n', entry='main')
        old = request('api', **api)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 35)
        for body, prices in ((decl.replace(' offsets End u8', ''), rates),
                             (decl, rates.replace('u16', 'f32'))):
            files.update({'lib.vive': body, 'rates.vive': prices})
            with self.assertRaises(Diagnostic):
                request('run', **call)
            self.assertNotEqual(request('api', **api)['fingerprint'], old)

    def test_computed_member_default_keeps_its_amount_supplier(self):
        def review(source, unused):
            lib = f"import step (Step)\ncodes Rate = Base={source}\n"
            lib += "pub fragment Read(place dst, static n)\n  expand Step(dst,Rate,n)\n"
            step = f"codes Rate = Base={unused}\ncodes Fee = slot1=11 slot2=17\n"
            step += """pub fragment Step(place dst, syntax rate, static n, syntax key=slot{({rate}::Base+n)})
  dst = word(Fee::{key})
"""
            app = "import lib (Read)\npub fn main() -> dst:word\n  expand Read(dst,0)\n"
            files = {"lib.vive": lib, "step.vive": step}
            run = request("run", path="app.vive", source=app, files=files, entry="main")
            self.assertEqual(run["observation"]["result"], 11 if source == 1 else 17)
            return request("api", path="lib.vive", source=lib, files=files)["fingerprint"]

        original = review(1, 2)
        self.assertEqual(original, review(1, 1))
        self.assertNotEqual(original, review(2, 2))

    def test_computed_names_retain_their_own_amounts(self):
        def review(base=1, offset=1, cell=1, bonus=7, fee=17):
            lib = f"codes Fee = left2={fee} left3=19\ncodes Rate = Base={base}\n"
            lib += f"codes Local = Offset={offset} Bonus={bonus}\n"
            lib += f"codes Meter columns tax:u8\n  Item {cell}\n"
            lib += """fragment Step(place dst, static n, syntax amount, syntax row)
  dst = word(Fee::left{(n+{amount})}) +% word(Fee::left{(n+{row}.tax)}) +% word(Local::Bonus)
pub fragment Read(place dst, static n, syntax book=Rate, syntax key=ase, price:word=word(Fee::left{(n+{book}::B{key})}))
  expand Step(dst,{n},(Local::Offset+0),Meter::Item)
  dst = dst +% price
"""
            app = "import lib (Read)\npub fn main() -> dst:word\n  expand Read(dst,1)\n"
            observed = request("run", path="app.vive", source=app, files={"lib.vive": lib}, entry="main")
            expected = bonus + sum(fee if n == 1 else 19 for n in (base, offset, cell))
            self.assertEqual(observed["observation"]["result"], expected)
            return request("api", path="lib.vive", source=lib)["fingerprint"]

        original = review()
        self.assertNotEqual(original, review(fee=18))
        self.assertNotEqual(original, review(base=2))
        self.assertNotEqual(original, review(offset=2))
        self.assertNotEqual(original, review(cell=2))
        self.assertEqual(original, review(bonus=8))

    def test_template_defaults_read_private_code_values_and_lengths(self):
        decl = """codes Bounds = End=3 Other=7
pub fragment Assign(place dst, input:word=(Bounds::End+Bounds::*.len))
  dst = input
pub fragment Via(place dst, syntax Assign=Fixed)
  expand `Assign` dst
pub fragment Fixed(place dst)
  expand Assign dst 11
"""
        shared = dict(path='root.vive', files={'data.vive': decl})
        query = dict(shared, source='pub import data (Assign, Via, Fixed)')
        call = dict(shared, entry='answer', source='import data (Via)\npub fn answer():word\n'
                    '  n := 0\n  expand Via n\n  return n\n')
        old = request('api', **query)
        for change, value in ((decl.replace('7', '8'), 5), (decl.replace('3', '4'), 6),
                              (decl.replace(' Other=7', ''), 4)):
            shared['files']['data.vive'] = change
            self.assertEqual(request('run', **call)['observation']['result'], value)
            updated = request('api', **query)
            self.assertEqual(updated['fingerprint'] == old['fingerprint'], value == 5)
            for key in ('Assign', 'Via'):
                self.assertEqual(updated['templates'][key] == old['templates'][key], value == 5)
            self.assertEqual(updated['templates']['Fixed'], old['templates']['Fixed'])

    def test_delegated_count_keeps_the_two_catalog_scopes(self):
        price = """import ink (Read)
codes Ink_B = Tag
pub fragment Price(place out, v, syntax shade)
  expand Read(out, v, shade, Ink_{shade}::*.len)
"""
        a, b = "2*size+Ink_{shade}::*.len", "2*Ink_{shade}::*.len+size"
        helper = """codes Ink_B = Black White Gold
pub fragment Read(place out, v:word[%s], syntax shade, syntax size, n:word=%s)
  out = n
"""
        files = {"price.vive": price, "ink.vive": helper % (a, a)}
        query = dict(path="main.vive", files=files, source="pub import price (Price)")
        call = dict(path="main.vive", files=files, entry="answer", source="""import price (Price)
pub fn answer():word
  n := 0
  expand Price(n, [0, 0, 0, 0, 0], B)
  return n
""")
        old = request("api", **query)["fingerprint"]
        self.assertEqual(request("run", **call)["observation"]["result"], 5)
        files["ink.vive"] = helper % (a, b)
        self.assertNotEqual(request("api", **query)["fingerprint"], old)
        self.assertEqual(request("run", **call)["observation"]["result"], 7)
        files["ink.vive"] = helper % (b, a)
        self.assertNotEqual(request("api", **query)["fingerprint"], old)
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
        shared = dict(path='root.vive', files={'data.vive': source})
        query = dict(shared, source='pub import data (Read)')
        call = dict(shared, entry='answer', source="""import data (Read)
pub fn answer():word
  n := 0
  expand Read n [7]
  return n
""")
        old = request('api', **query)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 7)
        for change in (source.replace('Single', 'Single More'), source.replace('= word', '= u8'),
                       source.replace('data:View', 'static data')):
            shared['files']['data.vive'] = change
            self.assertNotEqual(request('api', **query)['fingerprint'], old)
            with self.assertRaises(Diagnostic):
                request('run', **call)

    def test_family_reports_the_default_its_client_uses(self):
        source = """signature Header(n:word=99):word
pub family Build name
  signature Header(n:word=7):word
  pub fn {name}:Header => n
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source='import data (Build)\ninstantiate Build calc\n'
                    'pub fn answer():word => calc()?\n')
        before = request('api', **query)
        self.assertEqual(request('run', **call)['observation']['result'], 7)
        args['files']['data.vive'] = source.replace('=99', '=3').replace('=> n', '=> n + 0')
        self.assertEqual(before['fingerprint'], request('api', **query)['fingerprint'])
        args['files']['data.vive'] = source.replace('=7', '')
        self.assertNotEqual(before['fingerprint'], request('api', **query)['fingerprint'])
        with self.assertRaises(Diagnostic):
            request('run', **call)

    def test_client_can_splice_a_signature_issued_without_a_worker(self):
        source = """pub family Build name
  static for suffix in [A B]
    signature {name}{suffix}(x:word=300)
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source='import data (Build)\ninstantiate Build Args\n'
                    'fn read(..ArgsA):word => x\npub fn answer():word => read()?\n')
        before = request('api', **query)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 300)
        for edit in (('=300', ''), ('[A B]', '[B]')):
            args['files']['data.vive'] = source.replace(*edit)
            self.assertNotEqual(before, request('api', **query)['fingerprint'])
            with self.assertRaises(Diagnostic):
                request('run', **call)

    def test_generated_frame_slot_order_affects_a_positional_call(self):
        source = """pub family Build name
  frame {name} n:word x:word
    state ready n x
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source="""import data (Build)
instantiate Build Counter
proc fill(%Counter.empty) -> %Counter.ready
  n = 42
  x = 3
pub fn answer():word
  let first:word
  let second:word
  invoke fill(first, second)?
  return first
""")
        before = request('api', **query)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 42)
        args['files']['data.vive'] = source.replace('n:word x:word', 'x:word n:word')
        self.assertNotEqual(before, request('api', **query)['fingerprint'])
        self.assertEqual(request('run', **call)['observation']['result'], 3)

    def test_a_fixed_hole_keeps_its_own_method(self):
        source = """interface Read_left
  fn get(self:&Self,x:u8):u8
interface Read_right
  fn get(self:&Self,x:u16):u16
fragment Read(place dst,syntax tag) local f
  using f:Read_{tag} := fn => x -% 1
  dst = word(f.get(0)?)
fragment Choose(place dst,syntax key)
  static for key in [left]
    static for {key} in [right]
      expand Read(dst,{key})
pub fragment Build(place dst)
  static for {T} in [first]
    expand Choose(dst,{T})
"""
        result = request('run', path='app.vive', files={'lib.vive': source}, entry='probe',
                         source="import lib (Build)\npub fn probe() -> dst:word\n  expand Build(dst)\n")
        self.assertEqual(result['observation']['result'], 65535)
        api = request('api', path='lib.vive', source=source)
        self.assertEqual([m['interface'] for m in api['templates']['Build']['methods']], ['Read_right'])

    def test_generated_method_binding_selects_a_private_type(self):
        source = """type Width = word
pub family Build name
  method {name}<T>(result?:word) ok result err -
  bind {name}<Width> value
fn value():word => 42
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source='import data (Build)\ninstantiate Build Pick\n'
                    'pub fn answer():word => Pick<word>()?\n')
        before = request('api', **query)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 42)
        for edit in (('Width = word', 'Width = u8'), ('  bind {name}<Width> value\n', '')):
            args['files']['data.vive'] = source.replace(*edit)
            self.assertNotEqual(before, request('api', **query)['fingerprint'])
            with self.assertRaises(Diagnostic):
                request('run', **call)

    def test_generated_field_and_input_names_retain_their_placeholders(self):
        source = """pub family Build name tag
  pub record {name} {tag}_size:word derive copy forget
  pub fn read({tag}_size:word):word => {tag}_size
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source="""import data (Build)
instantiate Build Cell row
pub fn answer():word
  item := Cell(42)
  row_size := item.row_size
  return read(..)?
""")
        before = request('api', **query)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 42)
        for kind in ('record', 'fn'):
            args['files']['data.vive'] = ''.join(
                row.replace('{tag}_size', 'tag_size') if kind in row else row
                for row in source.splitlines(True))
            self.assertNotEqual(before, request('api', **query)['fingerprint'])
            with self.assertRaises(Diagnostic):
                request('run', **call)

    def test_family_exports_a_constructor_with_a_private_field_type(self):
        source = """type Width = word
pub family Build name
  pub record {name} n:Width=300 derive copy forget
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source='import data (Build)\ninstantiate Build Cell\n'
                    'pub fn answer():word\n  x := Cell()\n  return word(x.n)\n')
        before = request('api', **query)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 300)
        args['files']['data.vive'] = source.replace('n:Width=300 derive copy forget',
                                                    'derive copy forget\n    n:Width=300')
        self.assertEqual(before, request('api', **query)['fingerprint'])
        for edit in (source.replace('=300', ''), source.replace('word', 'u8')):
            args['files']['data.vive'] = edit
            self.assertNotEqual(before, request('api', **query)['fingerprint'])
            with self.assertRaises(Diagnostic):
                request('run', **call)

    def test_stored_worker_keeps_the_supplier_of_each_type_argument(self):
        owner = """type Lane = u8
interface Pick<T>
  fn get(self:&Self,x:T):T
pub fragment Build(place dst,syntax items=[Lane]) local f
  static for key in items
    using f:Pick<{key}> := fn => x -% 1
    dst = word(f.get(0)?)
"""
        client = """import owner (Build)
type Lane = u16
pub fn run() -> dst:word
  expand Build(dst,[Lane])
"""
        def run(source):
            call = request("run", source=source, path="main.vive",
                           files={"owner.vive": owner}, entry="run")
            return call["observation"]["result"]

        self.assertEqual(run(client), 65535)
        self.assertEqual(run(client.replace(",[Lane]", "")), 255)
        with self.assertRaises(Diagnostic):
            run(client.replace("type Lane = u16", ""))

    def test_selected_workers_keep_their_names_and_private_types(self):
        source = """type Width = word
pub family Build name
  static for suffix T in [A Width, B u8]
    pub fn {name}{suffix}(n:T):word => word(n)
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source='import data (Build)\ninstantiate Build calc\n'
                    'pub fn answer():word => calcA(300)?\n')
        before = request('api', **query)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 300)
        args['files']['data.vive'] = source.replace('word(n)', 'word(n) + 0')
        self.assertEqual(before, request('api', **query)['fingerprint'])
        args['files']['data.vive'] = source.replace('suffix T in [A Width, B u8]',
                                                    '(suffix,T) in [(A,Width), (B,u8)]')
        self.assertEqual(request('run', **call)['observation']['result'], 300)
        self.assertEqual(before, request('api', **query)['fingerprint'])
        for edit in (source.replace('A Width, ', ''), source.replace('= word', '= u8'),
                     source.replace('{name}{suffix}', 'namesuffix')):
            args['files']['data.vive'] = edit
            self.assertNotEqual(before, request('api', **query)['fingerprint'])
            with self.assertRaises(Diagnostic):
                request('run', **call)

    def test_forwarded_rows_reach_composed_private_input_types(self):
        files = {}
        call = dict(path='app.vive', files=files, entry='run', source="""import palette (Build)
pub fn run():word
  out := 0
  expand Build(out, Blue)
  return out
""")
        def review(text):
            files['palette.vive'] = text
            return request('api', path='app.vive', files=files,
                           source='pub import palette (Build)')['fingerprint']

        closure = """type Box<T> = T
fragment Load(place dst, syntax tag, syntax `size`=Box<Size_{tag}>)
  f := fn(n:{size}):word => word(n +% 1)
  dst = f(255)?
"""
        capture = """fragment Load(place dst, syntax tag, n:Size_{tag}=255)
  dst = word(n +% 1)
"""
        wrapper = """pub fragment Build(place dst, syntax color=Red)
  static for row in [color]
    expand Load dst row
"""
        for load in (closure, capture):
            provider = "type Size_Red = u16\ntype Size_Blue = u8\n" + load + wrapper
            before = review(provider)
            self.assertEqual(request('run', **call)['observation']['result'], 0)
            self.assertNotEqual(before, review(provider.replace('= u8', '= u16')))
            self.assertEqual(request('run', **call)['observation']['result'], 256)
            fixed = provider.replace('[color]', '[Red]')
            self.assertEqual(review(fixed), review(fixed.replace('= u8', '= u16')))

    def test_generated_type_name_does_not_hide_a_literal_with_the_same_placeholder(self):
        source = """type Size_tag = u8
type Size_Red = u8
pub family Build(name, tag=Red)
  type Size_{tag} = u16
  fn {name}(n:Size_tag):word => word(n)
"""
        def review(text):
            return request('api', path='palette.vive', source=text)['fingerprint']

        self.assertNotEqual(review(source), review(source.replace('Size_tag = u8', 'Size_tag = u16')))
        sibling = source.replace('n:Size_tag', 'n:Size_{tag}')
        self.assertEqual(review(sibling), review(sibling.replace('= u8', '= u16')))
        prefix = source.split("  type Size_{tag}")[0]
        for decl in ["type {name} = Size_{tag}", "record {name} value:Size_{tag} derive copy forget"]:
            text = prefix + "  " + decl + "\n"
            self.assertNotEqual(review(text), review(text.replace('Size_Red = u8', 'Size_Red = u16')))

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

    def test_code_column_initializer_requires_a_visible_family(self):
        plan = "pub codes Plan columns at:u8\n  First Index::High\n"
        source = """import writer (Plan)
codes Index = High=1
pub fn offset():word => Plan::First.at
"""
        args = dict(path='root.vive', source=source, entry='offset')
        plan_with_index = 'codes Index = High=2\n' + plan
        result = request('run', files={'writer.vive': plan_with_index}, **args)
        self.assertEqual(result['observation']['result'], 2)
        with self.assertRaisesRegex(Diagnostic, "unknown code 'Index::High'"):
            request('run', files={'writer.vive': plan}, **args)

    def test_generated_code_rows_keep_the_price_when_a_loop_reads_them(self):
        provider = """codes Index = A=2
pub family Make(name, book=Index)
  codes Cell columns n:u8
    First {book}::A
  static for (_,v) in Cell
    pub fn {name}(edit dst:mutbytes, i:word):word
      dst.u8[@v] = 71
      return Cell::n[i]
"""
        for args, offset in [('editBytes, Index', 1), ('editBytes', 2)]:
            caller = f'import writer (Make)\ncodes Index = A=1\ninstantiate Make({args})\n'
            obs = request('run', path='root.vive', source=caller, files={'writer.vive': provider},
                          entry='editBytes', inputs=['hex:aabbcc', 0])['observation']
            expected = [170, 187, 204]
            expected[offset] = 71
            self.assertEqual(obs, dict(status='ok', result=offset, mutableBytes=[expected]))

    def test_selected_code_dimensions_keep_the_book_and_label_in_one_row(self):
        source = """codes Left = First=1 Second=9 label=7
codes Right = First=3 Second=2
pub family Build name
  static for suffix Book label in [A Left First, B Right Second]
    pub fn {name}{suffix}(data:word[Book::{label}]):word => data[0]
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source='import data (Build)\ninstantiate Build calc\n'
                    'pub fn answer():word => calcA([300])?\n')
        before = request('api', **query)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 300)
        args['files']['data.vive'] = source.replace('Second=9 label=7', 'Second=4 label=6')
        self.assertEqual(before, request('api', **query)['fingerprint'])
        args['files']['data.vive'] = source.replace('First=1', 'First=2')
        self.assertNotEqual(before, request('api', **query)['fingerprint'])
        with self.assertRaises(Diagnostic):
            request('run', **call)

    def test_an_explicit_label_and_field_can_replace_private_catalog_defaults(self):
        source = """codes Shape columns cells mask:u8
  First 2 1
  Second 3 2
pub family Build name label=Second col=cells
  pub fn {name}(v:word[Shape::{label}.{col}]):word => v[0]
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source='import data (Build)\ninstantiate Build calc First `mask`\n'
                    'pub fn answer():word => calc([300])?\n')
        before = request('api', **query)['fingerprint']
        source = source.replace('pub fn {name}(v:word[Shape::{label}.{col}])',
                                'places v:word[Shape::{label}.{col}]\n  pub fn {name}(v)')
        args['files']['data.vive'] = source
        self.assertEqual(before, request('api', **query)['fingerprint'])
        self.assertEqual(request('run', **call)['observation']['result'], 300)
        args['files']['data.vive'] = source.replace('First 2 1', 'First 2 3')
        self.assertNotEqual(before, request('api', **query)['fingerprint'])
        with self.assertRaises(Diagnostic):
            request('run', **call)

    def test_caller_syntax_preserves_the_rest_of_a_generated_heading(self):
        source = """type Width = word
pub family Build name initial
  pub fn {name}(x:Width=initial, y:word=1):word => word(x) + y
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source='import data (Build)\ninstantiate Build calc 300\n'
                    'pub fn answer():word => calc()?\n')
        before = request('api', **query)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 301)
        args['files']['data.vive'] = source.replace('word(x) + y', 'y + word(x)')
        self.assertEqual(before, request('api', **query)['fingerprint'])
        for edit in (source.replace('=1', ''), source.replace('= word', '= u8')):
            args['files']['data.vive'] = edit
            self.assertNotEqual(before, request('api', **query)['fingerprint'])
            with self.assertRaises(Diagnostic):
                request('run', **call)

    def test_generated_headings_follow_namespace_defaults_until_dedent(self):
        source = """pub family Build name
  places: word
  namespace name
    places: u16
    static for suffix in [A B]
      pub fn read_{suffix} x -> y => x
  pub fn wide x -> y => x
"""
        args = dict(path='root.vive', files={'data.vive': source})
        query = dict(args, source='pub import data (Build)')
        call = dict(args, entry='answer', source='import data (Build)\ninstantiate Build calc\n'
                    'pub fn answer():word => word(calc_read_A(300)?) + wide(65536)?\n')
        before = request('api', **query)['fingerprint']
        self.assertEqual(request('run', **call)['observation']['result'], 65836)
        args['files']['data.vive'] = source.replace('namespace name', 'namespace {name}')
        self.assertEqual(before, request('api', **query)['fingerprint'])
        for old, new in (('word', 'u16'), ('u16', 'u8'), ('A B', 'B'), ('namespace name', 'namespace old')):
            args['files']['data.vive'] = source.replace(old, new)
            self.assertNotEqual(before, request('api', **query)['fingerprint'])
            with self.assertRaises(Diagnostic):
                request('run', **call)

    def test_composed_fragment_names_review_nondefault_helpers(self):
        helpers = """pub fragment Worker_R(place out, static n=3)
  out = n
pub fragment Worker_B(place out, static n=4)
  out = n
"""
        source = """import helpers as h
pub fragment Read(place out, syntax key=R)
  expand h.Worker_{key} out
"""
        def fingerprint(text):
            return request('api', path='palette.vive', source=source,
                           files={'helpers.vive': text})['fingerprint']

        original = fingerprint(helpers)
        self.assertNotEqual(original, fingerprint(helpers.replace('=4', '=5')))
        self.assertNotEqual(original, fingerprint(helpers.replace('Worker_B', 'Worker_C')))

    def test_fragment_targets_and_operands_come_from_one_declaration_row(self):
        source = """signature First_One(n:word=3)
signature First_Two(n:word=97)
signature Second_One(n:word=98)
signature Second_Two(n:word=4)
fragment First_Worker(place out, syntax label)
  f := fn(..First_{label}):word => n
  out = f()?
fragment Second_Worker(place out, syntax label)
  f := fn(..Second_{label}):word => n
  out = f()?
pub family Build(name)
  static for (tag,suffix) in [(First,One),(Second,Two)]
    pub fn {name}_{tag}():word
      out := 0
      expand {tag}_Worker out {suffix}
      return out
"""
        def fingerprint(text):
            return request('api', path='palette.vive', source=text)['fingerprint']

        original = fingerprint(source)
        self.assertEqual(original, fingerprint(source.replace('=97', '=96')))
        self.assertNotEqual(original, fingerprint(source.replace('=4', '=5')))

    def test_a_closed_list_does_not_rebind_a_cell_that_spells_an_input(self):
        reader = """type Book_T = u8
type Book_Fresh = u32
fragment Get(place dst,syntax key)
  dst = Book_{key}.bit_width
"""
        source = reader + """fragment Enter(place dst,syntax T,syntax key,syntax items=[key])
  static for item in items
    expand Get(dst,item)
pub fragment Choose(place dst)
  expand Enter(dst,Fresh,T)
"""
        marked = reader + """fragment Enter(place dst,syntax key={`T`},syntax items=[key])
  static for key in [Fresh]
    static for item in items
      expand Get(dst,item)
pub fragment Choose(place dst)
  expand Enter(dst)
"""
        call = "import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst)\n"
        for lib, used, unused in [
            (source, 8, 32),
            (marked, 32, 8),
            (source.replace('Fresh,T)', 'Fresh,Fresh,[T])'), 8, 32),
            (source.replace('items=[key]', 'items=[T]'), 32, 8),
        ]:
            run = request('run', path='app.vive', source=call, files={'lib.vive': lib}, entry='probe')
            self.assertEqual(run['observation']['result'], used)
            base = request('api', path='lib.vive', source=lib)
            self.assertNotEqual(base, request('api', path='lib.vive', source=lib.replace(f'u{used}', 'u64')))
            self.assertEqual(base, request('api', path='lib.vive', source=lib.replace(f'u{unused}', 'u64')))

    def test_a_computed_lane_keeps_its_selected_or_supplied_name(self):
        provider = """codes Fee_Fresh_1 = N=1
codes Fee_Spare_2 = N=2
codes Fee_Fresh_2 = N=3
codes Fee_Spare_3 = N=4
codes Fee_Old_2 = N=5
codes Fee_Old_1 = N=6
fragment Price(place dst, syntax name, fee:word=word({name}::N))
  dst = dst *% 10 +% fee
fragment Forward(place dst, syntax tag, syntax lane)
  expand Price(dst,Fee_{tag}_{lane})
fragment Enter(place dst, static step, syntax K={T}, syntax names=[{T}])
  static for (K,n) in [(Fresh,1),(Spare,2)]
    static for item in names
      expand Forward(dst,{item},{(n+step)})
pub fragment Choose(place dst, static step=1)
  dst = 0
  static for {T} in [Old]
    expand Enter(dst,step)
"""
        def review(source, args, expected):
            caller = f"import lib (Choose)\ncodes Tag = Spare=0\npub fn probe() -> dst:word\n  expand Choose(dst{args})\n"
            run = request('run', path='app.vive', source=caller, files={'lib.vive': source}, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            return request('api', path='lib.vive', source=source)
        saved = review(provider, '', 34)
        self.assertEqual(saved, review(provider.replace('N=5', 'N=9'), ',0', 12))
        self.assertNotEqual(saved, review(provider.replace('N=1', 'N=7'), ',0', 72))
        self.assertNotEqual(saved, review(provider.replace('N=4', 'N=8'), '', 38))

        supplied = provider.replace('static step=1', 'static step, syntax label={T}')
        supplied = supplied.replace('Enter(dst,step)', 'Enter(dst,step,{T},[label])')
        saved = review(supplied, ',0', 65)
        idle = "fn idle() -> n:word\n  n = 0\n"
        self.assertEqual(saved, review(idle + supplied, ',0', 65))
        self.assertNotEqual(saved, review(supplied.replace('N=5', 'N=9'), ',0', 69))
        joined = supplied.replace('Forward(dst,{item},{(n+step)})', 'Price(dst,Fee_{item}_{(n+step)})')
        self.assertEqual(review(joined, ',1,Spare', 24), review(idle + joined, ',1,Spare', 24))
        outer = joined.replace('syntax label={T}', 'syntax label=Fresh')
        outer = outer.replace('in [Old]', 'in [label]').replace('step,{T},[label]', 'step,{T}')
        self.assertEqual(review(outer, ',1,Spare', 24), review(idle + outer, ',1,Spare', 24))
        quoted = supplied.replace('label', '{`label`}')
        static = supplied.replace('syntax label={T}', 'static label')
        whole = supplied.replace('syntax label={T}', 'syntax label').replace('[label]', 'label')
        default = whole.replace('syntax label)', 'syntax label=[Old])')
        column = whole.replace('item in', '`item` in').replace('{item}', '`item`')
        for text, arg in [(supplied, 'Spare'), (quoted, 'Spare'), (static, 'nameof(Tag,0)'),
                          (whole, '[Spare]'), (default, '[Spare]'), (column, '[Spare]')]:
            args = ',1,' + arg
            saved = review(text, args, 24)
            self.assertNotEqual(saved, review(text.replace('N=4', 'N=8'), args, 28))

    def test_an_open_suffix_preserves_the_static_guard_on_each_row(self):
        source = """type F_X1 = u8
type F_Z2 = u8
fragment Pay(place dst, syntax name, v:{name}=255)
  dst = word(v +% 1)
fragment Relay(place dst, static gate, syntax key, syntax lane)
  static if gate == 1
    expand Pay(dst,F_{key}{lane})
fragment Enter(place dst, static step, syntax cells)
  static for (tag,n) in cells
    expand Relay(dst,n,{tag},{(n+step)})
pub fragment Choose(place dst, static step, syntax extra)
  dst = 0
  expand Enter(dst,step,[(X,1),(extra,2)])
"""
        caller = "import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst,0,Z)\n"

        def review(text, expected, arg='Z'):
            run = request('run', path='app.vive', source=caller.replace('0,Z)', '0,' + arg + ')'),
                          files={'lib.vive': text}, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            return request('api', path='lib.vive', source=text)
        for slot in ('gate', '`gate`'):
            first = source.replace('if gate', 'if ' + slot)
            second = first.replace('== 1', '== 2')
            self.assertEqual(review(first, 0), review(first.replace('F_Z2 = u8', 'F_Z2 = u16'), 0))
            self.assertNotEqual(review(second, 0), review(second.replace('F_Z2 = u8', 'F_Z2 = u16'), 256))

        flag = source.split('fragment Enter')[0].replace('== 1', '== 2') + """pub fragment Choose(place dst, static step, syntax flag=1)
  dst = 0
  static for (tag,n) in [(X,1),(Z,2)]
    expand Relay(dst,0+flag,{tag},{(n+step)})
"""
        row = flag.replace('(tag,n) in [(X,1),(Z,2)]', '(tag,n,g) in [(X,1,1),(Z,2,u8(flag))]')
        row = row.replace('dst,0+flag,', 'dst,g,')
        signed = row.replace('u8(flag)', '(i8(-flag))').replace('== 2', '== -2')
        static = row.replace('syntax flag', 'static flag')
        prior = static.replace('u8(flag)', 'u8(before)').replace('  static for',
            '  static first := flag\n  static before := first\n  static for')
        alias = static.replace('    expand Relay(dst,g,', '    static selected := g\n    expand Relay(dst,selected,')
        adjacent = alias.replace('syntax lane)', 'syntax lane, syntax choices)')
        adjacent = adjacent.replace('{(n+step)})', '{(n+step)},[0])')
        listed = source.replace('== 1', '== 2').replace('syntax extra', 'static extra')
        listed = listed.replace('(extra,2)', '(Z,extra)')
        for test in (flag, row, signed, static, prior, alias, alias.replace('static flag', 'syntax flag'), adjacent, listed):
            saved = review(test, 0, '2')
            self.assertNotEqual(saved, review(test.replace('F_Z2 = u8', 'F_Z2 = u16'), 256, '2'))
            if test != flag:
                self.assertEqual(saved, review(test.replace('F_X1 = u8', 'F_X1 = u16'), 0, '2'))

    def test_a_static_name_keeps_its_issuer_through_a_list_and_syntax_relay(self):
        lib = """codes Names = Red=1
type Red = u8[2]
type Blue = u8[4]
fragment Measure(place dst, syntax key)
  dst = sizeof<{key}>()
fragment Forward(place dst, syntax rows)
  static for slot in rows
    expand Measure(dst,{slot})
pub fragment Read(place dst, static value=nameof(Names,1))
  expand Forward(dst,[{value}])
"""
        app = """import lib (Read)
codes Buyer = Blue=1
type Blue = u8[7]
pub fn probe() -> dst:word
  expand Read(dst,nameof(Buyer,1))
"""
        for mode, slot in (('static', 'slot'), ('static', '{slot}'), ('syntax', 'slot'), ('syntax', '{slot}')):
            library = lib if mode == 'static' else lib.replace('static value=nameof(Names,1)', 'syntax value=Red')
            caller = app if mode == 'static' else app.replace('nameof(Buyer,1)', 'Blue')
            library = library.replace('Measure(dst,{slot})', f'Measure(dst,{slot})')
            grants = []
            for width in (4, 5):
                text = library.replace('u8[4]', f'u8[{width}]')
                run = request('run', path='app.vive', source=caller, files={'lib.vive': text}, entry='probe')
                self.assertEqual(run['observation']['result'], width if mode == 'static' else 7)
                grants.append(request('api', path='lib.vive', source=text))
            self.assertEqual(grants[0] == grants[1], mode == 'syntax')

    def test_a_helper_forwards_the_layout_and_lane_selected_on_each_row(self):
        provider = """bytefields Fee_Fresh_L 2 tag:u8@0
bytefields Fee_Spare_R 1 tag:u8@0
bytefields Fee_Fresh_R 2 tag:u8@0
fragment Read(place dst, syntax row)
  dst = dst *% 10 +% {row}.extent
fragment Forward(place dst, syntax tag, syntax lane)
  expand Read(dst,Fee_{tag}_{lane})
pub fragment Enter(place dst, syntax K={T}, syntax names=[{T}])
  static for (K,side) in [(Fresh,L),(Spare,R)]
    static for item in names
      expand Forward(dst,{item},side)
"""
        root = """import provider (Enter)
pub fragment Choose(place dst)
  dst = 0
  static for {T} in [Old]
    expand Enter(dst)
"""
        caller = "import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst)\n"
        def review(text, expected):
            files = {'provider.vive': text, 'lib.vive': root}
            run = request('run', path='main.vive', files=files, source=caller, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            return request('api', path='lib.vive', files=files, source=root)
        for cell in ('L', '`L`', '0x1', '`3D`'):
            name = 'Fee_Fresh_' + cell.strip('`')
            rows = provider.replace('Fresh,L', 'Fresh,' + cell).replace('Fee_Fresh_L', name)
            original = review(rows, 21)
            self.assertEqual(original, review(rows.replace('Fee_Fresh_R 2', 'Fee_Fresh_R 3'), 21))
            self.assertNotEqual(original, review(rows.replace(name + ' 2', name + ' 1'), 11))

        shifted = provider.replace('Fresh,L', 'Fresh,1').replace('Spare,R', 'Spare,2')
        shifted = shifted.replace('_L ', '_1 ').replace('_R ', '_2 ')
        shifted = shifted.replace('{item},side)', '{item},{(side+Bias::Step)})')
        shifted = 'codes Bias = Step=0\nbytefields Fee_Spare_3 3 tag:u8@0\n' + shifted
        original = review(shifted, 21)
        self.assertNotEqual(original, review(shifted.replace('Fee_Fresh_1 2', 'Fee_Fresh_1 1'), 11))
        self.assertNotEqual(original, review(shifted.replace('Step=0', 'Step=1'), 23))
        self.assertEqual(original, review(shifted.replace('Fee_Spare_3 3', 'Fee_Spare_3 2'), 21))

        quoted = 'bytefields side 7 tag:u8@0\n' + provider.replace('{item},side)', '{item},`side`)')
        quoted = quoted.replace('  expand Read(dst,Fee', '  expand Read(dst,{lane})\n  expand Read(dst,Fee')
        both = review(quoted, 7271)
        self.assertNotEqual(both, review(quoted.replace('side 7', 'side 8'), 8281))
        self.assertNotEqual(both, review(quoted.replace('Fee_Fresh_L 2', 'Fee_Fresh_L 1'), 7171))
        self.assertEqual(both, review(quoted.replace('Fee_Fresh_R 2', 'Fee_Fresh_R 3'), 7271))

        idle = provider.replace('syntax tag,', 'syntax extra, syntax tag,')
        idle = idle.replace('Forward(dst,{item}', 'Forward(dst,{`side`},{item}')
        relay = idle.replace('syntax row)', 'syntax row, syntax ignored)')
        relay = relay.replace('Read(dst,Fee_{tag}_{lane})', 'Read(dst,Fee_{tag}_{lane},extra)')
        unbound = relay.replace('{`side`}', '{`unused`}').replace(',extra)', ',{extra})')
        for source in [idle, relay, unbound]:
            selected = review(source, 21)
            self.assertNotEqual(selected, review(source.replace('Fee_Fresh_L 2', 'Fee_Fresh_L 1'), 11))
            self.assertEqual(selected, review(source.replace('Fee_Fresh_R 2', 'Fee_Fresh_R 3'), 21))

        # A quote in a forwarded list names the receiver's literal label.
        cells = "bytefields Fee_Fresh_side 3 tag:u8@0\nbytefields Fee_Spare_side 4 tag:u8@0\n"
        cells += provider.replace('syntax row)', 'syntax row, syntax labels)')
        cells = cells.replace('Fee_{tag}_{lane})', 'Fee_{tag},lane)').replace('{item},side)', '{item},[`side`])')
        cells = cells.replace('  dst = dst *% 10 +% {row}.extent',
                              '  static for v in labels\n    dst = dst *% 10 +% {row}_{v}.extent')
        selected = review(cells, 34)
        self.assertNotEqual(selected, review(cells.replace('Fee_Spare_side 4', 'Fee_Spare_side 5'), 35))
        self.assertEqual(selected, review(cells.replace('Fee_Spare_R 1', 'Fee_Spare_R 2'), 34))

        # The same receiver binds a different list at the next call site.
        two = cells.replace('[`side`])', '[`side`])\n      expand Forward(dst,{item},[`R`])')
        selected = review(two, 3241)
        self.assertNotEqual(selected, review(two.replace('Fee_Spare_R 1', 'Fee_Spare_R 3'), 3243))
        self.assertEqual(selected, review(two.replace('Fee_Fresh_L 2', 'Fee_Fresh_L 3'), 3241))

        direct = """codes Fee_Fresh_L = N=1
codes Fee_Spare_R = N=2
codes Fee_Spare_L = N=3
fragment Price(place dst, syntax tag, syntax lane)
  dst = dst *% 10 +% word(Fee_{tag}_{lane}::N)
pub fragment Enter(place dst)
  static for (tag,side) in [(Fresh,`L`),(Spare,`R`)]
    expand Price(dst,tag,`side`)
"""
        selected = review(direct, 12)
        self.assertNotEqual(selected, review(direct.replace('N=2', 'N=4'), 14))
        self.assertEqual(selected, review(direct.replace('N=3', 'N=4'), 12))

    def test_static_captures_select_the_members_read_by_later_defaults(self):
        lib = """codes F_1_1 = Buy=5
codes F_1_2 = Buy=6
codes F_2_2 = Buy=7
codes F_2_1 = Buy=8
fragment Read(place dst, static {a}=1, static {b}={a}, fee:word=word(F_{a}_{b}::Buy))
  dst = dst *% 10 +% fee
pub fragment Quote(place dst, static gate=1)
  dst = 0
  static for pos in [2]
    expand Read(dst)
"""

        def pin(body):
            return request("api", path="lib.vive", source=body)["fingerprint"]

        def check(body, results, prices):
            for arg, expected in zip(("", ",2"), results):
                app = f"import lib (Quote)\npub fn main() -> out:word\n  expand Quote(out{arg})\n"
                run = request("run", path="app.vive", source=app, files={"lib.vive": body}, entry="main")
                self.assertEqual(run["observation"]["result"], expected)
            before = pin(body)
            for price in (5, 6, 7, 8):
                changed = pin(body.replace(f"Buy={price}", "Buy=9"))
                self.assertEqual(changed != before, price in prices)

        for actual, results in (("", [5]), (",pos", [7]), (",gate", [5, 7]),
                                (",gate,gate", [5, 7]), (",gate,pos", [6, 7])):
            with self.subTest(actual=actual):
                check(lib.replace("Read(dst)", f"Read(dst{actual})"), results, results)
        mixed = lib.replace("pos in [2]", "(tag,pos) in [(1,0x1),(2,gate)]")
        check(mixed.replace("Read(dst)", "Read(dst,tag,pos)"), [58, 57], [5, 7, 8])
        for cells, results in (("[0x1,gate]", [55, 57]), ("[gate,0x1]", [55, 75])):
            copied = lib.replace("[2]", cells).replace("Read(dst)", "Read(dst,pos)")
            check(copied, results, [5, 7])
        braced = lib.replace("pos in [2]", "{pos} in [gate]").replace("Read(dst)", "Read(dst,{pos})")
        check(braced, [5, 7], [5, 7])

    def test_an_imported_default_keeps_each_possible_catalog_of_the_issuer(self):
        leaf = "pub fragment Read(place dst, syntax book, fee:word=word({book}::Buy))\n  dst = fee\n"
        lib = """import leaf (Read)
codes F_1 = Buy=5
codes F_2 = Buy=7
fragment Relay(place dst, static idx, syntax book=F_{idx})
  expand Read(dst,book)
pub fragment Quote(place dst, static n=1)
  expand Relay(dst,n)
"""
        def pin(body):
            return request("api", path="lib.vive", source=body, files={"leaf.vive": leaf})["fingerprint"]

        for n, price in ((1, 5), (2, 7)):
            app = f"import lib (Quote)\npub fn main() -> out:word\n  expand Quote(out,{n})\n"
            files = {"lib.vive": lib, "leaf.vive": leaf}
            run = request("run", path="app.vive", source=app, files=files, entry="main")
            self.assertEqual(run["observation"]["result"], price)
            self.assertNotEqual(pin(lib), pin(lib.replace(f"Buy={price}", "Buy=9")))

    def test_computing_a_default_name_reads_the_supplied_catalog(self):
        leaf = """codes Step = By=2
codes F_2 = Buy=7
codes F_3 = Buy=8
pub fragment Read(place dst, static idx, syntax rate, n:word=word(F_{(idx+{rate}::By)}::Buy))
  dst = n
"""
        lib = """import leaf (Read)
codes Step = By=1
pub fragment Quote(place dst, static gate=1)
  expand Read(dst,gate,Step)
"""
        app = "import lib (Quote)\npub fn main() -> out:word\n  expand Quote(out)\n"

        def pin(provider, helper, value):
            files = {"leaf.vive": helper}
            run = request("run", source=app, path="app.vive", entry="main",
                          files=files | {"lib.vive": provider})
            self.assertEqual(run["observation"]["result"], value)
            return request("api", path="lib.vive", source=provider, files=files)["fingerprint"]

        before = pin(lib, leaf, 7)
        self.assertNotEqual(before, pin(lib.replace("By=1", "By=2"), leaf, 8))
        self.assertEqual(before, pin(lib, leaf.replace("By=2", "By=1"), 7))

    def test_a_layout_suffix_uses_the_supplied_integer_or_syntax_spelling(self):
        provider = """bytefields Price_Tea_1 1 tag:u8@0
bytefields Price_Milk_2 2 tag:u8@0
bytefields Price_Milk_0x2 4 tag:u8@0
fragment Read(place dst, syntax kind, static {n}, fee:word=Price_{kind}_{n}.extent)
  dst = dst *% 10 +% fee
pub fragment Choose(place dst)
  dst = 0
  static for (k,size) in [(Tea,1),(Milk,0x2)]
    expand Read(dst,k,size)
"""
        caller = "import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst)\n"
        def review(text, expected):
            run = request('run', path='app.vive', source=caller, files={'lib.vive': text}, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            return request('api', path='lib.vive', source=text)
        for formal in ('static n', 'static {n}', 'syntax n'):
            text = provider.replace('static {n}', formal)
            active, idle, result = ('Milk_2 2', 'Milk_0x2 4', 12)
            if formal == 'syntax n':
                active, idle, result = idle, active, 14
            saved = review(text, result)
            self.assertNotEqual(saved, review(text.replace(active, active[:-1] + '3'), 13))
            self.assertEqual(saved, review(text.replace(idle, idle[:-1] + '3'), result))

        partial = provider.replace("Choose(place dst)", "Choose(place dst, static gate=2)")
        partial = partial.replace("(Milk,0x2)", "(Milk,gate)")
        self.assertNotEqual(review(partial, 12), review(partial.replace("Milk_2 2", "Milk_2 3"), 13))

        forwarded = """bytefields Price_Tea_1 1 tag:u8@0
bytefields Price_Tea_2 2 tag:u8@0
bytefields Price_Milk_2 2 tag:u8@0
bytefields Price_Milk_1 1 tag:u8@0
bytefields Price_Milk_02 4 tag:u8@0
fragment Read(place dst, syntax kind, syntax lane)
  dst = dst *% 10 +% Price_{kind}_{lane}.extent
fragment Forward(place dst, syntax kind, static n)
  expand Read(dst,kind,n)
pub fragment Choose(place dst)
  dst = 0
"""
        single = "  expand Forward(dst,Milk,02)\n"
        pairs = "  static for (k,n) in [(Tea,1),(Milk,02)]\n    expand Forward(dst,k,n)\n"
        column = "  static for n in [1,02]\n    expand Forward(dst,Milk,n)\n"
        for use, result in ((single, 2), (column, 12), (pairs, 12)):
            text = forwarded + use
            saved = review(text, result)
            self.assertNotEqual(saved, review(text.replace('Milk_2 2', 'Milk_2 3'), result + 1))
            self.assertEqual(saved, review(text.replace('Milk_02 4', 'Milk_02 3'), result))
            self.assertEqual(saved, review(text.replace('Tea_2 2', 'Tea_2 3'), result))

        quoted = "bytefields n 5 tag:u8@0\nbytefields Price_Milk_n 4 tag:u8@0\n" + forwarded + pairs
        quoted = quoted.replace('Read(dst,kind,n)', 'Read(dst,kind,`n`)')
        quoted = quoted.replace('10 +% Price_', '100 +% lane.extent *% 10 +% Price_')
        saved = review(quoted, 5152)
        self.assertNotEqual(saved, review(quoted.replace('n 5', 'n 3'), 3132))
        self.assertNotEqual(saved, review(quoted.replace('Milk_2 2', 'Milk_2 3'), 5153))
        self.assertEqual(saved, review(quoted.replace('Milk_n 4', 'Milk_n 3'), 5152))

    def test_a_catalog_label_keeps_its_spelling_inside_a_layout_name(self):
        lib = """codes Labels = last=1
bytefields Lane_last 3 id:u8@0
bytefields Lane_left 2 id:u8@0
fragment Rows(place dst, syntax last=left)
  static for k in Labels
    dst = Lane_{k}.extent
pub fragment Choose(place dst)
  expand Rows(dst)
"""
        app = 'import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst)'
        for items, name, width in [('Labels', 'Lane_last', 3), ('[last]', 'Lane_left', 2)]:
            source = lib.replace('in Labels', 'in ' + items)
            run = request('run', source=app, path='app.vive', files={'lib.vive': source}, entry='probe')
            self.assertEqual(run['observation']['result'], width)
            view = request('api', source=source, path='lib.vive')
            self.assertEqual([(t['name'], t['sizeBytes']) for t in view['byteLayouts']], [(name, width)])

    def test_an_unrelated_open_selector_leaves_a_numeric_type_suffix_fixed(self):
        lib = """pub fragment Step(place dst,syntax stem,static idx=4,n:word=word(stem{(idx)}.max))
  dst = n
"""
        app = """import lib (Step)
domain Right3 = 1..=35
domain Right4 = 1..=45
codes Meter = left=6 right=11
pub fragment Decide(place dst,syntax chosen=left,static amount=3)
  expand Step(dst,Right,3)
  dst = dst +% word(Meter::{chosen})
"""
        client = 'import app (Decide)\npub fn probe() -> dst:word\n  expand Decide(dst,left,4)'

        for expr, names, result in [('3', {'Right3'}, 41), ('amount', {'Right3', 'Right4'}, 51)]:
            source = app.replace('Right,3)', 'Right,' + expr + ')')
            files = {'app.vive': source, 'lib.vive': lib}
            run = request('run', source=client, path='main.vive', files=files, entry='probe')
            self.assertEqual(run['observation']['result'], result)
            view = request('api', source=source, path='app.vive', files={'lib.vive': lib})
            self.assertEqual(set(view['domains']), names)

    def test_a_type_annotation_uses_the_value_of_a_static_suffix(self):
        lib = """type Fee_Fresh_1 = u8
type Fee_Fresh_01 = u8
type Fee_Spare_1 = u8
fragment Read(place dst, syntax tag, static {lane}, n:Fee_{tag}_{lane}=255)
  dst = dst +% word(n +% 1)
pub fragment Quote(place dst, static gate=1)
  dst = 0
  static for (k,pos) in [(Fresh,01),(Spare,gate)]
    expand Read(dst,k,pos)
"""
        caller = "import lib (Quote)\npub fn main() -> out:word\n  expand Quote(out)\n"

        def pin(body, expected):
            run = request("run", source=caller, path="app.vive", files={"lib.vive": body}, entry="main")
            self.assertEqual(run["observation"]["result"], expected)
            return request("api", path="lib.vive", source=body)["fingerprint"]

        for digits in ("01", "0x1"):
            for mode in ("static", "syntax"):
                body = lib.replace("01", digits).replace("static {lane}", mode + " {lane}")
                before = pin(body, 0)
                used, idle = ("1", digits) if mode == "static" else (digits, "1")
                self.assertNotEqual(before, pin(body.replace(f"Fresh_{used} = u8", f"Fresh_{used} = u16"), 256))
                self.assertEqual(before, pin(body.replace(f"Fresh_{idle} = u8", f"Fresh_{idle} = u16"), 0))

    def test_an_issued_type_on_one_row_leaves_the_next_input_open(self):
        lib = """type T_1_1 = u8
type T_1_2 = u8
type T_2_1 = u8
type T_2_2 = u8
type T_2_-1 = u8
fragment Read(place dst, static tag, syntax lane, n:T_{tag}_{lane}=255)
  dst = dst +% word(n +% 1)
pub fragment Quote(place dst, static index=1)
  dst = 0
  static for (k,pos) in [(1,1),(2,index)]
    expand Read(dst,k,pos)
"""
        grouped = lib.replace("static tag, syntax lane", "syntax tag, static lane").replace("(1,1)", "(1,word(1))")
        for source in (lib, grouped):
            saved = request("api", path="lib.vive", source=source)["fingerprint"]
            for suffix, actual, expected in (
                ("2_1", "", 256), ("2_2", ",2", 256), ("2_-1", ",i8(-1)", 256), ("1_2", ",2", 0)
            ):
                body = source.replace(f"T_{suffix} = u8", f"T_{suffix} = u16")
                app = f"import lib (Quote)\npub fn main() -> out:word\n  expand Quote(out{actual})\n"
                run = request("run", path="app.vive", source=app, files={"lib.vive": body}, entry="main")
                self.assertEqual(run["observation"]["result"], expected)
                pin = request("api", path="lib.vive", source=body)["fingerprint"]
                self.assertEqual(pin != saved, expected != 0)

    def test_only_the_live_tuple_can_supply_a_list_to_the_receiver(self):
        source = """bytefields Cell_A 1 tag:u8@0
bytefields Cell_B 2 tag:u8@0
codes Fee_A = N=5
codes Fee_B = N=6
fragment Read(place dst, syntax labels)
  static for item in labels
    dst = Cell_{item}.extent +% word(Fee_{item}::N)
fragment Pass(place dst, syntax guard, syntax labels)
  static if guard == 1
    expand Read(dst,labels)
pub fragment Choose(place dst, static gate)
  dst = 0
  static for (active,name) in [(gate,A),(0,B)]
    expand Pass(dst,active,[name])
"""
        caller = "import lib (Choose)\npub fn probe() -> dst:word\n  expand Choose(dst,1)\n"
        def review(text, expected):
            run = request('run', path='main.vive', files={'lib.vive': text}, source=caller, entry='probe')
            self.assertEqual(run['observation']['result'], expected)
            return request('api', path='lib.vive', source=text, files={})['fingerprint']

        for body in [source, source.replace('static gate', 'syntax gate=0')]:
            reached = review(body, 6)
            self.assertNotEqual(reached, review(body.replace('Cell_A 1', 'Cell_A 3'), 8))
            self.assertNotEqual(reached, review(body.replace('N=5', 'N=8'), 9))
            self.assertEqual(reached, review(body.replace('Cell_B 2', 'Cell_B 4'), 6))
            self.assertEqual(reached, review(body.replace('N=6', 'N=8'), 6))

    def test_a_protected_caller_column_can_enable_a_shadowed_guard(self):
        owner = """type Lane_left = u8[7]
fragment Read(place dst, syntax key=left)
  dst = sizeof<Lane_{key}>()
pub fragment Bind(place dst, syntax x, syntax y=0)
  dst = 0
  static for x in [0]
    static for y in [0]
"""
        guards = [
            """      static if {x} == 1
        static if {y} == 1
          expand Read(dst)
""",
            """      static for (a,b) in [({x},{y})]
        static if {a} == 1
          static if {b} == 1
            expand Read(dst)
""",
        ]
        caller = """import lib (Bind)
pub fn probe() -> dst:word
  static for {`A`} in [1]
    static for {`B`} in [1]
      expand Bind(dst,`A`,`B`)
"""
        def review(body, value):
            run = request('run', source=caller, path='app.vive', files={'lib.vive': body}, entry='probe')
            self.assertEqual(run['observation']['result'], value)
            return request('api', path='lib.vive', source=body)['fingerprint']

        for guard in guards:
            live = owner + guard
            self.assertNotEqual(review(live, 7), review(live.replace('[7]', '[8]'), 8))
            data = owner.replace('Lane_left', 'Lane_1').replace('key=left', 'key')
            data += guard.replace('Read(dst)', 'Read(dst,{x})')
            self.assertNotEqual(review(data, 7), review(data.replace('[7]', '[8]'), 8))
            fixed = owner + guard.replace('{y}', '0')
            self.assertEqual(review(fixed, 0), review(fixed.replace('[7]', '[8]'), 0))

    def test_a_private_default_reviews_a_list_name_when_its_column_is_filled(self):
        source = """record T_L a:word b:word derive copy forget
record T_R b:word a:word derive copy forget
fragment Use(place dst, syntax key, v:{key}={key}(1,2))
  dst = v.a
fragment Read(place dst, syntax names, syntax sides)
  static for {Side} in sides
    static for item in names
      expand Use(dst,{item})
"""
        fixed = """pub fragment Give(place dst)
  expand Read(dst,[T_{Side}],[L])
"""
        offered = """pub fragment Give(place dst, syntax sides=[L])
  expand Read(dst,[T_{Side}],sides)
"""
        def review(text, call):
            return request('api', path='rows.vive', source=text + call)
        left = source.replace('T_L a:word b:word', 'T_L b:word a:word')
        right = source.replace('T_R b:word a:word', 'T_R a:word b:word')
        self.assertNotEqual(review(source, fixed), review(left, fixed))
        self.assertEqual(review(source, fixed), review(right, fixed))
        self.assertNotEqual(review(source, offered), review(right, offered))

    def test_collection_defaults_and_overrides_reach_private_signatures(self):
        source = """static table Keys
  Red
signature Hue_Red_Day(n:word=4)
signature Hue_Blue_Day(n:word=5)
pub family Build(name, items=Keys, shifts=[Day])
  static for key in items
    static for period in shifts
      pub fn {name}(..Hue_{key}_{period}):word => n
"""
        def fingerprint(text):
            return request('api', path='palette.vive', source=text)['fingerprint']

        self.assertNotEqual(fingerprint(source), fingerprint(source.replace('=5', '=6')))
        groups = request('api', path='palette.vive', source=source)['templates']['Build']['signatures']
        self.assertEqual([g['name'] for g in groups], ['Hue_Blue_Day', 'Hue_Red_Day'])
        bare = source.replace('items', '{items}').replace('=Keys', '=[Hue_Red_Day]')
        bare = bare.replace('..Hue_{key}_{period}', '..key')
        self.assertNotEqual(fingerprint(bare), fingerprint(bare.replace('=4', '=6')))
        self.assertEqual(fingerprint(bare), fingerprint(bare.replace('=5', '=6')))

    def test_protected_and_row_selected_signatures_ignore_a_lexical_collision(self):
        provider = """signature Args(n:word=3)
signature Blue(n:word=5)
pub fragment Read(place dst, syntax `Args`=Blue)
  f := fn(..`Args`):word => n
  dst = f()?
pub family Make(name)
  static for Args in [Blue]
    fn {name}(..Args):word => n
"""
        call = """import palette (Read, Make)
instantiate Make(next)
pub fn run() -> first second:word
  expand Read(first)
  second = next()?
"""
        def review(text, value):
            app = dict(path='app.vive', files={'palette.vive': text})
            result = request('run', **app, source=call, entry='run')
            self.assertEqual(result['observation']['result'], [value, value])
            return request('api', **app, source='pub import palette (Read, Make)')

        old = review(provider, 5)
        self.assertEqual(old['fingerprint'], review(provider.replace('=3', '=4'), 5)['fingerprint'])
        new = review(provider.replace('=5', '=6'), 6)
        for name in ('Read', 'Make'):
            self.assertNotEqual(old['templates'][name], new['templates'][name])

    def test_a_forwarded_import_name_selects_the_suppliers_type(self):
        provider = """import helper (Read)
import color as Alt
pub fragment Build(place dst)
  expand Read(dst, Alt)
"""
        helper = """import other as Alt
type Box<T> = T
codes Count = One=1
pub fragment Read(place dst, syntax lib, syntax T=Box<{lib}.Item>[Count::One])
  f := fn(n:TYPE):word => word(n[0] +% 1)
  dst = f([255])?
"""
        def review(name, width='u8', other='u8'):
            files = {'palette.vive': provider, 'helper.vive': helper.replace('TYPE', name),
                     'color.vive': 'pub type Item = ' + width, 'other.vive': 'pub type Item = ' + other}
            call = 'import palette (Build)\npub fn run() -> x:word\n  expand Build(x)'
            result = request('run', path='app.vive', files=files, source=call, entry='run')
            self.assertEqual(result['observation']['result'], 0 if width == 'u8' else 256)
            return request('api', path='palette.vive', source=provider, files=files)['fingerprint']

        for name in ('lib.Item[1]', 'T'):
            old = review(name)
            self.assertNotEqual(old, review(name, width='u16'))
            self.assertEqual(old, review(name, other='u16'))

    def test_variable_header_keywords_retain_contracts_and_omit_bodies(self):
        sources = ["""signature Inputs(n:word=4)
pub family Build(name, middle=u, tail=n)
  p{middle}b f{tail} {name}(..Inputs):word => n
""", """pub family Build(name)
  static for Head in [fn]
    Head {name}(n:word=4):word => n
""", """signature Inputs(n:word=4)
pub fragment Read(place out, syntax Head=fn, syntax capture=move)
  f := capture Head ..Inputs -> result:word => n
  out = f()?
"""]
        def fingerprint(text):
            return request('api', path='palette.vive', source=text)['fingerprint']

        for source in sources:
            with self.subTest(source=source):
                original = fingerprint(source)
                self.assertNotEqual(original, fingerprint(source.replace('=4', '=5')))
                self.assertEqual(original, fingerprint(source.replace('=> n', '=> 1')))

        call = """signature args(n:word=4)
pub fragment Read(place out, place args, syntax Target)
  out = Target(..args)?
"""
        self.assertEqual(fingerprint(call), fingerprint(call.replace('=4', '=5')))

    def test_composed_signatures_include_nondefault_selections(self):
        provider = """static for (tone,digit) in [(R,3),(Y,4)]
  signature Hue_{tone}(n:word={digit})
pub family Build(name, shade=R)
  pub fn {name}(..Hue_{shade}):word => n
"""
        client = """import palette (Build)
instantiate Build(next, Y)
pub fn answer():word => next()?
"""
        def review(source):
            files = {'palette.vive': source}
            result = request('run', path='root.vive', source=client, files=files, entry='answer')
            return result['observation']['result'], request('api', path='palette.vive', source=source)['fingerprint']

        before, old = review(provider)
        after, new = review(provider.replace('(Y,4)', '(Y,5)'))
        self.assertEqual((before, after), (4, 5))
        self.assertNotEqual(old, new)

    def test_a_literal_row_fixes_the_signature_in_a_selected_fragment(self):
        source = """signature Hue_R(n:word=3)
signature Hue_B(n:word=4)
fragment Read(place out, syntax shade)
  f := fn(..Hue_{shade}):word => n
  out = f()?
pub fragment Blue(place out, syntax {target}=Read)
  static for shade in [B]
    expand {target} out shade
"""
        def fingerprint(text):
            return request('api', path='palette.vive', source=text)['fingerprint']

        original = fingerprint(source)
        self.assertEqual(original, fingerprint(source.replace('=3', '=5')))
        self.assertNotEqual(original, fingerprint(source.replace('=4', '=5')))

    def test_literal_signatures_follow_the_template_without_exporting_their_names(self):
        source = """type Width = u16
signature `Group`(n:Width=3)
signature Whole(..`Group`):word
signature `edit`(n:word=11):word
pub family Build(name, Whole=`edit`)
  pub fn {name}:`Whole` => word(n)
fragment With(place dst, syntax Inputs)
  f := fn(..Inputs):word => word(n)
  dst = f()?
pub fragment Read(place dst)
  expand With dst `Group`
"""
        shared = dict(path='root.vive', files={'data.vive': source})
        query = dict(shared, source='pub import data (Build, Read)')
        call = dict(shared, entry='answer', source="""import data (Build, Read)
signature Group(n:word=7)
instantiate Build calc
pub fn answer():word
  n := 0
  expand Read n
  return n + calc()?
""")
        old = request('api', **query)
        self.assertEqual(set(old['templates']), {'Build', 'Read'})
        self.assertEqual(request('run', **call)['observation']['result'], 6)
        shared['files']['data.vive'] = source.replace('Group', 'Chosen')
        self.assertEqual(request('api', **query)['fingerprint'], old['fingerprint'])
        shared['files']['data.vive'] = source.replace('=3', '=4')
        self.assertEqual(request('run', **call)['observation']['result'], 8)
        changed = request('api', **query)
        for name in ('Build', 'Read'):
            self.assertNotEqual(changed['templates'][name], old['templates'][name])

    def test_bundled_owners_share_a_checked_import_closure(self):
        with tempfile.TemporaryDirectory() as directory:
            entry = Path(directory) / 'client.vive'
            entry.write_text("""import std.owned_vector (vector_init)
import std.owned_deque (deque_init)
pub fn main():bool
  using rows := vector_init<word>(4)?
  using queue := deque_init<word>(2)?
  return true
""")
            outer = entry.with_name('outer.vive')
            outer.write_text('import client\npub fn run():bool => client.main()?\n')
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
            outer.write_text('import "client.vive"\npub fn run():word\n  client.verify()?\n  return 7\n')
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
                                 'bundled.bits_count_ones(n)? + project.bits_count_ones(n)?\n')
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
            entry.write_text('import "../helper.vive" (count)\npub fn go(n:word):word => count(n)?\n')
            (root / 'helper.vive').write_text('import "bits.vive" (count_ones)\n'
                                              'pub fn count(n:word):word => count_ones(n)?\n')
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
  return descend(n - 1)?
""",
            'b.vive': """import a (climb)
pub fn descend(n:word):word
  if n == 0 return 1
  return climb(n - 1)?
""",
        }
        source = """pub domain Digit = 0..=9
import a (climb, reveal, hide)
pub fn run(n:word):word
  value := hide(n)?
  return climb(n)? + reveal(value)?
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
  return name(rows[..], 0)?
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
        provider = """type Nest<U> = U
domain Small = 1..=31
pub type Y = Small
fragment Assign(place dst, syntax key, n:key, bound:word=word({key}.max))
  dst = bound +% word(n)
pub fragment Inner(place dst, place arg, syntax {T})
  static for {T} in [Y]
    expand Assign(dst,{T},arg)
"""
        app = """import lib (Inner,Y)
domain T = 1..=31
fragment Outer(place dst, place arg)
  static for T in [u8]
    expand Inner(dst,arg,`T`)
pub fn get(x:%s) -> dst:word
  expand Outer(dst,x)
"""
        for ty in ("key", "Nest<{key}>"):
            files = {"lib.vive": provider.replace("n:key", "n:" + ty)}
            def run(name):
                return request("run", path="app.vive", source=app % name, files=files, entry="get", inputs=[11])
            self.assertEqual(run("Y")["observation"]["result"], 42)
            with self.assertRaises(Diagnostic) as caught:
                run("T")
            self.assertEqual(caught.exception.code, "S_TYPE")

    def test_two_selected_labels_stay_distinct_in_a_forwarded_default(self):
        lib = """codes Tag = i=5 j=6
fragment Pair(place dst, syntax a, syntax b, %s)
  dst = word(Tag::{a}) *%% 100 +%% word(Tag::{b}) *%% 10 +%% word(n)
pub fragment Read(place dst, syntax T)
  static for %s in [i]
    static for %s in [j]
      expand Pair(dst,%s)
"""
        app = """import lib (Read)
pub fn run() -> dst:word
  %s
"""
        for default in ("n:word=word(Tag::{b})", "syntax n=Tag::{b}"):
            for call, first, second, operands in (
                ("expand Read(dst,{`T`})", "{`T`}", "{T}", "{T},{`T`}"),
                ("expand Read(dst,{`T`})", "T", "{`T`}", "{`T`},T"),
                ("static for `T` in [j]\n    expand Read(dst,{T})", "T", "{T}", "{T},T"),
            ):
                provider = lib % (default, first, second, operands)
                run = request("run", path="app.vive", source=app % call, files={"lib.vive": provider}, entry="run")
                self.assertEqual(run["observation"]["result"], 655)

    def test_a_forwarded_type_in_a_default_and_body_has_one_binding(self):
        for outer, supply, formal, column, send, inputs, expected in (
            ("T", "T", "{`T`}", "{T}", "{T}", "key", 33),
            ("T", "T", "{`T`}", "{T}", "{T}", "arg, syntax key={arg}", 33),
            ("T", "{`T`}", "T", "T", "`T`", "key", 33),
            ("`T`", "{`T`}", "T", "T", "`T`", "key", 33),
            ("`T`", "T", "T", "{`T`}", "`T`", "key", 55),
            ("{`T`}", "`T`", "T", "T", "T", "key", 44),
            ("{`T`}", "`T`", "S, syntax T={S}", "T", "T", "arg, syntax key={arg}", 33),
            ("{T}", "`T`", "T", "{T}", "T", "key", 66),
            ("{T}", "{T}", "given", "other", "{T}", "key", 44),
            ("{T}", "`T`", "T, syntax right=T", "right", "{right}", "key", 33),
            ("`T`", "T", "left, syntax {`right`}={left}", "`right`", "{`right`}", "key", 66),
            ("{T}", "`T`", "{left}, syntax `right`={left}", "`right`", "`right`", "{key}", 33),
        ):
            provider = f"""domain T = 1..=5
domain Y = 1..=3
fragment Read(place dst, syntax {inputs}, bound:word=word({{key}}.max))
  dst = bound *% 10 +% word({{key}}.max)
pub fragment Inner(place dst, syntax {formal})
  static for {column} in [Y]
    expand Read(dst,{send})
"""
            app = f"""import lib (Inner)
domain T = 1..=6
domain X = 1..=4
pub fn get() -> dst:word
  static for {outer} in [X]
    expand Inner(dst,{supply})
"""
            run = request("run", path="app.vive", source=app, files={"lib.vive": provider}, entry="get")
            self.assertEqual(run["observation"]["result"], expected)

    def test_a_quoted_type_rebound_in_a_provider_uses_the_written_selection(self):
        provider = """domain Other = 1..=47
pub type T = Other
domain Small = 1..=31
pub type Y = Small
fragment Assign(place dst, syntax key, n:{key}, bound:word=word({key}.max))
  dst = bound +% word(n)
pub fragment Inner(place dst, place arg, syntax T)
  static for T in [Y]
    expand Assign(dst,`T`,arg)
"""
        app = """import lib (Inner,T,Y)
pub fn get(x:%s) -> dst:word
  static for T in [u8]
    expand Inner(dst,x,{`T`})
"""
        def run(lib, name):
            return request("run", path="app.vive", source=app % name, files={"lib.vive": lib},
                           entry="get", inputs=[11])["observation"]["result"]

        for key, accepted, refused, result in (("{key}", "Y", "T", 42), ("key", "T", "Y", 58)):
            lib = provider.replace("{key}", key)
            self.assertEqual(run(lib, accepted), result)
            with self.assertRaises(Diagnostic) as caught:
                run(lib, refused)
            self.assertEqual(caught.exception.code, "S_TYPE")

        protected = provider.replace("for T in", "for {T} in")
        self.assertEqual(run(protected.replace("`T`", "{T}"), "Y"), 42)
        with self.assertRaises(Diagnostic):
            run(protected.replace("`T`", "T"), "Y")

    def test_shared_nominal_survives_a_same_named_generic_parameter(self):
        source = """module firm
type T = u16
signature Args(data:T)
pub fn score<T:integer>(..Args, extra:T):word => word(data +% 1) + word(extra)
pub fn test():word => score<word>(65535, 3)?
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
pub fn run():word => read([1 7])? + first([3 7])?
"""
        for extra in ("", "type u16be = u8\n"):
            result = request("run", path="app.vive", files={"firm.vive": provider + extra},
                             source=source, entry="run")
            self.assertEqual(result["observation"]["result"], 263 + 775)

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
        view = dict(path="app.vive", source="pub import firm (Item as T, second, Sig, Build)", files={"firm.vive": fixed})
        literal = request("api", **view)
        self.assertEqual(literal["templates"]["..Sig"]["parameters"][0]["type"], "firm.Item")
        self.assertEqual(literal["aliases"]["firm.Item"], literal["aliases"]["T"])
        header, = literal["templates"]["Build"]["headers"]
        self.assertEqual(header["frame"], literal["templates"]["..Sig"]["frame"])
        group = request("api", **dict(view, source="pub import firm (Item as T, Splice)"))
        worker, = group["templates"]["Splice"]["headers"]
        parameter = worker["parameters"][0]["type"]
        self.assertEqual(parameter, "firm.Item")
        self.assertEqual(group["aliases"][parameter], group["aliases"]["T"])
        selected = request("api", entry="second", **view)
        view["files"]["firm.vive"] = fixed.replace("Sig<T>(x:Item):Item", "Sig<T>(x:T):T")
        self.assertNotEqual(literal["fingerprint"], request("api", **view)["fingerprint"])

        view["files"]["firm.vive"] = fixed + "pub fn first:Sig\n  return x\n"
        view["source"] = "pub import firm (Item as T, second, Sig, first)"
        self.assertEqual(selected, request("api", entry="second", **view))

    def test_a_captured_local_type_survives_a_matching_import_qualifier(self):
        view = dict(path="app.vive", source="""pub import hue as app (pair)
pub type T = u8
signature Part(x:T)
pub signature Sig<T>(..Part,z:app.T):word
pub family Build name
  pub fn name:Sig => word(x)
pub fn get:Sig
  return word(x +% 1) +% word(z +% 1)
""", files={"hue.vive": "pub type T = u16\npub fn pair(v:T):T => v"})
        api = request("api", **view)
        worker, = request("signature", entry="get", **view)["signatures"]
        types = [r["type"] for r in worker["parameters"]]
        header, = api["templates"]["Build"]["headers"]
        self.assertEqual([r["type"] for r in header["parameters"]], types)
        self.assertEqual([api["aliases"][t]["resolved"]["kind"] for t in types], ["u8", "u16"])
        view["files"]["hue.vive"] = view["files"]["hue.vive"].replace("u16", "u8")
        self.assertNotEqual(api["fingerprint"], request("api", **view)["fingerprint"])

        view["source"] = view["source"].replace("as app", "as ink").replace("app.T", "ink.T")
        unshadowed = request("api", **view)
        view["files"]["old/app.vive"] = "pub type T = u32"
        view["source"] = 'import "old/app.vive" as old\n' + view["source"]
        self.assertEqual(unshadowed, request("api", **view))

    def test_protected_worker_input_uses_the_supplied_column(self):
        source = """codes Values = role=7 spare=9
fragment Bind(place dst, syntax {outer}, syntax {inner})
  calc := fn({outer}:word):word
    nested := fn({inner}:word):word
      return {outer} *% 10 +% {inner}
    return nested({inner}: Values::{inner})?
  dst = calc({outer}: 3)?
fragment Relay(place out)
  static for (left,right) in [(role,role)]
    static for {right} in [spare]
      expand Bind(out,left,right)
pub fn probe() -> out:word
  expand Relay(out)
"""
        run = request("run", path="main.vive", source=source, entry="probe")
        self.assertEqual(run["observation"]["result"], 77)

    def test_supplied_worker_header_keeps_its_splice_column(self):
        source = """codes Small = Seed=0
codes Large = Seed=5
signature Small value:u8
signature Large value:u16
fragment Bind(place dst, syntax head, syntax seed)
  f := {head} => word(value -% 1)
  dst = f({seed})?
fragment Relay(place dst)
  static for key in [Small]
    static for {key} in [Large]
      expand Bind(dst, fn(..key):word, key::Seed)
pub fn probe() -> out:word
  expand Relay(out)
"""
        for key, expected in (("key", 255), ("{key}", 65535)):
            program = source.replace("..key", ".." + key)
            run = request("run", path="main.vive", source=program, entry="probe")
            self.assertEqual(run["observation"]["result"], expected)

    def test_joined_name_keeps_each_column_and_the_leading_module(self):
        source = """import wire (Relay)
codes LeftKid = Price=1
codes Tag_Left = N=10
codes Tag_Right = N=20
fragment Read(place out,syntax {a},syntax {b})
  out = word({a}{b}::Price) +% Tag_{a}::N
pub fn probe() -> out:word
  static for label in [Kid]
    expand Relay(out,Read,Left,{label})
"""
        wire = """codes LeftKid = Price=2
codes RightKid = Price=4
pub fragment Relay(place dst,syntax put,syntax arg,syntax tail)
  static for key in [{arg}]
    static for {key} in [Right]
      expand put(dst,key,tail)
"""
        for key, expected in (("key", 11), ("{key}", 24)):
            relay = wire.replace("dst,key,tail", "dst," + key + ",tail")
            run = request("run", path="main.vive", source=source, entry="probe",
                          files={"wire.vive": relay})
            self.assertEqual(run["observation"]["result"], expected)

    def test_review_preserves_an_input_shared_by_a_catalog_and_its_member(self):
        wire = """codes Fee_First = First=3
codes Fee_Left = Left=5
fragment Take(place dst,syntax group,syntax member)
  dst = word(Fee_{group}::{member})
pub fragment Read(place out,syntax `key`=First)
  static for key in [Left]
    expand Take(out,`key`,{`key`})
"""
        client = "import wire (Read)\npub fn probe() -> out:word\n  expand Read(out,First)\n"
        run = request("run", path="app.vive", source=client, files={"wire.vive": wire}, entry="probe")
        self.assertEqual(run["observation"]["result"], 3)
        pin = request("api", path="wire.vive", source=wire)["fingerprint"]
        edit = wire.replace("First=3", "First=8")
        self.assertNotEqual(request("api", path="wire.vive", source=edit)["fingerprint"], pin)

    def test_review_distinguishes_renamed_columns_from_supplied_values(self):
        fixed = """codes Rate_A = A=21 B=22
codes Rate_B = A=24 B=25
fragment Choose(place dst,syntax names)
  static for {names} in [(A,B)]
    dst = word(Rate_{Book}::{Item})
pub fragment Read(place dst,syntax left,syntax right)
  expand Choose(dst,(left,right))
"""
        def observe(source, args):
            app = f"import rates (Read)\npub fn probe() -> dst:word\n  expand Read(dst,{args})\n"
            run = request("run", path="app.vive", source=app, files={"rates.vive": source}, entry="probe")
            pin = request("api", path="rates.vive", source=source)["fingerprint"]
            return run["observation"]["result"], pin

        amount, approved = observe(fixed, "Book,Item")
        self.assertEqual(amount, 22)
        self.assertEqual(observe(fixed.replace("A=21", "A=26"), "Item,Book"), (24, approved))

        offered = (fixed.replace("syntax names)", "syntax names,syntax rows)")
                   .replace("[(A,B)]", "{rows}")
                   .replace("syntax right)", "syntax right,syntax rows)")
                   .replace("(left,right))", "(left,right),rows)"))
        args = "Book,Item,[(A,A)]"
        before, approved = observe(offered, args)
        after, changed = observe(offered.replace("A=21", "A=26"), args)
        self.assertEqual((before, after), (21, 26))
        self.assertNotEqual(approved, changed)

    def test_review_keeps_an_implicitly_forwarded_static_input_open(self):
        lib = """codes Frame1 = Width=11
codes Frame2 = Width=12
fragment Step(place dst,syntax front,syntax back)
  dst = word(71+%{front}{back}::Width+%71)
fragment Next(place dst,static k)
  expand Step(dst,Frame,{k})
pub fragment Quote(place dst,static k=1)
  expand Next(..)
"""
        pin = request("api", path="lib.vive", source=lib)["fingerprint"]
        for arg, price in (("", 11), (",2", 12)):
            edited = lib.replace(f"Width={price}", "Width=42")
            client = f"import lib (Quote)\npub fn probe() -> dst:word\n  expand Quote(dst{arg})\n"
            run = request("run", path="app.vive", source=client, files={"lib.vive": edited}, entry="probe")
            self.assertEqual(run["observation"]["result"], 184)
            self.assertNotEqual(request("api", path="lib.vive", source=edited)["fingerprint"], pin)

    def test_review_prices_a_public_argument_that_names_a_private_column(self):
        provider = """codes i_Fee = At=2
codes j_Fee = At=3
codes Idle = At=1
pub fragment Read(place dst,syntax T=i)
  static for {U} in [i,j]
    dst = word({T}_Fee::At) +% word(Idle::At)
"""
        app = """import fees (Read)
codes j_Fee = At=7
pub fn probe() -> dst:word
  expand Read(dst,{U})
"""
        def observe(source):
            run = request("run", path="app.vive", source=app, files={"fees.vive": source}, entry="probe")
            grant = request("api", path="fees.vive", source=source)
            return run["observation"]["result"], grant["fingerprint"]

        before, approval = observe(provider)
        after, changed = observe(provider.replace("At=3", "At=5"))
        self.assertEqual((before, after), (4, 6))
        self.assertNotEqual(approval, changed)
        self.assertEqual(observe(provider.replace("At=1", "At=2")), (5, approval))

        middle = """import fees (Read as Inner)
codes j_Fee = At=3
pub fragment Read(place dst,syntax name=i)
  expand Inner(dst,{name})
"""
        def through(source):
            run = request("run", path="app.vive", source=app.replace("import fees", "import relay"),
                          files={"relay.vive": middle, "fees.vive": source}, entry="probe")
            grant = request("api", path="relay.vive", source=middle, files={"fees.vive": source})
            return run["observation"]["result"], grant["fingerprint"]

        before, approval = through(provider)
        after, changed = through(provider.replace("At=3", "At=5"))
        self.assertEqual((before, after), (4, 6))
        self.assertNotEqual(approval, changed)

        guarded = provider.replace(
            "dst = word({T}_Fee::At) +% word(Idle::At)",
            "static if {T}_Fee::At < 4\n      dst = 11\n    static else\n      dst = 17",
        )
        before, approval = observe(guarded)
        after, changed = observe(guarded.replace("At=3", "At=5"))
        self.assertEqual((before, after), (11, 17))
        self.assertNotEqual(approval, changed)

    def test_review_reads_a_protected_name_at_the_start_of_a_condition(self):
        library = """codes F_i = N=11
codes F_j = N=13
pub fragment Read(place dst,syntax T=i)
  static for `T` in [i,j]
    static if F_`T`::N < 14
      dst = 20
    static else
      dst = 24
"""
        client = "import lib (Read)\npub fn probe() -> dst:word\n  expand Read(dst,i)\n"
        changed = library.replace("N=13", "N=17")
        before = request("api", path="lib.vive", source=library)["fingerprint"]
        run = request("run", path="app.vive", source=client, files={"lib.vive": changed}, entry="probe")
        self.assertEqual(run["observation"]["result"], 24)
        self.assertNotEqual(request("api", path="lib.vive", source=changed)["fingerprint"], before)

    def test_review_prices_an_enclosing_column_through_a_protected_role(self):
        provider = """codes Fee_i = At=2
codes Fee_j = At=3
codes Fee_k = At=5
pub fragment Read(place dst,syntax T=i)
  static for T in [i,j]
    dst = word(Fee_{T}::At)
"""
        app = """import fees (Read)
pub fn probe() -> dst:word
  static for {`T`} in [k]
    expand Read(dst,`T`)
"""
        approved = request("api", path="fees.vive", source=provider)["fingerprint"]
        changed = provider.replace("At=5", "At=7")
        actual = request("run", path="app.vive", source=app, files={"fees.vive": changed}, entry="probe")
        self.assertEqual(actual["observation"]["result"], 7)
        self.assertNotEqual(approved, request("api", path="fees.vive", source=changed)["fingerprint"])

    def test_review_distinguishes_fixed_and_supplied_grouped_guards(self):
        head = """codes Fee_j = At=3
pub fragment Read(place dst,syntax T=j,static flag=0)
  dst = 1
"""
        fixed = """  static live := (
    0 == 1
  )
  static if live
    dst = word(Fee_{T}::At)
"""
        opened = "  static for `flag` in [0]\n" + "".join(
            "  " + line for line in fixed.replace("0 == 1", "{flag} == 1").splitlines(True)
        )
        ambient = opened.replace("for `flag`", "for flag").replace("{flag}", "{`flag`}")
        main = "import lib (Read)\npub fn probe() -> dst:word\n"
        direct = main + "  expand Read(dst,j,1)\n"
        caller = main + "  static for `flag` in [1]\n    expand Read(dst,j,{flag})\n"
        cases = ((head + fixed, direct, 1), (head + opened, direct, 5),
                 (head.replace("static", "syntax") + ambient, caller, 5))
        for body, client, expected in cases:
            changed = body.replace("At=3", "At=5")
            run = request("run", path="app.vive", source=client, entry="probe", files={"lib.vive": changed})
            self.assertEqual(run["observation"]["result"], expected)
            before = request("api", path="lib.vive", source=body)["fingerprint"]
            after = request("api", path="lib.vive", source=changed)["fingerprint"]
            self.assertEqual(before != after, expected == 5)

    def test_review_keeps_a_supplied_binder_distinct_from_a_fixed_local(self):
        library = """codes Fee_j = At=3
fragment Read(place dst,syntax T=j,syntax flag=0)
  dst = 19
  static flag := 0
  static live := flag == 1
  static if live
    dst = word(Fee_{T}::At)
pub fragment Offer(place dst,syntax T=j,syntax Q=0)
  expand Read(dst,{T},{Q})
"""
        client = """import lib (Offer)
pub fn probe() -> dst:word
  static for `flag` in [1]
    expand Offer(dst,j,{flag})
"""
        numeric = library.replace("flag == 1", "flag +% 2").replace("live", "n")
        for body, expected in (
            (library, 5),
            (library.replace("{Q}", "fixed"), 19),
            (library.replace("if live", "if false && live"), 19),
            (library.replace("if live", "if live && !live"), 19),
            (library.replace("if live", "if live != live"), 19),
            (library.replace("if live", "if true && live"), 5),
            (numeric.replace("if n", "if n != n || n > 2"), 5),
        ):
            edited = body.replace("At=3", "At=5")
            run = request("run", path="app.vive", source=client, files={"lib.vive": edited}, entry="probe")
            self.assertEqual(run["observation"]["result"], expected)
            pin = request("api", source=body, path="lib.vive")["fingerprint"]
            renewed = request("api", source=edited, path="lib.vive")["fingerprint"]
            self.assertEqual(pin != renewed, expected == 5)

    def test_review_keeps_both_suppliers_of_the_same_selected_offset(self):
        wire = """import provider (Issue)
codes First_Pos = At=0 Last=3
pub fragment Put(place data,syntax member=At)
  expand Issue(data,First,{member})
"""
        provider = """codes First_Pos = At=0 Last=2
codes First_Pos_Pos = At=0 Last=8
pub fragment Issue(place data,syntax `key`=First,syntax field=At)
  static for key in [Left]
    static for `key` in [First_Pos]
      data.u16le[@word(`key`::{field}) +% word(`key`_Pos::{field})] = 513
"""
        source = "import wire (Put)\npub fn probe(edit data:mutbytes)\n  expand Put(data,Last)\n"
        api = request("api", path="wire.vive", source=wire, files={"provider.vive": provider})
        for old in (2, 3, 8):
            changed = wire.replace(f"Last={old}", "Last=5")
            files = {"provider.vive": provider.replace(f"Last={old}", "Last=5")}
            review = request("api", path="wire.vive", source=changed, files=files)
            files["wire.vive"] = changed
            run = request("run", path="app.vive", source=source, files=files,
                          entry="probe", inputs=["hex:00000000000000"])["observation"]
            self.assertEqual(run["status"], "ok" if old == 8 else "err")
            self.assertEqual(review["fingerprint"] != api["fingerprint"], old != 8)

    def test_review_keeps_a_whole_catalog_and_its_selected_component_distinct(self):
        client = "import wire (Quote)\npub fn probe() -> out:word\n  expand Quote(out,First,Extra)\n"
        for slot, left, columns, active in (
            ("{key}", "key", "key in [Right]", (1, 5)),
            ("{`key`}", "key", "key in [Right]", (1, 5)),
            ("key", "Left", "`key` in [Left]\n    static for {`key`} in [Right]", (1, 5)),
            ("key", "Left", "{`key`} in [Left]\n    static for `key` in [Right]", (3, 7)),
        ):
            pad = "      " if "\n" in columns else "    "
            source = f"""codes {left} = At=0 Extra=1
codes {left}_Fee = At=0 Extra=3
codes Right_Fee = At=0 Extra=5
codes Right = At=0 Extra=7
pub fragment Quote(place out,syntax {slot}=First,syntax member=At)
  static for {columns}
{pad}out = word(`key`::{{member}}) +% word(`key`_Fee::{{member}})
"""
            run = request("run", path="app.vive", source=client, files={"wire.vive": source}, entry="probe")
            self.assertEqual(run["observation"]["result"], sum(active))
            pin = request("api", path="wire.vive", source=source)["fingerprint"]
            for price in (1, 3, 5, 7):
                edit = source.replace(f"Extra={price}", "Extra=9")
                changed = request("api", path="wire.vive", source=edit)["fingerprint"] != pin
                self.assertEqual(changed, price in active)

    def test_captures_of_the_same_input_stay_paired_through_a_relay(self):
        tables = "codes Frame1 = Tax1=7 Tax2=8\ncodes Frame2 = Tax1=9 Tax2=6\n"
        shadow = tables.replace("Tax1=7", "Tax1=6")
        sink = shadow + """pub fragment Step(place dst,syntax head,syntax tail)
  dst = 71 +% word({head}::{tail})
"""
        mid = "import sink (Step)\n" + tables + """fragment Pair(place dst,static first,static last)
  expand Step(dst,Frame{first},Tax{last})
pub fragment Relay(place dst,static a,static b=a)
  expand Pair(dst,a,b)
"""
        source = "import mid (Relay)\n" + shadow + """pub fragment Quote(place dst,syntax i=1,syntax j=i)
  expand Relay(dst,ARGS)
"""
        app = "import lib (Quote)\npub fn probe() -> dst:word\n  expand Quote(dst,1,2)\n"
        files = {"mid.vive": mid, "sink.vive": sink}
        for args in ("i", "i,i", "i,j"):
            body = source.replace("ARGS", args)
            pin = request("api", path="lib.vive", source=body, files=files)["fingerprint"]
            moved = {name: "\n" * 7 + text for name, text in files.items()}
            shifted = request("api", path="lib.vive", source="\n" * 7 + body, files=moved)
            self.assertEqual(shifted["fingerprint"], pin)
            for price, value in [("Tax1=7", 79 if args == "i,j" else 76),
                                 ("Tax2=8", 76 if args == "i,j" else 78)]:
                edited = {**files, "mid.vive": mid.replace(price, price[:-1] + "5")}
                run = request("run", path="app.vive", source=app, files={**edited, "lib.vive": body}, entry="probe")
                self.assertEqual(run["observation"]["result"], value)
                changed = request("api", path="lib.vive", source=body, files=edited)["fingerprint"] != pin
                self.assertEqual(changed, price == "Tax1=7" or args == "i,j")

    def test_a_forwarded_type_name_can_be_shadowed_by_a_column_or_place(self):
        column = """fragment Take(place dst,syntax name,syntax inputs,syntax saved={name})
  static for name in inputs
    dst = {name}.bit_width
pub fragment Quote(place dst,syntax inputs)
  dst = 0
  expand Take(dst,Local_A,inputs)
"""
        place = """record State bit_width:word derive copy forget
fragment Take(place dst,syntax name)
  dst = {name}.bit_width
pub fragment Quote(place dst)
  static for stem in [Local]
    static for k in [A]
      {stem}_{k} := State(3)
      expand Take(dst,{stem}_{k})
"""
        for body, args, answers in [
            (column, ",[u8]", (8, 8)),
            (column.replace("{name}.", "{saved}."), ",[u8]", (16, 32)),
            (place, "", (3, 3)),
            (place.replace("      {stem}_{k} := State(3)\n", ""), "", (16, 32)),
        ]:
            app = f"import top (Quote)\npub fn run() -> dst:word\n  expand Quote(dst{args})\n"
            pins = []
            for ty, expected in zip(("u16", "u32"), answers):
                lib = f"type Local_A = {ty}\n" + body
                result = request("run", path="app.vive", source=app, files={"top.vive": lib}, entry="run")
                self.assertEqual(result["observation"]["result"], expected)
                pins.append(request("api", source=lib, path="top.vive")["fingerprint"])
            self.assertEqual(pins[0] != pins[1], answers[0] != answers[1])

    def test_an_issued_numeric_property_keeps_its_type_through_folding(self):
        app = "import top (Quote)\npub fn probe() -> value:word\n  expand Quote(value,2)\n"
        for tail, body, types, values, exposed in [
            ("{k}", "static bits := {head}{tail}.bit_width\n  dst=bits", ("u16", "u32"), (16, 32), True),
            ("{k}", "dst=word({head}{tail}.max.bits)", ("u16", "u32"), (65535, 4294967295), True),
            ("{k}", "dst=word({head}{tail}.nan.bits.low)", ("f32", "f64"), (2143289344, 0), True),
            ("bits", "dst=word(Shape2.nan.{tail}.low)", ("f32", "f64"), (2143289344, 0), True),
            ("low", "dst=word(Shape2.nan.bits.{tail})", ("f32", "f64"), (2143289344, 0), False),
            ("bits", "dst=word(Shape2.bit_width.{tail})", ("u16", "u32"), (16, 32), False),
            ("{k}", "static bits := Shape2.bit_width\n  dst=bits", ("u16", "u32"), (16, 32), False),
        ]:
            pins = []
            for ty, value in zip(types, values):
                lib = f"""type Shape2 = {ty}
fragment Step(place dst,syntax head,syntax tail)
  {body}
pub fragment Quote(place dst,syntax k)
  expand Step(dst,Shape,{tail})
"""
                result = request("run", path="app.vive", source=app, files={"top.vive": lib}, entry="probe")
                self.assertEqual(result["observation"]["result"], value)
                pins.append(request("api", path="top.vive", source=lib)["fingerprint"])
            self.assertEqual(pins[0] != pins[1], exposed)

    def test_an_applied_numeric_selector_tracks_the_head_and_argument_separately(self):
        app = "import top (Quote)\npub fn run() -> dst:word\n  expand Quote(dst,2)\n"
        for target, head, tail, active in [
            ("{a}<{b}>.from_bits", "Shape{k}", "Item2", {"Shape2", "Item2"}),
            ("Shape2<{a}{b}>.from_bits", "Item", "{k}", {"Item2"}),
            ("Shape2<Item2>.{a}{b}", "from_", "bits", {"Shape2"}),
        ]:
            lib = f"""type Shape2<T> = T
type Item2 = u16
fragment Step(place dst,syntax a,syntax b)
  x := {target}(65537)?
  dst = word(x)
pub fragment Quote(place dst,syntax k)
  expand Step(dst,{head},{tail})
"""
            pin = request("api", source=lib, path="top.vive")["fingerprint"]
            for name, body in [("Shape2", lib.replace("= T", "= u32")),
                               ("Item2", lib.replace("u16", "u32"))]:
                run = request("run", path="app.vive", source=app, files={"top.vive": body}, entry="run")
                self.assertEqual(run["observation"]["result"], 65537)
                renewed = request("api", source=body, path="top.vive")["fingerprint"]
                self.assertEqual(pin != renewed, name in active)

    def test_review_follows_both_sides_of_a_selector_in_a_syntax_expression(self):
        source = """type Shape1 = u8
type Shape2 = u16
codes Rate = Tax=7
fragment Sum(place dst,syntax enabled,syntax lead,syntax first,syntax rest,syntax key)
  BODY
pub fragment Quote(place dst,syntax flag,syntax value)
  expand Sum(dst,flag,value,PARTS,Tax)
"""
        client = """import wire (Quote)
pub fn probe() -> out:word
  held := 71
  expand Quote(out,true,held)
"""
        for exposed, parts, statement in [
            (True, "Shape,2", "dst = lead +% {first}{rest}.bit_width +% Rate::{key}"),
            (True, "value+%Shape2.bit_width,2", "dst = {first} +% Rate::{key}"),
            (True, "it_,width", "dst = lead +% Shape2.b{first}{rest} +% Rate::{key}"),
            (True, "Shape,bit_width", "static for (prefix,slot) in [({first},1),({first},2)]\n    static if enabled\n"
             "      static if slot == 2\n        dst = lead +% {prefix}{slot}.{rest} +% Rate::{key}"),
            (False, "Shape,2", "dst = lead +% Shape2.bit_width +% Rate::Tax"),
        ]:
            body = source.replace("PARTS", parts).replace("BODY", statement)
            pin = request("api", path="wire.vive", source=body)["fingerprint"]
            for old, new, value in [("u8", "u64", 94), ("u16", "u32", 110), ("Tax=7", "Tax=9", 96)]:
                edited = body.replace(old, new)
                run = request("run", path="app.vive", source=client, files={"wire.vive": edited}, entry="probe")
                self.assertEqual(run["observation"]["result"], value)
                changed = request("api", path="wire.vive", source=edited)["fingerprint"] != pin
                self.assertEqual(changed, exposed and old != "u8")

    def test_review_includes_the_type_in_a_supplied_constructor_or_query(self):
        client = "import wire (Quote)\npub fn probe() -> out:word\n  expand Quote(out)\n"
        for statement, results in [
                ("x := {head}{tail}.from_bits(257)?\n  dst = word(x)", (1, 257)),
                ("dst = sizeof<{head}{tail}>() +% 71", (72, 73))]:
            pins = []
            for ty, value in zip(("u8", "u16"), results):
                source = f"""type Shape2 = {ty}
fragment Step(place dst,syntax head,syntax tail)
  {statement}
pub fragment Quote(place dst)
  expand Step(dst,Shape,2)
"""
                run = request("run", path="app.vive", source=client, files={"wire.vive": source}, entry="probe")
                self.assertEqual(run["observation"]["result"], value)
                pins.append(request("api", path="wire.vive", source=source)["fingerprint"])
            self.assertNotEqual(*pins)

    def test_an_operand_keeps_each_suppliers_binding_for_the_same_name(self):
        files = {"types.vive": "pub type A = u8\npub type B = u32", "mid.vive": """import types (B as WireA)
import last (Next)
pub fragment Pass(place dst,syntax key,syntax base)
  expand Next(dst,key,{base}+%Wire{key}.bit_width)
"""}
        source = """import types (A as WireA)
import mid (Pass)
pub fragment Read(place dst,syntax key)
  expand Pass(dst,key,71+%Wire{key}.bit_width)
"""
        client = "import wire (Read)\npub fn probe() -> out:word\n  expand Read(out,A)\n"
        pins = []
        for target, value in [("A", 119), ("B", 143)]:
            files["last.vive"] = f"""import types ({target} as WireA)
fragment Step(place dst,syntax value)
  dst = word({{value}})
pub fragment Next(place dst,syntax key,syntax base)
  expand Step(dst,{{base}}+%Wire{{key}}.bit_width)
"""
            run = request("run", path="app.vive", source=client, entry="probe",
                          files={**files, "wire.vive": source})
            self.assertEqual(run["observation"]["result"], value)
            pins.append(request("api", path="wire.vive", source=source, files=files)["fingerprint"])
        self.assertNotEqual(*pins)

    def test_review_follows_the_supplier_of_a_captured_type_name(self):
        client = """import wire (Read)
codes Tags = Box=1
type Box = u8
pub fn probe() -> out:word
  expand Read(out,ARG)
"""
        for entry, inner, operand, supplier in [
                ("static", "syntax", "nameof(Tags,1)", "wire.vive"),
                ("syntax", "static", "nameof(Tags,1)", "mid.vive"),
                ("syntax", "syntax", "nameof(Tags,1)", "mid.vive"),
                ("syntax", "syntax", "Box", None)]:
            local = entry == inner and supplier == "mid.vive"
            forward = "static for i in [1,1]\n    expand Pass(..)" if local else "expand Pass(..)"
            bind = "static name := key\n  " if local else ""
            head = "{name}" if local else "{key}"
            files = {
                "wire.vive": f"""import mid (Pass)
type Box = u16
pub fragment Read(place dst,{entry} key)
  {forward}
""",
                "mid.vive": f"""type Box = u32
fragment Step(place dst,syntax value)
  dst = word({{value}})
pub fragment Pass(place dst,{inner} key)
  {bind}expand Step(dst,71+%{head}.bit_width)
"""}
            def pin(modules):
                return request("api", path="wire.vive", source=modules["wire.vive"],
                               files={"mid.vive": modules["mid.vive"]})["fingerprint"]
            approved = pin(files)
            width = {"wire.vive": 16, "mid.vive": 32, None: 8}[supplier]
            for file, bits in [("wire.vive", 16), ("mid.vive", 32)]:
                edited = {**files, file: files[file].replace(f"u{bits}", "u64")}
                run = request("run", source=client.replace("ARG", operand), path="app.vive",
                              files=edited, entry="probe")
                self.assertEqual(run["observation"]["result"], 71 + (64 if file == supplier else width))
                self.assertEqual(pin(edited) != approved, file == supplier)

    def test_a_static_word_can_supply_the_catalog_of_a_split_selector(self):
        client = """import wire (Read)
codes Tags = Sale=1
codes Sale = Tax=19
pub fn probe() -> dst:word
  expand Read(dst,nameof(Tags,1))
"""
        step = """pub fragment Step(place dst,syntax lead,syntax tail)
  dst = 50 +% word({lead}::{tail})
"""
        source = """import peer (Step)
codes Sale = Tax=7
fragment Pass(place dst,syntax key)
  static name := key
  expand Step(dst,{name},Tax)
pub fragment Read(place dst,syntax key)
  expand Pass(..)
"""
        def pin(wire):
            return request("api", path="wire.vive", source=wire, files={"peer.vive": step})["fingerprint"]

        pins = []
        for value in (7, 8):
            wire = source.replace("Tax=7", f"Tax={value}")
            run = request("run", path="app.vive", source=client, entry="probe",
                          files={"wire.vive": wire, "peer.vive": step})
            self.assertEqual(run["observation"]["result"], 50 + value)
            pins.append(pin(wire))
        self.assertEqual(pins[0], pin("\n" + source))
        self.assertNotEqual(*pins)

    def test_a_protected_guard_can_supply_a_type_in_a_syntax_operand(self):
        client = """import wire (Choose)
type true_Size = u8[17]
pub fn probe() -> dst:word
  static for {`Y`} in [true]
    expand Choose(dst,`Y`)
"""
        source = """type true_Size = u8[7]
fragment Issue(place dst,syntax expr)
  dst = word({expr})
fragment Read(place dst,MODE key)
  expand Issue(dst,50+%sizeof<{key}_Size>())
pub fragment Choose(place dst,syntax gate=0)
  dst = 0
  static for gate in [0]
    static for (flag,spare) in [({gate},0)]
      static if {flag} == 1
        expand Read(dst,{gate})
"""
        copied = source.replace("  expand Issue", "  static for key in [{key}]\n    expand Issue")
        for template, mode, expected in [(source, "syntax", [67, 67]), (source, "static", [57, 58]),
                                         (copied, "static", [57, 58])]:
            results, pins = [], []
            for size in (7, 8):
                wire = template.replace("MODE", mode).replace("[7]", f"[{size}]")
                run = request("run", path="app.vive", source=client, files={"wire.vive": wire}, entry="probe")
                results.append(run["observation"]["result"])
                pins.append(request("api", path="wire.vive", source=wire)["fingerprint"])
            self.assertEqual(results, expected)
            self.assertEqual(pins[0] != pins[1], mode == "static")

    def test_review_keeps_an_omitted_owner_when_a_range_forwards_other_inputs(self):
        provider = """type Frame1 = u8
type Frame2 = u16
type Other2 = u32
fragment Step(place dst,syntax first,syntax last,syntax key)
  dst = 71 +% {first}{last}.bit_{key} +% 71
fragment Next(place dst,syntax member,syntax slot,syntax stem)
  expand Step(dst,{stem},{slot},{member})
pub fragment Read(place dst,syntax member,syntax slot=1,syntax stem=Frame)
  expand Next(..)
"""
        client = """import wire (Read)
type Frame2 = u8
type Other2 = u8
pub fn probe() -> answer:word
  expand Read(answer,width,2)
"""
        pin = request("api", path="wire.vive", source=provider)["fingerprint"]
        for old, new, expected in [("u16", "u64", 206), ("u32", "u64", 158)]:
            body = provider.replace(old, new)
            app = dict(path="app.vive", entry="probe", files={"wire.vive": body})
            self.assertEqual(request("run", source=client, **app)["observation"]["result"], expected)
            explicit = client.replace("width,2)", "width,2,Frame)")
            self.assertEqual(request("run", source=explicit, **app)["observation"]["result"], 150)
            self.assertEqual(request("api", path="wire.vive", source=body)["fingerprint"] != pin, old == "u16")

    def test_review_follows_columns_in_composed_catalog_names(self):
        def check(source, name, expected):
            client = f"import wire (Quote)\npub fn probe() -> out:word\n  expand Quote(out,{name},Extra)\n"
            result = request("run", path="app.vive", source=client, files={"wire.vive": source}, entry="probe")
            self.assertEqual(result["observation"]["result"], expected)
            pin = request("api", path="wire.vive", source=source)["fingerprint"]
            for fee in (expected, 7):
                edited = source.replace(f"Extra={fee}", "Extra=9")
                self.assertEqual(request("api", path="wire.vive", source=edited)["fingerprint"] != pin, fee == expected)

        catalogs = """codes Left_Fee = At=0 Extra=3
codes Right_Fee = At=0 Extra=5
codes Spare_Fee = At=0 Extra=7
"""
        named = catalogs + """pub fragment Quote(place out,syntax key=First,syntax member=At)
  static for key in [Left]
    static for item in [Right]
      out = word({item}_Fee::{member})
"""
        check(named, "Right", 3)
        check(named, "`Right`", 5)
        for column in ("`key`", "{`key`}"):
            quoted = catalogs + f"""pub fragment Quote(place out,syntax `key`=First,syntax member=At)
  static for `key` in [Left]
    static for {column} in [Right]
      out = word({{key}}_Fee::{{member}})
"""
            check(quoted, "{First}", 5)

    def test_nested_list_selects_the_private_offsets_that_reach_a_write(self):
        wire = """codes Left_Pos = At=0 Last=1
codes Right_Pos = At=2 Last=3
codes key_Pos = At=4 Last=5
fragment Store(place data,syntax position,syntax field,n:word=word({position}::{field}))
  data.u16le[@n] = 513
pub fragment Put(place data,syntax member=At)
  static for key in [Left,`Right`]
    static for cell in [key]
      data.u16le[@word({cell}_Pos::{member})] = 513
"""
        source = "import wire (Put)\npub fn probe(edit data:mutbytes)\n  expand Put(data,Last)\n"
        forwarding = wire.replace("data.u16le[@word({cell}_Pos::{member})] = 513",
                                  "expand Store(data,{cell}_Pos,{member})")
        for body in (wire, forwarding):
            pin = request("api", path="wire.vive", source=body)["fingerprint"]
            for old, status, after in [(3, "err", [0, 1, 2, 0, 0]), (5, "ok", [0, 1, 2, 1, 2])]:
                changed = body.replace(f"Last={old}", "Last=6")
                run = request("run", path="app.vive", source=source, files={"wire.vive": changed},
                              entry="probe", inputs=["hex:0000000000"])["observation"]
                self.assertEqual((run["status"], run["mutableBytes"]), (status, [after]))
                review = request("api", path="wire.vive", source=changed)
                self.assertEqual(review["fingerprint"] != pin, old == 3)

    def test_a_forwarded_catalog_name_keeps_its_selected_offset(self):
        source = """codes Tag_key = N=0
codes Tag_Left = N=1
fragment Put(place out,syntax slot)
  out[word({slot}::N)] = 9
fragment Send(place dst,syntax a,syntax prefix=Tag)
  expand Put(dst,{prefix}_{a})
  expand Put(dst,Tag_{a})
pub fn probe(edit buf:mutbytes)
  static for key in [Left]
    expand Send(buf,key)
pub fn quoted(edit buf:mutbytes)
  static for {`key`} in [key]
    static for `key` in [Left]
      expand Send(buf,`key`)
"""
        for entry in ('probe', 'quoted'):
            for data, status, after in [('hex:0102', 'ok', [1, 9]), ('hex:01', 'err', [1])]:
                run = request('run', path='app.vive', source=source, entry=entry, inputs=[data])
                result = run['observation']
                self.assertEqual((result['status'], result['mutableBytes']), (status, [after]))

    def test_nested_columns_preserve_the_callers_output_place(self):
        source = """codes Book_first = Fee=3
codes Book_second = Fee=5
fragment Write(place dst, syntax {n})
  dst = Book_{n}::Fee
fragment Select(place dst)
  static for {dst} in [first]
    static for `dst` in [second]
      expand Write(dst,{dst})
pub fn probe():word
  dst := 7
  out := 0
  expand Select(out)
  return out *% 10 +% dst
"""
        run = request("run", path="main.vive", source=source, entry="probe")
        self.assertEqual(run["observation"]["result"], 37)

    def test_list_cells_keep_the_column_selected_through_public_inputs(self):
        read = """codes Left_Pos = Left=5
fragment Take(place dst,syntax field,syntax items=[{`Key`}])
  static for cell in items
    dst = word({cell}_Pos::{field})
"""
        relay = """fragment Inner(place dst,syntax Key,syntax member)
  static for Key in [Left]
    expand Take(dst,{member},[`Key`])
pub fragment Get(place dst,syntax alias=First,syntax member=At)
  expand Inner(dst,{alias},{member})
"""
        tied = """pub fragment Get(place dst,syntax `Key`=First)
  static for `Key` in [Left]
    expand Take(dst,{`Key`},[{Key}])
"""
        for wire, inputs, items in (
            (read + relay, "`Key`,Left", "[`Key`]"),
            (read.replace("{`Key`}", "{Key}") + tied, "{Key}", "[{Key}]"),
        ):
            client = f"import wire (Get)\npub fn probe() -> dst:word\n  expand Get(dst,{inputs})\n"
            for source in (wire, wire.replace("," + items + ")", ")")):
                pins = []
                for value in (5, 7):
                    edited = source.replace("Left=5", f"Left={value}")
                    run = request("run", path="app.vive", source=client, files={"wire.vive": edited}, entry="probe")
                    self.assertEqual(run["observation"]["result"], value)
                    pins.append(request("api", path="wire.vive", source=edited)["fingerprint"])
                self.assertNotEqual(*pins)

    def test_a_private_caller_word_can_disable_a_supplied_column(self):
        wire = """codes Left_Pos = Last=5
fragment Take(place dst,syntax member,static flag,syntax rows)
  static for cell in rows
    static if flag == 1
      dst = word({cell}_Pos::{member})
    static else
      dst = 0
pub fragment Get(place dst,syntax Key=First,syntax field=At)
  static for Key in [Left]
    static prior := 0
    expand Take(dst,{field},prior,[`Key`])
"""
        client = "import wire (Get)\npub fn probe() -> dst:word\n  expand Get(dst,`Key`,Last)\n"
        run = request("run", path="app.vive", source=client, files={"wire.vive": wire}, entry="probe")
        self.assertEqual(run["observation"]["result"], 0)
        before = request("api", path="wire.vive", source=wire)
        after = request("api", path="wire.vive", source=wire.replace("Last=5", "Last=7"))
        self.assertEqual(before["fingerprint"], after["fingerprint"])

    def test_a_guarded_pair_selects_one_member_and_table_type(self):
        wire = """codes Left_Blue = Blue=5 Last=8
table Add_Left_Blue u16
  1
fragment Deposit(place out,syntax a,syntax b,n:word=word(Add_{a}_{b}[0]),fee:word=word({a}_{b}::{b}))
  out = n +% fee
fragment Take(place dst,static flag,syntax pairs)
  static for (p,q) in pairs
    static enabled := flag
    static for flag in [1]
      static if INPUT == 1
        READ
      static else
        dst = 0
pub fragment Get(place dst,syntax Key=First,syntax Side=Second)
  static for (Key,Side) in [(Left,Blue)]
    expand Take(dst,ACTIVE,[({Key},{`Side`})])
"""
        client = "import wire (Get)\npub fn probe() -> dst:word\n  expand Get(dst,Key,`Side`)\n"

        def pin(source):
            return request("api", path="wire.vive", source=source)["fingerprint"]

        for read in ("dst = word(Add_{p}_{q}[0]) +% word({p}_{q}::{q})", "expand Deposit(dst,{p},{q})"):
            for test, flag, price in (("enabled", 0, 0), ("enabled", 1, 6), ("flag", 0, 6)):
                source = wire.replace("READ", read).replace("ACTIVE", str(flag)).replace("INPUT", test)
                run = request("run", path="app.vive", source=client, files={"wire.vive": source}, entry="probe")
                self.assertEqual(run["observation"]["result"], price)
                original = pin(source)
                self.assertEqual(original, pin(source.replace("Last=8", "Last=9")))
                for old, new in [("Blue=5", "Blue=7"), ("u16", "f64")]:
                    self.assertEqual(price != 0, original != pin(source.replace(old, new)))

    def test_a_split_pair_can_choose_both_parts_of_a_private_name(self):
        wire = """codes Left_Blue = Last=5
fragment Take(place dst,syntax member,static flag,syntax items=[({`Key`},{`Side`})])
  static for (p,q) in items
    static if flag == 1
      dst = word({p}_{q}::{member})
    static else
      dst = 0
pub fragment Get(place dst,syntax Key=First,syntax Side=Second,syntax label=At,static mode=0)
  static for (Key,
              Side) in [(Left,Blue)]
    expand Take(dst,{label},mode)
"""
        client = "import wire (Get)\npub fn probe() -> dst:word\n  expand Get(dst,`Key`,`Side`,Last,1)\n"
        pins = []
        for value in (5, 7):
            edited = wire.replace("Last=5", f"Last={value}")
            run = request("run", path="app.vive", source=client, files={"wire.vive": edited}, entry="probe")
            self.assertEqual(run["observation"]["result"], value)
            pins.append(request("api", path="wire.vive", source=edited)["fingerprint"])
        self.assertNotEqual(*pins)

    def test_two_columns_can_choose_a_private_name_with_an_open_suffix(self):
        wire = """codes Left_Blue_Green = Last=5
fragment Take(place dst,syntax member,syntax rows)
  static for (p,q,r) in rows
    dst = word({p}_{q}_{r}::{member})
pub fragment Get(place dst,syntax Key,syntax Side,syntax `Tag`,syntax label)
  static for (Key,Side,`Tag`) in [(Left,Blue,Gold)]
    expand Take(dst,{label},[{`Key`} {`Side`} {Tag}])
"""
        client = "import wire (Get)\npub fn probe() -> dst:word\n  expand Get(dst,`Key`,`Side`,Green,Last)\n"
        pins = []
        for value in (5, 7):
            edited = wire.replace("Last=5", f"Last={value}")
            run = request("run", path="app.vive", source=client, files={"wire.vive": edited}, entry="probe")
            self.assertEqual(run["observation"]["result"], value)
            pins.append(request("api", path="wire.vive", source=edited)["fingerprint"])
        self.assertNotEqual(*pins)

    def test_a_supplied_list_can_select_a_quoted_helper_price(self):
        price = """codes Fee = left=8 right=16
fragment Give(place dst,syntax field,n:word=word(Fee::{field}))
  dst = n
"""
        quoted = """fragment Relay(place dst,syntax tag)
  static for %s in [left]
    expand Give(dst,tag)
pub fragment Read(place dst,syntax rows=[left])
  static for %s in rows
    expand Relay(dst,`K`)
"""
        rows = """fragment Rows(place dst,syntax xs)
  static for field in {xs}
    expand Give(dst,field)
fragment Relay(place dst,syntax cells)
  expand Rows(dst,{cells})
"""
        forwarded = rows + """pub fragment Read(place dst,syntax rows=[left])
  static for unused in [0]
    expand Relay(dst,{rows})
"""
        named = rows + """pub fragment Read(place dst,syntax %s=unused)
  static for %s in [%s]
    expand Relay(dst,[%s])
"""
        cases = (('[right]', quoted % ('{tag}', 'K')), ('[right]', quoted % ('tag', '{`K`}')),
                 ('[right]', forwarded), ('left', named % ('{left}', 'left', 'right', '`left`')),
                 ('left', named % ('{left}', '{left}', 'right', 'left')),
                 ('right', named % ('{K}', 'K', 'left', '`K`,{K}')),
                 ('`left`', named % ('left', 'left', 'right', '`left`')))
        for operand, path in cases:
            app = f'import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,{operand})'
            lib = price + path
            changed = lib.replace('right=16', 'right=42')
            value = request('run', path='app.vive', source=app, files={'lib.vive': changed}, entry='run')
            self.assertEqual(value['observation']['result'], 42)
            before = request('api', path='lib.vive', source=lib)
            after = request('api', path='lib.vive', source=changed)
            self.assertNotEqual(before['templates']['Read'], after['templates']['Read'])
            self.assertNotEqual(before['fingerprint'], after['fingerprint'])

    def test_a_relay_prices_only_the_expression_in_the_selected_row(self):
        lib = """codes Fees = N=3
codes Tax = N=7
fragment Price(place dst,n:word)
  dst = n
fragment Via(place dst,syntax amount)
  expand Price(dst,amount)
pub fragment Read(place dst)
  static for (i,book) in [(1,Fees),(2,Tax)]
    static if i == 1
      expand Via(dst,word({book}::N))
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)"
        for term in ("{book}::N", "word({book}::N)"):
            source = lib.replace("word({book}::N)", term)
            base = request("api", path="lib.vive", source=source)["fingerprint"]
            for fee in (3, 7):
                edit = source.replace(f"N={fee}", "N=11")
                result = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
                self.assertEqual(result["observation"]["result"], 11 if fee == 3 else 3)
                pin = request("api", path="lib.vive", source=edit)["fingerprint"]
                self.assertEqual(base != pin, fee == 3, term)

    def test_range_prices_keep_the_column_and_its_index_together(self):
        source = """codes Cost_2 = r0=1 r1=3
codes Cost_3 = r0=5 r1=7
fragment Price(place dst, n:word)
  dst +%= n
pub fragment Read(place dst)
  dst = 0
  static for i, `key` in 2..4
    expand Price(dst,word(Cost_`key`::r{i}))
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)"
        nested = "static for i in 0..2\n      "
        arms = (("", "i", (1, 7)),
                ("static if i == 1\n      ", "i", (7,)),
                ("static if i == 1\n      dst = dst\n    static else\n      ", "i", (1,)),
                (nested, "{i}", (1, 1, 7, 7)),
                (nested, "i", (1, 3, 5, 7)))
        for guard, rank, reached in arms:
            lib = source.replace("for i,", "for " + rank + ",").replace("expand Price", guard + "expand Price")
            api = request("api", path="lib.vive", source=lib)
            row = api["templates"]["Read"]["selections"][0]
            if guard:
                row = row["selections"][-1]
            prices = row["expansions"][0]["inputs"][1].get("constants", {})
            self.assertEqual(set(prices.values()), set(reached))
            for n in (1, 3, 5, 7):
                edit = lib.replace(f"={n}", "=9")
                result = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
                expected = sum(9 if value == n else value for value in reached)
                self.assertEqual(result["observation"]["result"], expected)
                after = request("api", path="lib.vive", source=edit)["fingerprint"]
                self.assertEqual(api["fingerprint"] != after, n in reached)

        shadow = source.replace("Read(place dst)", "Read(place dst, static delta=0)")
        shadow = shadow.replace("    expand Price", "    static i := {delta}\n    expand Price")
        pins = []
        for lib, total in ((shadow, 10), (shadow.replace("r1=3", "r1=9"), 16)):
            value = request("run", path="app.vive", source=app.replace("Read(dst)", "Read(dst,1)"),
                            files={"lib.vive": lib}, entry="run")
            self.assertEqual(value["observation"]["result"], total)
            pins.append(request("api", path="lib.vive", source=lib)["fingerprint"])
        self.assertNotEqual(*pins)

    def test_a_fixed_outer_selection_keeps_its_price_and_guard(self):
        source = """codes Cost_2 = r0=1
codes Cost_3 = r1=7
codes Private = N=4
pub fragment Read(place dst)
  dst = 0
  static for {i}, key in [2 3]
    static for i in 0..2
      static if {i} == 1
        dst +%= word(Cost_{key}::r{i}) +% word(Private::N)
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)"
        before = request("api", path="lib.vive", source=source)["fingerprint"]
        for n, total in ((1, 22), (7, 26), (4, 32)):
            edit = source.replace(f"={n}", "=9")
            result = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
            self.assertEqual(result["observation"]["result"], total)
            after = request("api", path="lib.vive", source=edit)["fingerprint"]
            self.assertEqual(before != after, n == 7)

        outer = source.replace("for {i}, key in [2 3]", "for i, key in 2..4")
        outer = outer.replace("for i in 0..2", "for {i} in [1]")
        outer = outer.replace("if {i} == 1", "if i == 0").replace("::r{i}", "::r0")
        edit = outer.replace("r0=1", "r0=9")
        result = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
        self.assertEqual(result["observation"]["result"], 13)
        before = request("api", path="lib.vive", source=outer)["fingerprint"]
        after = request("api", path="lib.vive", source=edit)["fingerprint"]
        self.assertNotEqual(before, after)

    def test_a_forwarded_interval_preserves_lower_endpoint_overrides(self):
        source = """codes Cost_1 = r0=3 r1=7
codes Cost_2 = r1=11
fragment Walk(place dst, syntax bounds)
  static for i, `v` in {bounds}
    static if i == 1
      dst = word(Cost_`v`::r{i})
pub fragment Read(place dst, syntax lo=1)
  dst = 0
  expand Walk(dst,{lo}..2)
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,0)"
        for default in ("1", "2"):
            lib = source.replace("lo=1", "lo=" + default)
            pin = request("api", path="lib.vive", source=lib)["fingerprint"]
            for price in (3, 7, 11):
                edit = lib.replace(f"={price}", "=23")
                value = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
                self.assertEqual(value["observation"]["result"], 23 if price == 7 else 7)
                after = request("api", path="lib.vive", source=edit)["fingerprint"]
                self.assertEqual(pin != after, price == 7)

    def test_a_private_interval_prices_only_its_reached_columns(self):
        library = """codes Rate_0 = N=3
codes Rate_1 = N=7
fragment Sum(place dst, syntax bounds)
  static for `key` in {bounds}
    dst +%= word(Rate_`key`::N)
pub fragment Read(place dst)
  dst = 0
  expand Sum(dst,0..1)
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)"
        for rows, n in (("0..1", 3), ("1..=1", 7), ("1..1", 0), ("[]", 0)):
            source = library.replace("0..1", rows)
            before = request("api", path="lib.vive", source=source)["fingerprint"]
            for value in (3, 7):
                edit = source.replace(f"N={value}", "N=11")
                result = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
                self.assertEqual(result["observation"]["result"], 11 if n == value else n)
                after = request("api", path="lib.vive", source=edit)["fingerprint"]
                self.assertEqual(before != after, n == value, rows)

    def test_replaceable_tuple_prices_both_the_default_and_supplied_members(self):
        library = """codes Fee_Blue = A=7
codes Fee_Green = B=11
codes Unused = B=13
pub fragment Read(place dst, syntax row=(Blue,A))
  static for (book,label) in [(Blue,A),{row}]
    dst = word(Fee_{book}::{label})
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst"
        quoted = library.replace("(book,", "(`book`,").replace("{book}", "`book`")
        for source in (library, quoted):
            before = request("api", path="lib.vive", source=source)["fingerprint"]
            for value, call in ((7, ")"), (11, ",(Green,B))"), (13, ",(Green,B))")):
                edit = source.replace(f"={value}", "=19")
                observed = request("run", path="app.vive", source=app + call, files={"lib.vive": edit}, entry="run")
                self.assertEqual(observed["observation"]["result"], 11 if value == 13 else 19)
                after = request("api", path="lib.vive", source=edit)["fingerprint"]
                self.assertEqual(before != after, value != 13)

    def test_forwarded_rows_can_enable_a_private_guard_and_name_a_code(self):
        library = """codes Fee_Green = At=7
codes Fee_Blue = At=5 Spare=6
fragment Take(place dst, static flag, syntax pairs)
  dst = 0
  static for %s in pairs
    static if flag == 1
      dst = word(Fee_{tag}::At)
pub fragment Read(place dst, syntax rows=%s)
  static for off in [0]
    expand Take(dst,off,%s)
"""
        for binder, default, rows, supplied in (
            ("(flag,tag)", "[(0,Green)]", "{rows}", "[(1,Blue)]"),
            ("(flag,tag)", "(0,Green)", "[(0,Green),{rows}]", "(1,Blue)"),
            ("flag,tag", "[Green]", "{rows}", "[Green,Blue]"),
        ):
            source = library % (binder, default, rows)
            app = f"import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,{supplied})"
            before = request("api", path="lib.vive", source=source)["templates"]
            for edit, expected in ((source.replace("At=5", "At=3"), 3), (source.replace("Spare=6", "Spare=4"), 5)):
                run = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
                self.assertEqual(run["observation"]["result"], expected)
                after = request("api", path="lib.vive", source=edit)["templates"]
                self.assertEqual(before != after, expected == 3)

    def test_forwarded_list_headers_only_reach_ordinals_the_caller_can_supply(self):
        source = """type Duo_A_A = u16
type Duo_B_B = u32
fragment Measure(place dst,syntax a,syntax b)
  dst = sizeof<Duo_{a}_{b}>()
fragment Size(place dst,syntax %s)
  dst = 0
  static for index,x y in %s
    static if index == %d
      %s
fragment Pass(place dst,syntax cells)
  expand Size(dst,{cells})
pub fragment Read(place dst,syntax rows=%s)
  static for n in [0]
    expand Pass(dst,%s)
"""
        for formal, header, index, default, rows, supplied, expected in (
            ("pairs", "pairs", 2, "[(A,A)]", "{rows}", "[(A,A),(A,A),(B,B)]", 8),
            ("pairs", "pairs", 2, "(A,A)", "[(A,A),{rows}]", "(B,B)", 0),
            ("pairs", "{pairs}", 1, "(A,A)", "[(A,A),{rows}]", "(B,B)", 8),
            ("`pairs`", "{`pairs`}", 2, "(A,A)", "[(A,A),{rows}]", "(B,B)", 0),
            ("`pairs`", "{pairs}", 2, "(A,A)", "[(A,A),{rows}]", "(B,B)", 0),
        ):
            for read in ("dst = sizeof<Duo_{x}_{y}>()", "expand Measure(dst,{x},{y})"):
                lib = source % (formal, header, index, read, default, rows)
                edit = lib.replace("u32", "u64")
                app = f"import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,{supplied})"
                run = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
                self.assertEqual(run["observation"]["result"], expected)
                before = request("api", path="lib.vive", source=lib)
                after = request("api", path="lib.vive", source=edit)
                self.assertEqual(before["fingerprint"] != after["fingerprint"], expected != 0)

    def test_a_list_override_can_reorder_layouts_in_a_default_table(self):
        source = """static table Defaults
  A
  B
type %s = u8[3]
type %s = u8[6]
fragment Take(place dst,syntax items)
  dst = 0
  static for leader in [Size]
    static for i,key in items
      static if i == 1
        dst = sizeof<%s>()
pub fragment Read(place dst,syntax rows=Defaults)
  static for n in [0]
    expand Take(dst,{rows})
"""
        for pattern, expected in (("Size_{key}", 9), ("{leader}_{key}", 9), ("{key}_Size", 11)):
            a, b = (pattern.format(leader="Size", key=k) for k in ("A", "B"))
            lib = source % (a, b, pattern)
            edit = lib.replace("u8[3]", "u8[9]")
            before = request("api", path="lib.vive", source=lib)
            after = request("api", path="lib.vive", source=edit)
            self.assertEqual(set(after["aliases"]), {a, b} if expected == 9 else {b})
            self.assertEqual(before["fingerprint"] != after["fingerprint"], expected == 9)
            app = f"import lib (Read)\ntype {a} = u8[11]\npub fn run() -> dst:word\n  expand Read(dst,[B,A])"
            run = request("run", path="app.vive", source=app, files={"lib.vive": edit}, entry="run")
            self.assertEqual(run["observation"]["result"], expected)

    def test_helper_defaults_follow_a_supplied_column_beside_a_quoted_cell(self):
        lib = """codes Fee_left = rows=3
bytefields Lane_left_rows 3 item:u8@0
table Cost_left_rows u16
  3
fragment Load(place dst,syntax name,price:word=word(name[0]))
  dst = price
fragment Pick(place dst,syntax k,syntax v,fee:word=word(Fee_{k}::{v}),size:word=Lane_{k}_{v}.extent)
  expand Load(dst,Cost_{k}_{v})
  dst +%= 100 *% fee +% 10 *% size
fragment Rows(place dst,syntax xs,static flag)
  static for (idle,spare) in {xs}
    static if flag == 1
      expand Pick(dst,idle,spare)
    static else
      dst = 0
pub fragment Bind(place dst,syntax rows,static state=0)
  static for rows in [right]
    expand Rows(dst,[({rows},`rows`)],state)
"""
        app = """import lib (Bind)
pub fn run() -> dst:word
  static for {`left`} in [left]
    expand Bind(dst,`left`,1)
"""

        def observe(source):
            run = request('run', path='app.vive', source=app, entry='run', files={'lib.vive': source})
            return run['observation']['result'], request('api', path='lib.vive', source=source)['fingerprint']

        value, approval = observe(lib)
        self.assertEqual(value, 333)
        self.assertEqual(observe(lib.replace('u16\n  3', 'u16\n  7')), (337, approval))
        for old, new, expected in (('rows=3', 'rows=7', 733), ('3 item:', '7 item:', 373),
                                   ('u16\n  3', 'f64\n  7', 337)):
            value, edited = observe(lib.replace(old, new))
            self.assertEqual(value, expected)
            self.assertNotEqual(approval, edited)

        dormant = lib.replace('],state)', '],0)')
        value, approval = observe(dormant)
        self.assertEqual(value, 0)
        self.assertEqual(observe(dormant.replace('u16\n  3', 'f64\n  7')), (0, approval))

    def test_a_later_whole_operand_can_supply_a_width(self):
        lib = """type Lane = u16
fragment Add(place dst,syntax part)
  dst +%= word(part)
pub fragment Choose(place dst)
  dst = 0
  static for value in [0,Lane.bit_width]
    expand Add(dst,value)
"""
        app = 'import lib (Choose)\npub fn run() -> dst:word\n  expand Choose(dst)'
        view = request('api', source=lib, path='lib.vive')
        edit = lib.replace('u16', 'u32')
        result = request('run', source=app, path='app.vive', files={'lib.vive': edit}, entry='run')
        self.assertEqual(result['observation']['result'], 32)
        self.assertNotEqual(request('api', source=edit, path='lib.vive'), view)

    def test_each_fixed_width_retains_its_import_spelling(self):
        helper = 'pub type A = u16\npub type B = u32\n'
        lib = """import helper (A as Lane_A_one, B as Lane_B_one)
codes Labels = one=1
fragment Add(place dst,n:word)
  dst = dst *% 100 +% n
fragment Read(place dst,syntax book)
  static for k in Labels
    ACTION
pub fragment Choose(place dst)
  dst = 0
  static for book in [B,A]
    expand Read(dst,book)
"""
        app = 'import lib (Choose)\npub fn run() -> dst:word\n  expand Choose(dst)'
        matched = [['Lane_B_one', 'helper.B'], ['Lane_A_one', 'helper.A']]
        for action in ('dst = dst *% 100 +% WIDTH', 'expand Add(dst,WIDTH)'):
            source = lib.replace('ACTION', action.replace('WIDTH', 'Lane_{book}_{k}.bit_width'))
            files = {'helper.vive': helper, 'lib.vive': source}
            run = request('run', source=app, path='app.vive', files=files, entry='run')
            self.assertEqual(run['observation']['result'], 3216)
            view = request('api', source=source, path='lib.vive', files={'helper.vive': helper})
            choose = view['templates']['Choose']
            self.assertEqual(choose['matchedImports'], matched)
            if action.startswith('dst'):
                calls = choose['expansions']
            else:
                reads = choose['selections'][0]['expansions']
                calls = [r['selections'][0]['expansions'][0] for r in reads]
            self.assertEqual([r['matchedImports'] for r in calls], [[name] for name in matched])

    def test_guarded_catalog_calls_keep_each_selected_layout(self):
        lib = """codes Labels = spare=1 paid=2
bytefields Lane_A_spare 1 id:u8@0
bytefields Lane_B_spare 1 id:u8@0
bytefields Lane_A_paid 2 id:u8@0
bytefields Lane_B_paid 3 id:u8@0
fragment Add(place dst,n:word)
  dst = 10 *% dst +% n
fragment Read(place dst,syntax book)
  static for index,k in Labels
    static pick := 1
    static if {index} == pick
      expand Add(dst,Lane_{book}_{k}.extent)
pub fragment Quote(place dst)
  dst = 0
  static for book in [A,B]
    expand Read(dst,book)
"""
        app = "import lib (Quote)\npub fn run() -> dst:word\n  expand Quote(dst)"
        report = request("api", source=lib, path="lib.vive")
        outer = report["templates"]["Quote"]["selections"][0]["expansions"]
        keys = [{name for call in row["selections"][0]["selections"][0]["expansions"]
                 for name in call["references"]} for row in outer]
        self.assertEqual(keys, [{"Lane_A_paid"}, {"Lane_B_paid"}])
        for old, new, expected in (("spare 1", "spare 6", 23), ("paid 2", "paid 5", 53)):
            edit = lib.replace(old, new)
            value = request("run", source=app, path="app.vive", entry="run", files={"lib.vive": edit})
            self.assertEqual(value["observation"]["result"], expected)
            self.assertEqual(request("api", source=edit, path="lib.vive") != report, expected != 23)

    def test_a_fixed_list_relay_keeps_the_selected_pair_and_supplier(self):
        helper = """bytefields Lane_A_X 1 id:u8@0
bytefields Lane_B_Y 5 id:u8@0
bytefields Lane_A_Y 2 id:u8@0
bytefields Lane_A_label 3 id:u8@0
fragment Add(place dst,n:word)
  dst = 10 *% dst +% n
fragment Rows(place dst,syntax book,syntax cells)
  static for v in cells
    expand Add(dst,Lane_{book}_{v}.extent)
pub fragment Pass(place dst,syntax book,syntax label,syntax cells=[label])
  expand Rows(dst,book,cells)
"""
        lib = """import helper (Pass)
bytefields Lane_A_X 1 id:u8@0
pub fragment Read(place dst)
  dst = 0
  static for (book,label) in [(A,X),(B,Y)]
    expand Pass(dst,book,label)
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)"

        def observe(owner, reader):
            files = {"helper.vive": reader}
            pin = request("api", source=owner, path="lib.vive", files=files)["fingerprint"]
            value = request("run", source=app, path="app.vive", entry="run",
                            files={**files, "lib.vive": owner})["observation"]["result"]
            return value, pin

        before = observe(lib, helper)
        self.assertEqual(before[0], 15)
        for width, expected in ((1, 95), (5, 19)):
            value, pin = observe(lib, helper.replace(f" {width} id:", " 9 id:"))
            self.assertEqual(value, expected)
            self.assertNotEqual(pin, before[1])
        inactive = helper.replace("A_Y 2", "A_Y 9").replace("A_label 3", "A_label 9")
        self.assertEqual(observe(lib.replace("A_X 1", "A_X 9"), inactive), before)

    def test_a_guarded_name_keeps_the_copy_of_a_supplied_column(self):
        lib = """type Pair_X_X = u16
type Pair_X_Y = u8
type Pair_Y_X = u8
type Pair_Y_Y = u32
fragment Read(place dst,syntax ty)
  dst = ty.bit_width
fragment Loop(place dst,syntax pairs,syntax item,syntax prior=item)
  static for (item,enabled) in pairs
    static if {enabled} == 1
      expand Read(dst,Pair_{item}_{prior})
pub fragment Choose(place dst,syntax pairs=[(X,1)])
  dst = 0
  expand Loop(dst,pairs,X)
"""
        app = "import lib (Choose)\npub fn run() -> dst:word\n  expand Choose(dst,[(Y,1)])"
        report = request("api", path="lib.vive", source=lib)
        self.assertEqual(set(report["aliases"]), {"Pair_X_X", "Pair_Y_Y"})
        changed = lib.replace("Y_Y = u32", "Y_Y = u64")
        for source, expected in ((lib, 32), (changed, 64)):
            observed = request("run", path="app.vive", source=app, files={"lib.vive": source},
                               entry="run")
            self.assertEqual(observed["observation"]["result"], expected)
        self.assertNotEqual(report["fingerprint"], request("api", path="lib.vive", source=changed)["fingerprint"])

    def test_an_unfilled_list_cell_keeps_its_later_supplier(self):
        lib = """import helper (Enter)
bytefields Old 4 tag:u8@0
pub fragment Choose(place dst,syntax offered)
  expand Enter(dst,Old,[{`offered`},{role}])
"""
        helper = """pub fragment Enter(place dst,syntax `T`,syntax items)
  static for {role} in [`T`]
    static for item in items
      dst = dst *% 16 +% {item}.extent
"""
        app = """import lib (Choose)
bytefields Fresh 10 tag:u8@0
pub fn run() -> dst:word
  dst = 0
  static for `offered` in [Fresh]
    expand Choose(dst,offered)
"""
        pins = []
        for source, expected in ((lib, 164), (lib.replace("Old 4", "Old 7"), 167)):
            files = {"helper.vive": helper}
            pins.append(request("api", source=source, path="lib.vive", files=files)["fingerprint"])
            value = request("run", source=app, path="app.vive", entry="run",
                            files={**files, "lib.vive": source})
            self.assertEqual(value["observation"]["result"], expected)
        self.assertNotEqual(*pins)

    def test_open_typed_prices_follow_quoted_inputs_and_list_overrides(self):
        declarations = """codes Book_key = Left=7 Blue=11
codes Book_Blue = Left=13 Blue=17
codes Unused = Left=19
fragment Price(place dst, n:word)
  dst = n
"""
        direct = """pub fragment Read(place dst, syntax `key`=Blue)
  expand Price(dst,word(Book_`key`::Left))
"""
        helper = """fragment Rows(place dst, syntax pairs)
  static for (book,label) in {pairs}
    expand Price(dst,word(Book_{book}::{label}))
"""
        supplied = helper + """pub fragment Read(place dst, syntax `key`=Blue)
  static for key in [key]
    static for `key` in [Blue]
      expand Rows(dst,[({key},{`key`})])
"""
        row = helper + """pub fragment Read(place dst, syntax pair=(Blue,Left))
  expand Rows(dst,[{pair}])
"""
        default = """pub fragment Read(place dst, syntax items=[Blue])
  static for book in items
    expand Price(dst,word(Book_{book}::Left))
"""

        def fees(node):
            for arg in node.get("inputs", []):
                if arg["mode"] == "value":
                    yield from arg.get("constants", {}).values()
            for child in node.get("expansions", []) + node.get("selections", []):
                yield from fees(child)

        app = "import lib (Read)\npub fn run() -> dst:word\n"
        ambient = "  static for {`key`} in [Left]\n    expand Read(dst,`key`)"
        calls = ((default, "  expand Read(dst,[key])"),
                 (direct, "  expand Read(dst,key)"),
                 (row, "  expand Read(dst,(key,Left))"),
                 (supplied, ambient),
                 (supplied.replace("=Blue", ""), ambient))
        for body, call in calls:
            source = declarations + body
            api = request("api", path="lib.vive", source=source)
            self.assertIn(7, list(fees(api["templates"]["Read"])), call)
            before = api["fingerprint"]
            for fee, expected in ((7, 23), (19, 7)):
                edit = source.replace(f"Left={fee}", "Left=23")
                result = request("run", path="app.vive", source=app + call, files={"lib.vive": edit}, entry="run")
                self.assertEqual(result["observation"]["result"], expected)
                after = request("api", path="lib.vive", source=edit)["fingerprint"]
                self.assertEqual(before != after, expected == 23)

        keyword = helper.replace("syntax pairs", "syntax command, syntax pairs")
        keyword = keyword.replace(" in {pairs}", " {command} {pairs}")
        library = declarations.replace("Blue=17", "Blue=17 key=3") + keyword + """pub fragment Read(place dst, syntax {key}=Left, syntax op=in)
  static for key in [Blue]
    expand Rows(dst,{op},[(key,`key`)])
"""
        client = app + "  static for {`key`} in [key]\n    expand Read(dst,key)"
        for source, expected in ((library, 17), (library.replace("=17", "=23"), 23)):
            result = request("run", path="app.vive", source=client, files={"lib.vive": source}, entry="run")
            self.assertEqual(result["observation"]["result"], expected)
            api = request("api", path="lib.vive", source=source)
            self.assertIn(expected, list(fees(api["templates"]["Read"])))

    def test_a_typed_operand_keeps_the_supplied_column(self):
        lib = """codes Fee = first=2 third=4
type Lane_first = u16
type Lane_third = u32
fragment Read(place dst,fee:word,width:word)
  dst = fee +% width
fragment Rows(place dst,syntax cells,syntax first=third)
  static for key in {cells}
    expand Read(dst,word(Fee::{key}),sizeof<Lane_{key}>())
pub fragment Quote(place dst)
  expand Rows(dst,[first])
"""
        app = "import lib (Quote)\npub fn run() -> dst:word\n  expand Quote(dst)"

        def pin(text):
            return request("api", path="lib.vive", source=text)["fingerprint"]

        named = "codes Keys = first=1\n" + lib.replace("[first]", "Keys")
        guarded = named.replace("Keys = first=1", "Keys = first=1 third=2").replace(
            "for key in {cells}\n    expand",
            "for i,key in {cells}\n    static if {i} == 0\n      expand",
        )
        for source in (lib, named, named.replace("in {cells}", "in Keys"), guarded):
            value = request("run", path="app.vive", source=app, entry="run", files={"lib.vive": source})
            self.assertEqual(value["observation"]["result"], 4)
            approval = pin(source)
            self.assertNotEqual(approval, pin(source.replace("first=2", "first=9")))
            self.assertNotEqual(approval, pin(source.replace("u16", "u64")))
            self.assertEqual(approval, pin(source.replace("u32", "u64")))

    def test_width_uses_both_bindings_of_a_supplied_pair(self):
        lib = """type Lane_left_rows = u16
type Lane_rows_left = u32
fragment Read(place dst,width:word)
  dst = width
fragment Rows(place dst,syntax xs)
  static for (a,b) in {xs}
    expand Read(dst,sizeof<Lane_{a}_{b}>())
pub fragment Bind(place dst,syntax rows=left)
  static for rows in [right]
    expand Rows(dst,[({rows},`rows`)])
"""
        app = """import lib (Bind)
pub fn run() -> dst:word
  static for {`left`} in [left]
    expand Bind(dst,`left`)
"""
        nested = lib.replace("  static for rows in [right]\n    expand",
                             "  static for `rows` in [rows]\n    static for rows in [right]\n      expand")

        def approval(source, client, width):
            value = request("run", path="app.vive", source=client, entry="run", files={"lib.vive": source})
            self.assertEqual(value["observation"]["result"], width)
            return request("api", path="lib.vive", source=source)["fingerprint"]

        self.assertNotEqual(approval(lib, app, 2), approval(lib.replace("u16", "u64"), app, 8))
        app = app.replace("[left]", "[rows]")
        self.assertNotEqual(approval(nested, app, 4), approval(nested.replace("u32", "u64"), app, 8))

        guarded = """type Lane_left_right = u16
type Lane_rows_right = u32
fragment Read(place dst,width:word)
  dst = width
fragment Rows(place dst,syntax xs,static active)
  static for (a,b) in {xs}
    static bit := active
    static if bit == 1
      expand Read(dst,sizeof<Lane_{a}_{b}>())
pub fragment Bind(place dst,syntax rows=left,static flag=0)
  dst = 0
  static for {rows} in [rows]
    static for {`rows`} in [right]
      expand Rows(dst,[(`rows`,{`rows`})],flag)
"""
        client = """import lib (Bind)
pub fn run() -> dst:word
  static for `rows` in [left]
    expand Bind(dst,(`rows`),1)
"""
        self.assertNotEqual(approval(guarded, client, 2), approval(guarded.replace("u16", "u64"), client, 8))
        skipped = guarded.replace("],flag)", "],0)")
        self.assertEqual(approval(skipped, client, 0), approval(skipped.replace("u16", "u64"), client, 0))

    def test_a_pair_keeps_the_column_names_chosen_by_the_caller(self):
        rows = """codes Fee_left = left=1 right=2 y=5
codes Fee_right = left=3 right=4
fragment Give(place dst,syntax side,syntax key,n:word=word(Fee_{side}::{key}))
  dst = n
fragment Rows(place dst,syntax xs)
  static for (a,b) in {xs}
    expand Give(dst,a,b)
"""
        same = """pub fragment Read(place dst,syntax {`left`}=unused)
  static for {left} in [left]
    static for {`left`} in [right]
      expand Rows(dst,[(left,`left`)])
"""
        independent = """pub fragment Read(place dst,syntax {x}=left,syntax {y}=right)
  static for {x} in [left]
    static for {y} in [right]
      expand Rows(dst,[({x},`y`)])
"""
        rebound = """pub fragment Read(place dst,syntax alias=left)
  static for alias in [right]
    static for rows in [left]
      expand Rows(dst,[(rows,`rows`)])
"""
        for heading, args, fee in ((same, '', 1), (same, ',left', 4), (independent, ',x,`y`', 2),
                                   (rebound, ',rows', 1)):
            lib = rows + heading
            app = f'import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst{args})'
            value = request('run', path='app.vive', source=app, files={'lib.vive': lib}, entry='run')
            self.assertEqual(value['observation']['result'], fee)
            changed = lib.replace(f'={fee}', '=9')
            self.assertNotEqual(request('api', path='lib.vive', source=lib)['fingerprint'],
                                request('api', path='lib.vive', source=changed)['fingerprint'])

    def test_a_fixed_quote_keeps_its_member_beside_a_protected_column(self):
        template = """codes Fee = left=8 right=16 Pref_K=32
fragment Give(place dst,syntax field,n:word=word(Fee::%s{field}))
  dst = n
fragment Relay(place dst,syntax K=`K`)
  static for {K} in [left]
    expand Give(dst,%s)
pub fragment Read(place dst)
%s
"""
        app = 'import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst)'

        def pin(text):
            return request('api', path='lib.vive', source=text)['fingerprint']

        prior = '  static for K in [right]\n    expand Relay(dst,`K`)'
        for prefix, operand, call, active, unused in [
            ('', 'K', prior, 16, 8),
            ('', '{K}', prior, 8, 16),
            ('Pref_', 'K', '  expand Relay(dst)', 32, 8)
        ]:
            lib = template % (prefix, operand, call)
            changed = lib.replace(f'={active}', '=71')
            run = request('run', path='app.vive', source=app, files={'lib.vive': changed}, entry='run')
            self.assertEqual(run['observation']['result'], 71)
            original = pin(lib)
            self.assertNotEqual(pin(changed), original)
            self.assertEqual(pin(lib.replace(f'={unused}', '=71')), original)

    def test_a_quoted_input_selects_the_same_member_and_suffix(self):
        source = """codes Tag = i=5 j=6
codes Book_i = Price=5
codes Book_j = Price=6
fragment Read(place dst, syntax key, n:word=word(Tag::{key}))
  dst = n *% 10 +% word(Book_{key}::Price)
fragment Select(place dst)
  static for col in [i]
    static for {col} in [j]
      expand Read(dst,`col`)
pub fn run() -> dst:word
  expand Select(dst)
"""
        for spelling, result in [("col", 66), ("`col`", 55)]:
            text = source.replace("for col", "for " + spelling)
            run = request("run", path="main.vive", source=text, entry="run")
            self.assertEqual(run["observation"]["result"], result)

    def test_three_imported_layouts_with_one_spelling_keep_their_edit_widths(self):
        app = """import mid (Store)
type Cell = bytes<u64be>
pub fn editCell(edit src:mutbytes):word
  expand Store(src,Cell)
  return 0
"""
        mid = """import last (Write)
type Cell = bytes<u32be>
pub fragment Store(place src,syntax key,syntax live=key,syntax saved={key})
  static expand key in [Cell]
    expand Write(src,{live},{saved})
"""
        last = """type Cell = bytes<u16le>
pub fragment Write(place src,syntax first,syntax second,syntax third={first})
  static expand third in [Cell]
    src.{first}[@0] = 513
    src.{second}[@8] = 513
    src.{third}[@16] = 513
"""
        run = request("run", path="app.vive", source=app, files={"mid.vive": mid, "last.vive": last},
                      entry="editCell", inputs=["hex:" + "aa" * 24])
        expected = bytes.fromhex("00000201aaaaaaaa 0000000000000201 0102aaaaaaaaaaaa")
        self.assertEqual(bytes(run["observation"]["mutableBytes"][0]), expected)

    def test_relay_selects_only_its_explicit_column(self):
        source = """type Small = u16
type Large = u64
fragment Width(place dst, syntax ty)
  dst = {ty}.bit_width
fragment Last(place dst, syntax item)
  static for {item} in [u32]
    expand Width(dst,LAST)
fragment Relay(place dst, syntax key)
  static for {key} in [u8]
    expand Last(dst,MIDDLE)
fragment Supply(place dst, syntax name=Small)
  expand Relay(dst,{name})
pub fn run() -> dst:word
  expand Supply(dstINPUT)
"""
        for arg, original in (("", 16), (",Large", 64)):
            for mid, width in (("key", original), ("{key}", 8)):
                for last, expected in (("item", width), ("{item}", 32)):
                    text = source.replace("INPUT", arg).replace("MIDDLE", mid).replace("LAST", last)
                    run = request("run", path="main.vive", source=text, entry="run")
                    self.assertEqual(run["observation"]["result"], expected)
            literal = "{Small}" if not arg else "{Large}"
            for actual in ("name", "{name}"):
                text = source.replace("INPUT", arg).replace("for {key}", "for " + literal)
                text = text.replace("{name}", actual).replace("MIDDLE", "{key}").replace("LAST", "item")
                run = request("run", path="main.vive", source=text, entry="run")
                self.assertEqual(run["observation"]["result"], original)

    def test_composed_widths_keep_each_pair_and_supplier(self):
        source = """import issuer (Enter)
type Lane_Book = u32
type Lane_Extra = u64
pub fragment Read(place dst)
  expand Enter(dst,Lane)
"""
        files = {"issuer.vive": """type Lane_Book = u8
type Lane_Extra = u16
type Edge_Book = u8
type Edge_Extra = u16
fragment Add(place dst,syntax list)
  static for (stem,part) in list
    static for key in [stem,Edge]
      dst +%= {key}_{part}.bit_width
pub fragment Enter(place dst,syntax item)
  dst = 0
  expand Add(dst,[(item,Book),(Lane,Extra)])
"""}
        api = request("api", path="user.vive", source=source, files=files)
        self.assertEqual(set(api["aliases"]), {"Lane_Book", "issuer.Lane_Extra", "issuer.Edge_Book", "issuer.Edge_Extra"})
        client = "import user (Read)\npub fn run() -> dst:word\n  expand Read(dst)"
        run = request("run", path="main.vive", source=client, files={**files, "user.vive": source}, entry="run")
        self.assertEqual(run["observation"]["result"], 72)

    def test_composed_widths_keep_the_supplier_of_the_first_part(self):
        source = """import issuer (Store)
type Lane_Width = u8
type Lane_Size = u32
type Width_Lane = u64
pub fragment Edit(place data)
  expand Store(data,[Lane])
"""
        files = {"issuer.vive": """type Lane_Width = u32
type Width_Lane = u16
type Local_Lane = u64
type Bits_Lane = u16
record State bit_width:word derive copy forget
pub fragment Store(place data,syntax fields,syntax suffix=Size)
  static for f in fields
    data.u16le[0] = {f}_Width.bit_width
    data.u16le[1] = Width_{f}.bit_width
    Local_{f} := State(3)
    data.u16le[2] = Local_{f}.bit_width
    static for `f` in [Bits]
      data.u16le[3] = {`f`}_{f}.bit_width
    static for role in [{f}_{suffix}]
      data.u16le[4] = sizeof<{role}>()
"""}
        api = request("api", source=source, path="user.vive", files=files)
        self.assertEqual(set(api["aliases"]), {"Lane_Width", "Lane_Size", "issuer.Width_Lane", "issuer.Bits_Lane"})
        client = "import user (Edit)\npub fn main(edit data:mutbytes):word\n  expand Edit(data)\n  return 0"
        run = request("run", source=client, path="main.vive", files={**files, "user.vive": source},
                      entry="main", inputs=["hex:" + "aa" * 10])
        self.assertEqual(run["observation"]["mutableBytes"], [[8, 0, 16, 0, 3, 0, 16, 0, 4, 0]])

    def test_default_components_reach_a_caller_through_singleton_columns(self):
        issuer = """bytefields Cover_Page 7 tag:u8@0
bytefields Cover_Fold 5 tag:u8@0
bytefields pre_post 9 tag:u8@0
codes Fee_Page = Amount=11
fragment Send(place dst,syntax W,syntax field,syntax cost)
  expand W(dst,field,cost)
pub fragment Offer(place dst,syntax F,syntax post=Page,syntax pre=Cover)
  static for title in [pre]
    static for (part,price) in [(post,`Fee`)]
      expand Send(dst,F,{title}_{part},{price}_Page)
"""
        client = """import issuer (Offer)
fragment Read(place dst,syntax layout,syntax fee)
  dst = {layout}.extent +% word({fee}::Amount)
pub fn run() -> dst:word
  expand Offer(dst,Read,Fold)
"""
        api = request("api", path="issuer.vive", source=issuer)
        self.assertEqual({t["name"] for t in api["byteLayouts"]}, {"Cover_Page", "Cover_Fold"})
        changed = request("api", path="issuer.vive", source=issuer.replace("Amount=11", "Amount=12"))
        self.assertNotEqual(api["templates"]["Offer"], changed["templates"]["Offer"])
        run = request("run", path="main.vive", source=client, files={"issuer.vive": issuer}, entry="run")
        self.assertEqual(run["observation"]["result"], 16)

    def test_saved_cells_keep_independent_overrides_across_a_shadowing_row(self):
        issuer = """bytefields Book_A_A 4 tag:u8@0
bytefields Book_B_A 5 tag:u8@0
bytefields Book_A_B 6 tag:u8@0
bytefields Edge_A_B 7 tag:u8@0
fragment Send(place dst,syntax W,syntax key)
  expand W(dst,key)
pub fragment Give(place dst,syntax F,syntax part=A,syntax part_=A,syntax root=Book,syntax items=[(root,part)])
  static for {part} in [Edge]
    static for (title,leaf) in items
      expand Send(dst,F,{title}_{leaf}_{part_})
"""
        client = """import issuer (Give)
bytefields Book_B_A 8 tag:u8@0
fragment Read(place dst,syntax label)
  dst = {label}.extent
pub fn probe() -> dst:word
  first := word(0)
  expand Give(first,Read,B)
  expand Give(dst,Read,A,B)
  dst = first *% 10 +% dst
"""
        api = request("api", path="issuer.vive", source=issuer)
        self.assertEqual({t["name"] for t in api["byteLayouts"]}, {"Book_A_A", "Book_B_A", "Book_A_B"})
        run = request("run", path="app.vive", source=client, files={"issuer.vive": issuer}, entry="probe")
        self.assertEqual(run["observation"]["result"], 56)

    def test_offered_names_distinguish_marked_inputs_and_columns(self):
        source = """signature: Rank_Page:u16 Rank_Edge:u8
fn Tally_Page(x:word=6):word
  return x
pub fragment Rank(place dst,syntax F,syntax {part}=Page)
  static for part in [Edge]
    expand F(dst,Rank_{part})
pub fragment Tally(place dst,syntax F,syntax part=Page)
  static for {part} in [Unused]
    static for suffix in [part]
      expand F(dst,Tally_{suffix})
"""
        view = request("api", path="issuer.vive", source=source)["templates"]
        self.assertEqual(view["Rank"]["roles"]["named"]["Rank_Page"]["type"], "u16")
        worker, = view["Tally"]["offeredWorkers"]
        self.assertEqual((worker["name"], worker["parameters"][0]["default"]), ("Tally_Page", "6"))

    def test_a_saved_operand_reports_the_public_inputs(self):
        source = """fragment Final(place dst,syntax W,syntax key)
  expand W(dst,key)
fragment Send(place dst,syntax W,syntax key)
  expand Final(dst,W,key)
fragment Select(place dst,syntax F,syntax stem,syntax tail,syntax parts=[(stem,tail)])
  static for (p,q) in parts
    expand Send(dst,F,{p}_{q})
pub fragment Give(place dst,syntax F,syntax root=Book,syntax leaf=Page)
  expand Select(dst,F,root,leaf)
"""
        view = request("api", source=source, path="issuer.vive")["templates"]["Give"]
        calls = view["expansions"][0]["selections"][0]["expansions"]
        saved, = [call for call in calls if call["inputs"][2].get("source") == "{p}_{q}"]
        forwarded = saved["expansions"][0]["inputs"][2]
        self.assertEqual(saved["inputs"][2]["argument"], "{root}_{leaf}")
        self.assertEqual((forwarded["source"], forwarded["argument"]), ("key", "{root}_{leaf}"))

    def test_review_keeps_a_literal_table_cell_with_its_supplier(self):
        table = """bytefields Page 8 tag:u8@0
bytefields Edge 9 tag:u8@0
static table Keys
  Page
"""
        helper = table.replace("Page 8", "Page 6") + """pub fragment Send(place dst,syntax F,syntax Page,syntax items=Keys)
  static for key in items
    expand F(dst,key)
"""
        for supplied, expected in ((",Keys", ("Page", 8)), ("", ("helper.Page", 6))):
            issuer = "import helper (Send)\n" + table + f"""pub fragment Give(place dst,syntax F)
  expand Send(dst,F,Edge{supplied})
"""
            view = request("api", path="issuer.vive", source=issuer, files={"helper.vive": helper})
            layout, = view["byteLayouts"]
            self.assertEqual((layout["name"], layout["sizeBytes"]), expected)

    def test_a_caller_selected_helper_receives_completed_quoted_names(self):
        issuer = """bytefields Cover_Page 7 tag:u8@0
bytefields Edge_Page 8 tag:u8@0
fn Tally_Page(x:word=2):word
  return x
signature: Weight_Page:u8
pub fragment Give(place dst,syntax F,syntax part=Page)
  static for suffix in [part]
    static for (title,score,key,tag) in [(`Cover`,`Tally`,`Weight`,suffix)]
      static for (layout,worker,param) in [({title}_{tag},{score}_{tag},{key}_{tag})]
        expand F(dst,layout,worker,param)
"""
        client = """import issuer (Give)
bytefields Cover_Page 9 tag:u8@0
fragment Size(place dst,syntax layout,syntax score,syntax key)
  step := fn({key}):word => word({key} -% 1)
  dst = step(0)? +% {layout}.extent +% {score}()
pub fn run() -> dst:word
  expand Give(dst,Size)
"""
        api = request("api", path="issuer.vive", source=issuer)
        self.assertEqual([layout["name"] for layout in api["byteLayouts"]], ["Cover_Page"])
        give = api["templates"]["Give"]
        self.assertEqual(give["roles"]["named"]["Weight_Page"]["type"], "u8")
        worker, = give["offeredWorkers"]
        self.assertEqual((worker["name"], worker["parameters"][0]["default"]), ("Tally_Page", "2"))
        run = request("run", path="main.vive", source=client, files={"issuer.vive": issuer}, entry="run")
        self.assertEqual(run["observation"]["result"], 264)

    def test_review_keeps_a_quoted_part_in_one_forwarded_cell(self):
        user = """import issuer (Store)
pub fragment Edit(place data)
  expand Store(data,[{Slot}_left])
"""
        issuer = """type A_left = TYPE
fragment Write(place data,syntax fields)
  static for f in fields
    WRITE
pub fragment Store(place data,syntax fields)
  static for {Slot} in [`A`]
    expand Write(..)
"""
        for ty, write in [("bytes<u16le>", "data.{f}[0] = 16"), ("u16", "data.u16le[0] = {f}.bit_width")]:
            files = {"issuer.vive": issuer.replace("TYPE", ty).replace("WRITE", write)}
            api = request("api", source=user, path="user.vive", files=files)
            self.assertIn("issuer.A_left", api["aliases"])

    def test_byte_layout_review_keeps_both_suppliers_of_a_leading_slot(self):
        user = """import issuer (Store)
type A_left = bytes<u16le>
type A_right = bytes<u32be>
pub fragment Set(place data,syntax side=left)
  expand Store(data,NAME,A)
"""
        issuer = """type A_left = bytes<u32le>
type A_right = bytes<u16be>
type B_left = bytes<u32be>
pub fragment Store(place data,syntax name,syntax other)
  static for ({Slot},pos) in [(A,0),(other,4)]
    WRITE
"""
        for name, write in [
            ("{Slot}_{side}", "data.{name}[pos] = 513"),
            ("[{Slot}_{side}]", "static for field in name\n      data.{field}[pos] = 513"),
        ]:
            api = request("api", source=user.replace("NAME", name), path="user.vive",
                          files={"issuer.vive": issuer.replace("WRITE", write)})
            self.assertEqual(set(api["aliases"]), {"A_left", "A_right",
                                                   "issuer.A_left", "issuer.A_right"})

    def test_same_spelling_keeps_the_selected_layout_of_a_live_alias(self):
        app = """import lib (Store)
type Cell = bytes<u64be>
pub fn editCell(edit src:mutbytes):word
  expand Store(src,Cell)
  return 0
"""
        library = """type Cell = bytes<u16le>
pub fragment Store(place src,syntax key,syntax live=key)
  static expand key in [Cell]
    static for {Cell} in [u32be]
      src.{live}[@0] = 513
"""
        picked = app.replace("expand Store(src,Cell)", "static for {name} in [Cell]\n    expand Store(src,{name})")
        for source, selector in ((app, "{live}"), (picked, "{key}")):
            for binder in ("{Cell}", "{other}"):
                body = library.replace("{Cell}", binder).replace("{live}", selector)
                run = request("run", path="app.vive", source=source, files={"lib.vive": body},
                              entry="editCell", inputs=["hex:2233445566778899"])
                self.assertEqual(run["observation"]["mutableBytes"], [[1, 2, 68, 85, 102, 119, 136, 153]])

    def test_a_column_named_for_its_value_keeps_independent_edits(self):
        source = """fragment Write(place x,syntax col,syntax peer)
  static expand col in [x]
    peer[0] = col[0] +% 1
pub fn run(left:bytes,edit right:mutbytes)
  static for right in [right]
    expand Write(left,{right},{right})
"""
        args = ["hex:11", "hex:44"]
        run = request("run", path="main.vive", source=source, entry="run", inputs=args)
        self.assertEqual(run["observation"]["mutableBytes"], [[18]])
        other = source.replace("left:bytes,edit right:mutbytes", "edit left:mutbytes,right:bytes")
        with self.assertRaisesRegex(Diagnostic, "'right': expected mutbytes"):
            request("run", path="main.vive", source=other, entry="run", inputs=args)

    def test_a_quoted_actual_keeps_bare_and_protected_edit_slots_distinct(self):
        source = """fragment Update(place x, place y, syntax key)
  static expand key in [x]
    static expand {key} in [y]
      key[0] = key[0] +% {key}[0]
pub fn run(edit left:mutbytes,middle:bytes,right:bytes)
  static for `T` in [right]
    expand Update(left,middle,{`T`})
"""
        args = ["hex:11", "hex:22", "hex:44"]
        run = request("run", path="main.vive", source=source, entry="run", inputs=args)
        self.assertEqual(run["observation"]["mutableBytes"], [[51]])
        other = source.replace("edit left:mutbytes,middle:bytes", "left:bytes,edit middle:mutbytes")
        with self.assertRaisesRegex(Diagnostic, "'left': expected mutbytes"):
            request("run", path="main.vive", source=other, entry="run", inputs=args)

    def test_an_unmarked_peer_keeps_its_own_write_access(self):
        source = """fragment Update(place x, syntax own, syntax peer)
  static expand own in [x]
    peer[0] = own[0] +% own[0]
pub fn run(left:bytes, edit right:mutbytes)
"""
        inputs = ["hex:11", "hex:44"]
        for call in ("  expand Update(left,right,right)",
                     "  static for `own` in [right]\n    expand Update(left,`own`,{own})",
                     "  static for `right` in [right]\n    expand Update(left,`right`,{right})"):
            program = source + call
            run = request("run", path="main.vive", source=program, entry="run", inputs=inputs)
            self.assertEqual(run["observation"]["mutableBytes"], [[34]])
            denied = program.replace("left:bytes, edit right:mutbytes", "edit left:mutbytes, right:bytes")
            with self.assertRaisesRegex(Diagnostic, "'right': expected mutbytes"):
                request("run", path="main.vive", source=denied, entry="run", inputs=inputs)

    def test_two_rebound_inputs_keep_their_own_places_beside_a_quoted_peer(self):
        source = """fragment Sum(syntax dst,syntax a,syntax b)
  dst[0] = a[0] +% b[0]
fragment Work(place left,place middle,syntax one,syntax two,syntax peer)
  static for one in [left]
    static for two in [middle]
      expand Sum(two,one,peer)
pub fn run(left:bytes, edit middle:mutbytes, right:bytes)
  static for `T` in [right]
    expand Work(left,middle,`T`,`T`,`T`)
"""
        inputs = ["hex:11", "hex:22", "hex:44"]
        run = request("run", path="main.vive", source=source, entry="run", inputs=inputs)
        self.assertEqual(run["observation"]["mutableBytes"], [[85]])
        denied = source.replace("edit middle:mutbytes, right:bytes", "middle:bytes, edit right:mutbytes")
        with self.assertRaisesRegex(Diagnostic, "'middle': expected mutbytes"):
            request("run", path="main.vive", source=denied, entry="run", inputs=inputs)

    def test_equal_layout_inputs_keep_distinct_write_targets(self):
        app = """import lib (Store)
type Cell = bytes<u16le>
pub fn editPair(edit src:mutbytes):word
  expand Store(src,Cell,Cell)
  return 0
"""
        library = """type Cell = bytes<u24be>
pub fragment Store(place src,syntax first,syntax second)
  static for {second} in [Cell]
    src.{first}[@0] = 42
    src.{second}[@2] = 43
"""
        protected = library.replace("syntax first,syntax second", "syntax {first},syntax {second}")
        bare = library.replace("for {second}", "for second")
        for body in (library, protected, bare):
            run = request("run", path="app.vive", source=app, files={"lib.vive": body},
                          entry="editPair", inputs=["hex:0102030405"])
            self.assertEqual(run["observation"]["mutableBytes"], [[42, 0, 0, 0, 43]])
        quoted = app.replace("expand Store(src,Cell,Cell)",
                             "static for `K` in [Cell]\n    expand Store(src,`K`,`K`)")
        default = bare.replace("first", "`first`").replace("second", "`second`")
        default = default.replace("syntax `second`)", "syntax `second`={`first`})")
        for source, body in ((quoted, bare), (app.replace("Cell,Cell", "Cell"), default)):
            run = request("run", path="app.vive", source=source, files={"lib.vive": body},
                          entry="editPair", inputs=["hex:01020304"])
            self.assertEqual(run["observation"]["status"], "err")
            self.assertEqual(run["observation"]["mutableBytes"], [[42, 0, 3, 4]])

    def test_joined_column_keeps_its_choice_beside_a_supplied_name(self):
        source = """codes Tag = i=5 j=6 k=7
codes Book_i = Price=5
codes Book_j = Price=6
codes Book_k = Price=7
fragment Read(place dst, syntax {key})
  dst = word(Tag::{key}) *% 10 +% word(Book_{key}::Price)
fragment Make(place dst, syntax {label})
  static for `col` in [i]
    static for {label} in [j]
      static for {`col`} in [k]
        expand Read(dst,{`col`})
pub fn run() -> dst:word
  expand Make(dst,`col`)
"""
        copy = source.replace("`col`", "col").replace("syntax {label}", "syntax label,syntax echo=label")
        copy = copy.replace("for {label}", "for label").replace("for {col}", "for echo")
        for text, expected in ((source, 77), (source.replace("{label}", "{col}"), 77),
                               (copy, 55), (copy.replace("{col}", "{echo}"), 77)):
            run = request("run", path="main.vive", source=text, entry="run")
            self.assertEqual(run["observation"]["result"], expected)

    def test_syntax_interpolation_keeps_the_column_supplied_by_each_caller(self):
        lib = """type T = u32
pub fragment Read(place dst, syntax key, n:word=word({key}.bit_width))
  guard n == word({key}.bit_width)
  dst = dst *% 100 +% n
pub fragment Probe(place dst)
  static for `T` in [u8]
    static for {T} in [u16]
      expand Read(dst,T)
      expand Read(dst,{T})
  static for T in [u8]
    expand Read(dst,`T`)
"""
        app = """import lib (Read, Probe)
type T = u64
pub fn run():word
  dst := word(0)
  expand Probe(dst)
  static for `T` in [u8]
    static for {T} in [u16]
      expand Read(dst,T)
      expand Read(dst,{T})
  return dst
"""
        for parameter in ("key", "`key`"):
            read = lib.replace("syntax key", "syntax " + parameter)
            run = request("run", path="app.vive", source=app, files={"lib.vive": read}, entry="run")
            self.assertEqual(run["observation"]["result"], 32_16_32_64_16)

    def test_a_supplied_protected_name_keeps_its_field_and_both_defaults(self):
        lib = """codes item_Cost = Fee=12
type item_Lane = u16
fragment Store(place dst,syntax key,x:word=word({key}_Cost::Fee),y:word={key}_Lane.bit_width)
  dst.{key} = x *% 100 +% y
pub fragment Select(place dst,syntax rows,syntax {`item`}=item)
  static for {item} in rows
    static for `item` in [Fresh]
      expand Store(dst,OPERAND)
"""
        app = """import lib (Select)
codes Old_Cost = Fee=21
type Old_Lane = u64
record Pair item:word Old:word derive copy forget
pub fn run():word
  dst := Pair(0,0)
  expand Select(dst,[Old])
  return dst.item +% dst.Old *% 10000
"""
        for operand, expected in [("{`item`}", 1216), ("{item}", 2164 * 10000)]:
            files = {"lib.vive": lib.replace("OPERAND", operand)}
            result = request("run", path="app.vive", source=app, files=files, entry="run")
            self.assertEqual(result["observation"]["result"], expected)

    def test_a_repeated_quoted_column_keeps_its_form_in_the_inner_scope(self):
        source = """type Cell = bytes<u16le>
type Middle = bytes<u24be>
type Wide = bytes<u32be>
fragment Store(place data,syntax ty)
  data.{ty}[@0] = 513
fragment Relay(place data,syntax `kind`=Cell)
  static for `kind` in [Middle]
    static for `kind` in [Wide]
      expand Store(data,ARG)
pub fn editCell(edit data:mutbytes):word
  expand Relay(data)
  return 0
"""
        for arg, expected in [("{kind}", [1, 2, 68, 85]), ("{`kind`}", [0, 0, 2, 1])]:
            run = request("run", path="main.vive", source=source.replace("ARG", arg),
                          entry="editCell", inputs=["hex:22334455"])
            self.assertEqual(run["observation"]["mutableBytes"], [expected])

    def test_a_supplied_quote_and_its_protected_column_edit_separate_layouts(self):
        app = """import lib (Store)
type Cell = bytes<u16le>
pub fragment Edit(place dst)
  expand Store(dst,`Cell`)
pub fn editCell(edit src:mutbytes):word
  expand Store(src,`Cell`)
  return 0
"""
        library = """type Cell = bytes<u24be>
type Other = bytes<u32be>
fragment Apply(place src,syntax FORMAL)
  src.{ty}[@0] = 513
pub fragment Store(place src,syntax `kind`=Cell)
  static for {kind} in [Other]
    expand Apply(src,ARG)
"""
        for formal in ("ty", "{ty}"):
            for arg, expected in [("`kind`", [1, 2, 68, 85]), ("{kind}", [0, 0, 2, 1])]:
                body = library.replace("FORMAL", formal).replace("ARG", arg)
                module = dict(path="app.vive", source=app, files={"lib.vive": body})
                api = request("api", **module)
                self.assertEqual(set(api["aliases"]), {"Cell" if arg == "`kind`" else "lib.Other"})
                run = request("run", **module, entry="editCell", inputs=["hex:22334455"])
                self.assertEqual(run["observation"]["mutableBytes"], [expected])

    def test_a_callback_receives_each_byte_field_in_column_order(self):
        wire = "pub bytefields A 4 tag:u16le@1\npub bytefields B 4 tag:u16le@2\n"
        source = """import wire (A as K, B as R)
bytefields Other 4 tag:u16le@0
fragment Give(place dst, syntax op, syntax field)
  expand op(dst,field,500 +% 13)
fragment Pick(place dst, syntax next, syntax label=K)
  static for label in [Other]
    static for K in [K,R]
      expand Give(dst,next,{K}.tag)
pub fragment Send(place data, syntax call)
  expand Pick(data,call)
"""
        app = """import lib (Send)
fragment Write(place dst, syntax sink, n:word)
  bytes.write dst sink n ?
pub fn put(edit dst:mutbytes):word
  expand Send(dst,Write)
  return 1
"""
        def review(lib, caller, layout, expected):
            files = {"wire.vive": layout}
            run = request("run", path="app.vive", source=caller, files={**files, "lib.vive": lib},
                          entry="put", inputs=["hex:ffffffff"])
            self.assertEqual(run["observation"]["mutableBytes"], [expected])
            return request("api", path="lib.vive", source=lib, files=files)

        def observe(lib, expected):
            api = review(lib, app, wire, expected)
            self.assertEqual({item["fields"][0]["offsetBytes"] for item in api["byteLayouts"]}, {1, 2})
            return api["fingerprint"]

        named = source.replace("syntax label=K)", "syntax label=K, syntax first=[Other], syntax rows=[K,R])")
        named = named.replace("in [Other]", "in first").replace("in [K,R]", "in rows")
        guarded = named.replace("for K in rows\n      expand Give", """for i,K in rows
      static if i == 0
        expand next(dst,{K}.tag,513)
      static else
        expand Give""")
        unused = guarded.replace("i == 0", "i == 2").replace("next(dst,{K}.tag", "next(dst,Other.tag")
        shared = named.replace("A as K, B as R", "A as dst, B as call").replace("[K,R]", "[dst,call]")
        observe(shared, [255, 1, 1, 2])
        public = named.partition("pub fragment Send")[0].replace("fragment Pick", "pub fragment Send")
        enabled = public.replace("syntax label", "syntax ready=0, syntax label")
        enabled = enabled.replace("      expand Give", "      static if ready == 1\n        expand Give")
        forwarded = public.partition("pub fragment Send")[0] + """\
fragment Pick(place dst, syntax next, static ready, syntax via={ready}, static active={via}, syntax label=K, syntax rows=[K,R])
  static chosen := active
  static for label in [Other]
    static for K in rows
      static if `chosen` == 1
        expand Give(dst,next,{K}.tag)
fragment Relay(place data, syntax call, syntax control)
  expand Pick(data,call,control)
pub fragment Send(place data, syntax call, static flag)
  static saved := flag
  expand Relay(data,call,(0 + saved))
"""
        override = app.replace("Send(dst,Write)", "Send(dst,Write,1)")
        changed = wire.replace("u16le@1", "u16be@1")
        for provider, caller in ((public, app), (enabled, override), (forwarded, override)):
            little = review(provider, caller, wire, [255, 1, 1, 2])
            big = review(provider, caller, changed, [255, 2, 1, 2])
            self.assertNotEqual(little["fingerprint"], big["fingerprint"])

        # Only the first tuple can activate its field.
        pairs = named.replace("syntax label", "static ready, syntax label")
        pairs = pairs.replace("syntax call)", "syntax call, static flag)").replace("Pick(data,call)", "Pick(data,call,flag)")
        pairs = pairs.replace("for K in rows", "for (enabled,K) in [(ready,K),(0,R)]")
        pairs = pairs.replace("      expand Give", "      static selected := enabled\n      static if selected == 1\n        expand Give")
        syntax = pairs.replace("static ready", "syntax ready").replace("static flag", "syntax flag")
        relay = syntax.replace("fragment Pick", """\
fragment Select(place dst, syntax next, static active, syntax key)
  static if active == 1
    expand Give(dst,next,{key}.tag)
fragment Route(place dst, syntax next, static gate, syntax label)
  expand Select(dst,next,gate,{label})
fragment Pick""")
        relay = relay.replace("static selected := enabled\n      static if selected == 1\n        expand Give(dst,next,{K}.tag)",
                              "expand Route(dst,next,enabled,{K})")
        optional = syntax.replace("syntax flag)", "syntax flag=0)")
        for provider in (pairs, syntax, relay, optional):
            little = review(provider, override, wire, [255, 1, 2, 255])
            big = review(provider, override, changed, [255, 2, 1, 255])
            dormant = review(provider, override, wire.replace("u16le@2", "u16be@2"), [255, 1, 2, 255])
            self.assertNotEqual(little["fingerprint"], big["fingerprint"])
            self.assertEqual(little["fingerprint"], dormant["fingerprint"])
        # The default list consumes two independent inputs before forwarding its cells.
        dual = relay.replace("syntax ready, syntax label", "syntax ready, syntax spare, syntax label")
        dual = dual.replace("in [(ready,K),(0,R)]", "in rows")
        dual = dual.replace("syntax rows=[K,R]", "syntax rows=[({ready},K),({spare},R)]")
        dual = dual.replace("syntax flag)", "syntax flag, syntax spare=0)").replace("Pick(data,call,flag)", "Pick(data,call,flag,spare)")
        second = override.replace("Send(dst,Write,1)", "Send(dst,Write,0,1)")
        little = review(dual, override, wire, [255, 1, 2, 255])
        first = review(dual, override, changed, [255, 2, 1, 255])
        last = review(dual, second, wire.replace("u16le@2", "u16be@2"), [255, 255, 2, 1])
        self.assertNotEqual(little["fingerprint"], first["fingerprint"])
        self.assertNotEqual(little["fingerprint"], last["fingerprint"])
        given = """import wire (A as K, B as R)
fragment Pick(place data, syntax call, syntax rows)
  static for (go,k) in rows
    static if go == 1
      expand call(data,{k}.tag,513)
pub fragment Send(place data, syntax call)
  expand Pick(data,call,[(1,K),(0,R)])
"""
        fixed = review(given, app, wire, [255, 1, 2, 255])
        dormant = review(given, app, wire.replace("u16le@2", "u16be@2"), [255, 1, 2, 255])
        self.assertEqual(fixed["fingerprint"], dormant["fingerprint"])
        joined = """import wire (A as B_K, B as B_R, B as A_T)
fragment Give(place dst, syntax op, syntax field)
  expand op(dst,field,513)
fragment Pick(place data, syntax call, syntax which)
  static for (go,a,b) in [(1,B,which),(1,A,T)]
    static if go == 1
      expand Give(data,call,{a}_{b}.tag)
pub fragment Send(place data, syntax call, syntax which=K)
  expand Pick(data,call,which)
"""
        caller = app.replace("Send(dst,Write)", "Send(dst,Write,R)")
        copied = joined.replace("    static if go == 1\n      expand Give(data,call,{a}_{b}.tag)",
                                "    static for item in [{a}_{b}]\n      static if go == 1\n        expand call(data,item.tag,513)")
        passed = copied.replace("syntax which)", "syntax rows)").replace("in [(1,B,which),(1,A,T)]", "in rows")
        passed = passed.replace("Pick(data,call,which)", "Pick(data,call,[(1,B,which),(1,A,T)])")
        required = joined.replace("syntax which=K)", "syntax which)")
        for provider in (joined, required, joined.replace("Pick(data,call,which)", "Pick(..)"), copied, passed):
            base = review(provider, caller, wire, [255, 255, 1, 2])
            redirected = review(provider.replace("B as B_R", "A as B_R"), caller, wire, [255, 1, 1, 2])
            self.assertNotEqual(base["fingerprint"], redirected["fingerprint"])
            filtered = provider.replace("(1,B,which)", "(0,B,which)")
            fixed = review(filtered, caller, wire, [255, 255, 1, 2])
            unused_alias = review(filtered.replace("B as B_R", "A as B_R"), caller, wire, [255, 255, 1, 2])
            self.assertEqual(fixed["fingerprint"], unused_alias["fingerprint"])
        controlled = """import wire (A as B_K, B as B_R, B as A_T)
fragment Pick(place data, syntax call, syntax ready, syntax which, syntax rows=[({ready},B,which),(0,A,T)])
  static for (go,a,b) in rows
    static if go == 1
      expand call(data,{a}_{b}.tag,513)
pub fragment Send(place data, syntax call, syntax which=K, syntax on=0)
  expand Pick(data,call,on,which)
"""
        enabled = caller.replace("Send(dst,Write,R)", "Send(dst,Write,R,1)")
        active = review(controlled, enabled, wire, [255, 255, 1, 2])
        redirected = review(controlled.replace("B as B_R", "A as B_R"), enabled, wire, [255, 1, 2, 255])
        self.assertNotEqual(active["fingerprint"], redirected["fingerprint"])
        split = passed.replace("syntax which=K)", "syntax head=B, syntax which=K)").replace("(1,B,which)", "(1,head,which)")
        omitted = caller.replace("Send(dst,Write,R)", "Send(dst,Write,..,R)")
        linked = split.replace("syntax head=B", "syntax base=N, syntax head=B_{base}")
        linked = linked.replace("B_K", "B_N_K").replace("B_R", "B_X_R")
        for provider, use, label in ((split, omitted, "B_R"), (linked, omitted.replace(",..,R", ",X,..,R"), "B_X_R")):
            base = review(provider, use, wire, [255, 255, 1, 2])
            changed = review(provider.replace("B as " + label, "A as " + label), use, wire, [255, 1, 1, 2])
            self.assertNotEqual(base["fingerprint"], changed["fingerprint"])
        leading = joined.replace("B_K", "K_B").replace("B_R", "R_B").replace("(1,B,which)", "(1,which,B)")
        local = caller.replace("fragment Write", "bytefields R_B 4 tag:u16le@0\nfragment Write")
        before = review(leading, local, wire, [1, 2, 1, 2])
        after = review(leading.replace("B as R_B", "A as R_B"), local, wire, [1, 2, 1, 2])
        self.assertEqual(before["fingerprint"], after["fingerprint"])
        rows = """import wire (A as K, B as Choice)
fragment Pick(place data, syntax call, syntax columns)
  static for (go,key) in columns
    static if go == 1
      expand call(data,{key}.tag,513)
pub fragment Send(place data, syntax call, syntax ready=0, syntax rows=[({ready},K),(0,Choice)])
  expand Pick(data,call,rows)
"""
        use = app.replace("Send(dst,Write)", "Send(dst,Write,1)")
        selected = review(rows, use, wire, [255, 1, 2, 255])
        unused_alias = review(rows.replace("B as Choice", "A as Choice"), use, wire, [255, 1, 2, 255])
        self.assertEqual(selected["fingerprint"], unused_alias["fingerprint"])
        named_column = """import wire (A as B_A_A, B as B_A_C)
pub fragment Send(place data, syntax call, syntax `post`=A, syntax post_=A, syntax prefix=B)
  static for `post` in [C]
    expand call(data,{prefix}_{post}_{post_}.tag,513)
"""
        use = app.replace("Send(dst,Write)", "Send(dst,Write,A,C)")
        selected = review(named_column, use, wire, [255, 255, 1, 2])
        redirected = review(named_column.replace("B as B_A_C", "A as B_A_C"), use, wire, [255, 1, 2, 255])
        self.assertNotEqual(selected["fingerprint"], redirected["fingerprint"])
        for original in (source, named, guarded, unused):
            swapped = original.replace("A as K, B as R", "B as K, A as R")
            self.assertNotEqual(observe(original, [255, 1, 1, 2]), observe(swapped, [255, 1, 2, 2]))

    def test_open_input_preserves_other_computed_domains(self):
        lib = """import tables (Charge)
codes Offset = Next=1
domain Right3 = 1..=128
domain Right4 = 1..=112
domain Left3 = 1..=7
domain Left5 = 1..=9
pub fragment Write(place dst,static k=3)
  expand Charge(dst,Right,(Offset::Next+2),Left,{k})
"""
        tables = """codes Offset = Next=2
domain Right3 = 1..=109
pub fragment Charge(place dst,syntax stem,static idx,syntax tag,static key,
    n:word=(word(stem{idx}.max) +% word(tag{key}.max)))
  dst[1] = n
"""
        app = "import front (Write)\npub fn probe(edit dst:mutbytes)\n  expand Write(dst,5)\n"

        def observe(provider, helper, expected):
            files = {"tables.vive": helper}
            api = request("api", path="front.vive", source=provider, files=files)
            files["front.vive"] = provider
            run = request("run", path="app.vive", source=app, files=files,
                          entry="probe", inputs=["hex:0055"])
            self.assertEqual(run["observation"]["mutableBytes"], [[0, expected]])
            return api["fingerprint"]

        base = observe(lib, tables, 137)
        self.assertNotEqual(base, observe(lib.replace("128", "130"), tables, 139))
        self.assertNotEqual(base, observe(lib.replace("..=9", "..=8"), tables, 136))
        self.assertEqual(base, observe(lib.replace("112", "114"), tables.replace("109", "111"), 137))

    def test_an_open_argument_can_select_an_independent_field(self):
        lib = """bytefields First 4 tag:u16le@0
bytefields Second 4 tag:u16le@2
fragment Give(place dst, syntax next, syntax extra, syntax label=K)
  static for label in [First]
    static for K in [Second]
      expand next(dst,{K}.tag,extra)
pub fragment Send(place data, syntax op, syntax name)
  expand Give(data,op,name)
"""
        for field, expected in (("fixed", [255, 255, 1, 2]), ("{value}.tag", [1, 2, 255, 255])):
            app = f"""import lib (Send)
fragment Write(place dst, syntax fixed, syntax value)
  bytes.write dst {field} 513 ?
pub fn put(edit dst:mutbytes):word
  expand Send(dst,Write,{{K}})
  return 1
"""
            run = request("run", path="app.vive", source=app, entry="put",
                          files={"lib.vive": lib}, inputs=["hex:ffffffff"])
            self.assertEqual(run["observation"]["mutableBytes"], [expected])
        layouts = request("api", path="lib.vive", source=lib)["byteLayouts"]
        self.assertEqual({x["name"] for x in layouts}, {"First", "Second"})

    def test_review_follows_the_selected_byte_column_through_nested_scopes(self):
        prefix = """type Early = bytes<u16le>
type Late = bytes<u32be>
type Extra = bytes<u24le>
fragment Apply(place dst, syntax ty)
  dst.{ty}[@0] = 513
"""
        quoted = """pub fragment Edit(place data)
  static for {key} in [Early]
    static for key in [Late]
      expand Apply(data,`key`)
"""
        relayed = """fragment Relay(place data, syntax key)
  static for key in [Early]
    static for {value} in [Late]
      expand Apply(data,key)
pub fragment Edit(place data)
  expand Relay(data,{value})
"""
        probe = "pub fn editCell(edit src:mutbytes):word\n  expand Edit(src)\n  return 0\n"
        sibling = """  static for {key} in [Extra]
    static for key in [Late]
      expand Apply(data,`key`)
"""
        named = "type key = bytes<u16be>\n" + quoted.replace("[Early]", "[Early, Extra, key]")
        inline = """fragment Write(place dst, syntax T)
  static for `T` in [Late]
    dst.{T}[@0] = 513
pub fragment Edit(place data)
  static for T in [Early, Extra]
    expand Write(data,T)
"""
        joined = """type Etail = bytes<u16be>
pub fragment Edit(place data)
  static for tail in [arly, xtra]
    expand Apply(data,E`tail`)
"""
        private = joined.replace("Edit(place data)", "Edit(place data, syntax {tail}=arly)")
        argument = joined.replace("Edit(place data)", "Edit(place data, syntax `tail`=arly)")
        forwarded = """fragment Prefix(place dst, syntax name)
  dst.E{name}[@0] = 513
fragment Relay(place dst, syntax q)
  expand Prefix(dst,{q})
""" + private.replace("Apply(data,E`tail`)", "Relay(data,{tail})")
        suffix = """fragment Relay(place dst, syntax q)
  expand Apply(dst,{q}tra)
pub fragment Edit(place data, syntax {key}=Ex)
  static for key in [Ex]
    expand Relay(data,`key`)
"""
        copied = """type T = bytes<u16be>
fragment Write(place dst, syntax p, syntax ty=p)
  dst.{ty}[@0] = 513
fragment Relay(place dst, syntax {T})
  static for T in [Late]
    expand Write(dst,`T`)
pub fragment Edit(place data)
  static for T in [Early]
    expand Relay(data,T)
"""
        for body, expected, aliases in (
            (quoted, [1, 2, 68, 85], {"Early"}),
            (relayed, [1, 2, 68, 85], {"Early"}),
            (quoted + sibling, [1, 2, 0, 85], {"Early", "Extra"}),
            (quoted.replace("[Early]", "[Early, Extra]"), [1, 2, 0, 85], {"Early", "Extra"}),
            (named, [2, 1, 0, 85], {"Early", "Extra", "key"}),
            (inline, [1, 2, 0, 85], {"Early", "Extra"}),
            (joined, [1, 2, 0, 85], {"Early", "Extra"}),
            (private, [1, 2, 0, 85], {"Early", "Extra"}),
            (argument, [1, 2, 68, 85], {"Early", "Extra", "Etail"}),
            (argument.replace("for tail", "for `tail`"), [1, 2, 68, 85], {"Early", "Extra", "Etail"}),
            (forwarded, [1, 2, 68, 85], {"Early", "Extra", "Etail"}),
            (suffix, [1, 2, 0, 85], {"Extra"}),
            (copied, [0, 0, 2, 1], {"Late"}),
        ):
            module = dict(path="lib.vive", source=prefix + body + probe)
            run = request("run", **module, entry="editCell", inputs=["hex:22334455"])
            self.assertEqual(run["observation"]["mutableBytes"], [expected])
            self.assertEqual(set(request("api", **module)["aliases"]), aliases)
        client = "import lib (Edit)\n" + probe.replace("Edit(src)", "Edit(src,tail)")
        run = request("run", path="app.vive", source=client, files={"lib.vive": prefix + argument},
                      entry="editCell", inputs=["hex:22334455"])
        self.assertEqual(run["observation"]["mutableBytes"], [[2, 1, 68, 85]])
        app = "import lib (Edit)\npub fragment Outer(place data)\n  expand Edit(data)\n"
        view = request("api", path="app.vive", source=app, files={"lib.vive": prefix + named})
        self.assertEqual(view["templates"]["Outer"]["references"], ["lib.Early", "lib.Extra", "lib.key"])
        lib = prefix + joined.replace("Edit(place data)", "Edit(place data, syntax tail=arly)").replace(
            "E`tail`", "E{tail}")
        client = app.replace("Edit(data)", "Edit(data,`key`)")
        files = {"lib.vive": lib}
        view = request("api", path="app.vive", source=client, files=files)
        self.assertEqual(set(view["templates"]["Outer"]["references"]), {"lib.Early", "lib.Extra"})
        run = request("run", path="app.vive", source=client + probe.replace("Edit(src)", "Outer(src)"),
                      files=files, entry="editCell", inputs=["hex:22334455"])
        self.assertEqual(run["observation"]["mutableBytes"], [[1, 2, 0, 85]])

    def test_an_unused_input_cannot_redirect_a_supplied_quote(self):
        lib = """codes Book_i = N=1
codes Book_j = N=2
codes Book_U = N=4
fragment Price(place dst,syntax key,n:word=word(Book_{key}::N))
  dst = n
fragment Select(place dst,syntax U=i)
  static for U in [i,j]
    expand Price(dst,`U`)
pub fragment Read(place dst,syntax U=i)
  expand Select(dst,`U`)
"""
        app = """import lib (Read)
fragment Carrier(place dst,syntax X)
  static for {X} in [k]
    expand Read(dst,{`U`})
pub fn run() -> dst:word
  expand Carrier(dst,`U`)
"""

        def observe(provider):
            result = request("run", path="app.vive", source=app, files={"lib.vive": provider}, entry="run")
            return result["observation"]["result"]

        self.assertEqual(observe(lib), 2)
        self.assertEqual(observe(lib.replace("N=2", "N=8")), 8)

    def test_a_protected_caller_column_selects_sibling_worker_types(self):
        helper = """type Width_left = u8
type Width_first = u16
type Spare = u8
interface Read_left<T>
  fn get(self:&Self,x:T,y:u8):word
interface Read_first<T>
  fn get(self:&Self,x:T,y:u16):word
pub fragment Step(place dst, syntax key, syntax item, syntax choose) local f,g
  static for key in [left]
    using f:Read_{key}<item> := fn => word(y -% 1)
    using g:choose<Width_{key}> := fn => word(x -% 1)
    dst = f.get(0,0)? +% g.get(0)?
"""
        owner = """import step (Step)
pub fragment Build(place dst, syntax part, syntax value, syntax pick)
  expand Step(dst,part,value,pick)
"""
        client = """import owner (Build)
interface Pick<T>
  fn get(self:&Self,x:T):word
pub fn probe() -> dst:word
  static for {`left`} in [first]
    expand Build(dst,`left`,u8,Pick)
"""

        def observe(source, value):
            files = {"step.vive": source, "owner.vive": owner}
            call = request("run", path="main.vive", files=files, source=client, entry="probe", inputs=[])
            self.assertEqual(call["observation"]["result"], value)
            return request("api", path="owner.vive", files=files)["fingerprint"]

        pin = observe(helper, 2 * 65535)
        self.assertEqual(pin, observe(helper.replace("Spare = u8", "Spare = u32"), 2 * 65535))
        for selection in ("y:u16", "Width_first = u16"):
            with self.subTest(selection=selection):
                changed = helper.replace(selection, selection.replace("u16", "u32"))
                self.assertNotEqual(pin, observe(changed, 65535 + 4294967295))

        owner = owner.replace("  expand Step", "  static if 1 == 2\n    expand Step")
        owner += "  static else\n    dst = 1\n"
        self.assertEqual(observe(helper, 1), observe(helper.replace("u16", "u32").replace("u8", "u64"), 1))

    def test_a_caller_column_and_an_argument_select_an_imported_layout(self):
        lib = """type Early_i = bytes<u16le>
type End_i = bytes<u16le>
type Extra_k = bytes<u16be>
type Late_k = bytes<u16be>
pub fragment Write(place dst, syntax key, syntax armed)
  static for slot in [0, 2]
    static if {armed} == 1
      dst.E{key}[@{slot}] = 513
"""
        owner = """import lib (Write)
pub fragment Edit(place data, syntax tail=arly, syntax part=i, syntax armed=1)
  static for tail in [arly, nd]
    expand Write(data,{tail}_{part},{armed})
"""
        app = """import limits (Edit)
pub fn probe(edit raw:mutbytes):word
  static for {`tail`} in [xtra]
    expand Edit(raw,`tail`,k)
  return 0
"""
        def read(body):
            pin = request("api", path="limits.vive", source=owner, files={"lib.vive": body})["fingerprint"]
            run = request("run", path="app.vive", source=app, files={"lib.vive": body, "limits.vive": owner},
                          entry="probe", inputs=["hex:22334455"])
            return pin, run["observation"]["mutableBytes"]

        changed = lib.replace("Extra_k = bytes<u16be>", "Extra_k = bytes<u16le>")
        old, original = read(lib)
        new, edited = read(changed)
        self.assertEqual((original, edited), ([[2, 1, 2, 1]], [[1, 2, 1, 2]]))
        self.assertNotEqual(old, new)
        self.assertEqual(read(lib.replace("Late_k = bytes<u16be>", "Late_k = bytes<u16le>")), (old, original))
        inactive = [read(body.replace("{armed} == 1", "1 == 2")) for body in (lib, changed)]
        self.assertEqual(inactive[0], inactive[1])
        self.assertEqual(inactive[0][1], [[34, 51, 68, 85]])

        owner = owner.replace("    expand Write", "    static if 1 == 2\n      expand Write")
        held = read(lib)
        self.assertEqual(held[1], [[34, 51, 68, 85]])
        self.assertEqual(read(lib.replace("End_i = bytes<u16le>", "End_i = bytes<u16be>")), held)
        # The invocation still binds before the guard discards the write.
        extra = lib.replace("syntax armed)", "syntax armed, syntax count)")
        pin = request("api", path="limits.vive", source=owner, files={"lib.vive": extra})["fingerprint"]
        self.assertNotEqual(held[0], pin)
        with self.assertRaises(Diagnostic):
            read(extra)
        owner += "    expand Write(data,{tail}_{part},{armed})\n"
        self.assertNotEqual(read(lib)[0], read(changed)[0])

    def test_skipped_calls_bind_the_helper_without_reading_its_values(self):
        lib = """codes Fee = left=5
type Lane_left = u8[7]
fragment Read(place dst,syntax key,cost:word=word(Fee::{key}))
  dst = cost +% sizeof<Lane_{key}>()
fragment Relay(place dst,syntax name=left)
  expand Read(dst,name)
pub fragment Bind(place dst)
  dst = 0
  static if 1 == 0
    expand Relay(dst)
"""
        app = "import lib (Bind)\npub fn main() -> dst:word\n  expand Bind(dst)\n"

        def pin(s):
            return request("api", path="lib.vive", source=s)["fingerprint"]

        def run(s):
            return request("run", path="app.vive", source=app, entry="main",
                           files={"lib.vive": s})["observation"]["result"]

        for source, expected in ((lib, 0), (lib.replace("1 == 0", "1 == 1"), 12)):
            self.assertEqual(run(source), expected)
            base = pin(source)
            for edit in (source.replace("left=5", "left=6"), source.replace("[7]", "[8]")):
                self.assertEqual(run(edit), 13 if expected else 0)
                self.assertEqual(pin(edit) == base, expected == 0)
        self.assertNotEqual(pin(lib), pin(lib.replace("name=left", "name")))

    def test_a_protected_input_can_reopen_a_singleton_guard(self):
        app = """import limits (Edit)
pub fn probe(edit raw:mutbytes):word
  static for {`gate`} in [1]
    expand Edit(raw,`gate`,xtra)
  return 0
"""
        owner = """type Extra = bytes<u16be>
pub fragment Edit(place dst, syntax gate=0, syntax tail=arly)
  static for gate in [0]
    static for count in [{gate}]
      static if {count} == 1
        dst.E{tail}[@0] = 513
"""
        forwarded = """type Extra = bytes<u16be>
fragment Write(place dst, syntax key)
  dst.E{key}[@0] = 513
fragment Middle(place dst, syntax gate, syntax tail)
  static for gate in [0]
    static if gate == 1
      expand Write(dst,{tail})
pub fragment Edit(place dst, syntax alias=0, syntax tail=arly)
  expand Middle(dst,{alias},{tail})
"""
        direct = forwarded.split("pub fragment Edit")[0].replace("fragment Middle", "pub fragment Edit")
        buyer = """import limits (Edit)
fragment Relay(place dst, syntax selected)
  expand Edit(dst,{selected},xtra)
pub fn probe(edit raw:mutbytes):word
  static for {`other`} in [1]
    expand Relay(raw,`other`)
  return 0
"""
        counted = owner.replace("static if {count} == 1", "static for slot in ..{count}")
        for selected, caller in (
            (owner, app), (counted, app), (forwarded, app), (direct, buyer),
            (forwarded.replace("alias", "gate"), app.replace("gate", "other")),
        ):
            pins = []
            for body, pair in [(selected, [2, 1]), (selected.replace("u16be", "u16le"), [1, 2])]:
                pins.append(request("api", path="limits.vive", source=body)["fingerprint"])
                run = request("run", path="app.vive", source=caller, files={"limits.vive": body},
                              entry="probe", inputs=["hex:2233"])
                self.assertEqual(run["observation"]["mutableBytes"], [pair])
            self.assertNotEqual(*pins)

    def test_a_supplied_name_can_select_a_differently_named_column(self):
        lib = """pub fragment Write(place dst, syntax key)
  dst.{key}[@0] = 513
"""
        for selected, body, call in [
            ("F_k", """pub fragment Edit(place data, syntax name=i)
  static for U in [i,j]
    expand Write(data,F_{`U`})
""", "  static for `U` in [k]\n    expand Edit(raw,U)"),
            ("F_3", """pub fragment Edit(place data, syntax name=0)
  static for U in [0,1]
    expand Write(data,F_{({`U`}+1)})
""", "  static for `U` in [2]\n    expand Edit(raw,U)"),
            ("j_F", """type i_F = bytes<u16le>
pub fragment Edit(place data, syntax `name`=i)
  static for {U} in [i,j]
    expand Write(data,`name`_F)
""", "  expand Edit(raw,{U})"),
        ]:
            app = f"import limits (Edit)\npub fn probe(edit raw:mutbytes):word\n{call}\n  return 0\n"
            pins = []
            for fmt, prefix in [("u16be", [2, 1]), ("u16le", [1, 2])]:
                owner = f"import lib (Write)\ntype {selected} = bytes<{fmt}>\n" + body
                pins.append(request("api", path="limits.vive", source=owner, files={"lib.vive": lib})["fingerprint"])
                run = request("run", path="app.vive", source=app, files={"lib.vive": lib, "limits.vive": owner},
                              entry="probe", inputs=["hex:22334455"])
                self.assertEqual(run["observation"]["mutableBytes"], [prefix + [68, 85]])
            self.assertNotEqual(*pins)

    def test_projected_guard_keeps_the_selected_set_mask_and_condition(self):
        source = """codes Fee_At = At=2 Other=3
codes Gate = Open=1
pub family Make(name,k=At)
  static codes Price columns value:u8
    static if 2 in Fee_{k}::[{k}] && maskof(Fee_{k}, {k}: Gate::Open == 1) == 4
      Out 11
    static else
      Out 12
  pub fn {name}():word
    return word(Price::Out.value)
"""
        report = request("api", path="lib.vive", source=source)
        self.assertEqual(report["templates"]["Make"]["constants"], {
            "Fee_At::At": 2, "Fee_At::At.mask": 4, "Gate::Open": 1,
        })
        for library, expected in [(source, 11), (source.replace("Open=1", "Open=0"), 12)]:
            run = request("run", path="app.vive", source="import lib (Make)\ninstantiate Make(probe)",
                          files={"lib.vive": library}, entry="probe")
            self.assertEqual(run["observation"]["result"], expected)

        for mask in ("maskof(Fee_At, At)", "maskof(Fee_At At)"):
            guard = next(line for line in source.splitlines() if "static if" in line)
            literal = source.replace(guard, f"    static if {mask} == 4")
            api = request("api", path="lib.vive", source=literal)
            self.assertEqual(api["templates"]["Make"]["constants"], {"Fee_At::At.mask": 4})

    def test_a_helper_reads_the_supplied_members_mask_in_its_original_scope(self):
        lib = """import cells (Take)
codes Fee_X = At=2
pub fragment Read(place dst,syntax side)
  expand Take(dst,Fee_{side}::At)
"""
        app = "import lib (Read)\npub fn run() -> dst:word\n  expand Read(dst,X)"
        for body in ("  static n := word({k}.mask)\n  dst = n",
                     "  static for cell in [{k}]\n    dst = word({cell}.mask)",
                     "  static if {k}.mask == 4\n    dst = 4\n  static else\n    dst = 8"):
            helper = "codes Fee_X = At=5\npub fragment Take(place dst,syntax k)\n" + body
            for source, value in ((lib, 4), (lib.replace("At=2", "At=3"), 8)):
                files = {"cells.vive": helper}
                api = request("api", path="lib.vive", source=source, files=files)
                facts = api["templates"]["Read"]["expansions"][0]["constants"]
                self.assertEqual(facts["{k}.mask=Fee_X::At.mask"], value)
                files["lib.vive"] = source
                run = request("run", path="app.vive", source=app, entry="run", files=files)
                self.assertEqual(run["observation"]["result"], value)

    def test_membership_and_masks_review_selections_in_the_catalog_scope(self):
        lib = """codes Ink_Blue = Start=5 Stop=2
pub fragment Check(place dst,syntax kind=Blue,syntax item=Start)
  static if TEST
    dst = 1
  static else
    dst = 0
"""
        app = """import lib (Check)
codes Ink_Blue = Start=9
pub fn probe() -> dst:word
  expand Check(dst)
"""
        for test, selected in [
            ("5 in Ink_{kind}::[Start Stop]", True),
            ("5 in Ink_Blue::[{item}]", True),
            ("5 in Ink_{kind}::*", True),
            ("5 in Ink_Blue::[Start]", False),
            ("maskof(Ink_{kind}, Start: true) == 32", True),
            ("maskof(Ink_Blue {item}) == 32", True),
            ("(maskof(Ink_{kind}) & 32) != 0", True),
            ("maskof(Ink_Blue, Start) == 32", False),
        ]:
            with self.subTest(test=test):
                source = lib.replace("TEST", test)
                pins = []
                for body, expected in [(source, 1), (source.replace("Start=5", "Start=7"), 0)]:
                    result = request("run", path="app.vive", source=app, files={"lib.vive": body}, entry="probe")
                    self.assertEqual(result["observation"]["result"], expected)
                    pins.append(request("api", path="lib.vive", source=body)["fingerprint"])
                self.assertEqual(pins[0] != pins[1], selected)

    def test_fixed_quoted_book_stays_private_beside_an_open_member(self):
        rates = """codes Fee_Right = At=0 Last=4
codes Fee_Spare = At=0 Last=7
fragment Issue(place dst, syntax `Key`=First, syntax field=At)
  static for Key in [Left]
    static for `Key` in [Right]
      dst = word(Fee_`Key`::{field})
"""
        fixed = rates + "pub fragment Get(place dst, syntax member=At)\n  expand Issue(dst,{First},{member})\n"
        opened = rates.replace("fragment Issue", "pub fragment Get")
        for lib, arg, answers in [(fixed, "Last", [4, 4]), (opened, "Spare,Last", [7, 9])]:
            app = f"import lib (Get)\npub fn probe() -> dst:word\n  expand Get(dst,{arg})\n"
            pins = []
            for body, expected in zip((lib, lib.replace("Last=7", "Last=9")), answers):
                run = request("run", path="app.vive", source=app, files={"lib.vive": body}, entry="probe")
                self.assertEqual(run["observation"]["result"], expected)
                pins.append(request("api", path="lib.vive", source=body)["fingerprint"])
            self.assertEqual(pins[0] == pins[1], answers[0] == answers[1])

    def test_quoted_layout_keeps_its_selection_through_a_helper(self):
        app = """import lib (Read)
type Cell = bytes<u16le>
type Other = bytes<u32be>
pub fn probe(edit src:mutbytes) -> dst:word
  static for COL in [Other]
    expand Read(dst,src,ARG)
"""
        for formal in ("ty", "{ty}"):
            lib = f"""pub fragment Read(place dst, place src, syntax {formal})
  prior := src.{{ty}}[0]
  src.{{ty}}[@0] = 513
  dst = prior
"""
            for col, arg, narrow in [
                ("{`Cell`}", "`Cell`", True), ("{`Cell`}", "{`Cell`}", False),
                ("`Cell`", "Cell", True), ("`Cell`", "{Cell}", False),
            ]:
                run = request("run", path="app.vive", source=app.replace("COL", col).replace("ARG", arg),
                              files={"lib.vive": lib}, entry="probe", inputs=["hex:03050709"])
                self.assertEqual(run["observation"]["result"], 0x0503 if narrow else 0x03050709)
                self.assertEqual(run["observation"]["mutableBytes"], [[1, 2, 7, 9] if narrow else [0, 0, 2, 1]])

    def test_quoted_column_leaves_the_braced_column_and_bare_name_in_scope(self):
        source = """codes Book_first = Fee=1
codes Book_second = Fee=2
codes Book_read = Fee=3
fragment Pick(place dst, syntax {key}, n:word=Book_{key}::Fee)
  dst = dst *% 10 +% n
fragment Select(place dst)
  static for {read} in [first]
    static for `read` in [second]
      expand Pick(dst,{read})
      expand Pick(dst,`read`)
      expand Pick(dst,read)
pub fn probe() -> out:word
  out = 0
  expand Select(out)
"""
        run = request("run", path="main.vive", source=source, entry="probe")
        self.assertEqual(run["observation"]["result"], 123)

    def test_each_helper_keeps_only_its_selected_worker_roles(self):
        lib = """signature: small:u16 large:u16
fragment Pick(place dst, syntax callback, static mode)
  static if mode == 0
    expand callback(dst,small)
  static else
    expand callback(dst,large)
pub fragment Both(place dst, syntax callback)
  expand Pick(dst,callback,0)
  expand Pick(dst,callback,1)
pub fragment Last(place dst, syntax callback)
  expand Pick(dst,callback,1)
"""
        app = """import widths (Both)
fragment Read(place dst, syntax label)
  f := fn({label}):word => word({label} -% 1)
  n := f(0)?
  dst = dst *% 10 +% word(n > 65535)
pub fn run() -> dst:word
  dst = 0
  expand Both(dst,Read)
"""
        def observe(source, value):
            run = request("run", path="app.vive", source=app, files={"widths.vive": source}, entry="run")
            self.assertEqual(run["observation"]["result"], value)
            return request("api", source=source, path="widths.vive")["templates"]

        before = observe(lib, 0)
        for label, value, index in (("small", 10, 0), ("large", 1, 1)):
            after = observe(lib.replace(label + ":u16", label + ":u32"), value)
            a, b = before["Both"]["expansions"], after["Both"]["expansions"]
            self.assertNotEqual(a[index], b[index])
            self.assertEqual(a[1-index], b[1-index])
            self.assertEqual(before["Last"] == after["Last"], index == 0)

    def test_generated_worker_keeps_the_callers_selected_roles(self):
        source = """import factory (Pick)
type T = u16
signature Read(data:T):word
instantiate Pick Read
pub fn test():word => pick<word>(65535)?
"""
        factory = """type T = u32
pub family Pick Name
  pub fn pick<T:integer>:Name => word(data +% 1)
"""
        call = dict(path="app.vive", source=source, files={"factory.vive": factory})
        self.assertEqual(request("run", entry="test", **call)["observation"]["result"], 0)
        row, = request("signature", entry="pick", **call)["signatures"]
        self.assertEqual(row["parameters"][0]["type"], "app.T")

    def test_a_generated_signature_keeps_its_literal_types(self):
        factory = """pub family Pick
  signature Read(data:T):word
  pub fn pick<T:integer>:Read => word(data +% 1)
"""
        source = """import factory (Pick)
type T = u16
instantiate Pick
pub fn test():word => pick<word>(65535)?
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
  return word(update(1, edit x)?)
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
pub fn run():word => word(last<u16>(256)?)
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
pub fn run():word => width<u16>()?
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
pub fn run():word => word(echo<u16>(256)?)
""")
        self.assertEqual(request("run", entry="run", **fields)["observation"]["result"], 256)

    def test_local_signature_preserves_the_enclosing_parameters_and_bounds(self):
        code = """type T = u8
signature Step<T:integer>(x:T):T
pub fn next<T:integer>():word
  f := fn:Step => x +% 1
  return word(f(255)?)
pub fn run():word => next<u16>()?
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
  return Reader.read(&c,65536,65535)?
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
  return read(cell)?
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
        caller = 'import "out.vive" (total)\npub fn main():word => total(0)?\n'
        got = request("run", path="caller.vive", source=caller, files={"out.vive": core["core"]})
        self.assertEqual(got["observation"]["result"], 10)

    def test_emitted_generics_keep_shadowed_imports(self):
        files = {"hue.vive": "pub type Item = u8"}
        source = """pub import hue (Item as T)
type Small<T> = hue.Item
pub fn add<T>(x:Small<T>, y:hue.Item):word => word(x +% 1) +% word(y +% 1)
pub fn run():word => add<u16>(255,255)?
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
  return x.size()?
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
                        f'pub import m{i+1} (Digit)\npub fn read():Digit => m{i+1}.read()?\n' + ' ' * 10000)
                (root/f'{leaf}.vive').write_text('pub domain Digit = 0..=9\npub fn read():Digit => 7\n' + ' ' * 70000)
                for imports in (f'import {leaf}\nimport m0', f'import m0\nimport {leaf}'):
                    entry.write_text(f'{imports}\npub fn run():{leaf}.Digit => m0.read()?\n')
                    self.assertEqual(len(Graph(entry, entry.read_bytes()).source_files()), count+1)
                    result = request('run', path=entry, entry='run', inputs=[])
                    self.assertEqual(result['observation']['result'], 7)


if __name__=='__main__':unittest.main()
