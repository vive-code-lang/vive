"""Recheck aliases, inherited policies and promises on procedure exits."""
import json
import subprocess
import tomllib
import zipfile

from check import HERE, ROOT, run
from scoped_imports import invoke, package

METHODS = HERE.parents[2] / "bench/static-methods"


def nominal_promises(work):
    source = """pub type Coins = u16
signature Defaults(fee:word=7)
pub signature Quantity(..Defaults)
pub record Price amount:word=35 derive copy forget
type Tag<I> = word
pub host Ticket code:Tag<u8>
type Id<I> = I
pub variant Choice = Empty | Item row:Price derive copy forget
pub opaque record Receipt secret:word=1 derive copy forget
pub fn price():Price => Price(35)
"""
    dep = package(work, "tariff", source)
    lib = package(work, "billing", "pub import tariff (Price as Row, Choice, Receipt, Coins, Quantity as Units, Ticket, price)\n", "tariff")
    client = package(work, "bill", """import billing (Row, price, Coins, Units)
fn cap():Coins => 512
fn charge(amount:word, ..Units):word => amount + fee
pub fn main():word
  row := price()?
  return charge(..row)?
""", "billing")
    promises = invoke(lib, "contract")
    spec = lib / "api.json"
    spec.write_text(json.dumps(promises))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    assert invoke(client, "run", "--entry", "main")["result"] == 42
    body = dep / "lib.vive"
    body.write_text(source.replace("fee:word=7", "fee:word=5"))
    invoke(client, error="Units.signature changed")
    for before, after, key in [("Coins = u16", "Coins = u8", "Coins"),
                               ("amount:word=35", "amount:word=34", "Row"),
                               ("code:Tag<u8>", "code:Tag<u16>", "Ticket"),
                               ("Coins = u16", "Coins = Id<u16>", "Coins"),
                               ("Empty | Item row:Price", "Item row:Price | Empty", "Choice"),
                               ("amount:word=35", "amount:word=35 fee:word=9", "Row")]:
        body.write_text(source.replace(before, after))
        invoke(client, error=key + ".type changed")
    spec.write_text(json.dumps({"price": promises["price"]}))
    assert invoke(client, "run", "--entry", "main")["result"] == 44
    spec.write_text(json.dumps(promises))
    body.write_text(source.replace("secret:word=1", "secret:word=2"))
    archive = work / "billing.vpkg"
    invoke(lib, "pack", "--body", "*", "-o", archive)
    for entry in ["Row", "Units", "Ticket"]:
        assert invoke(archive, "contract", "--entry", entry) == {entry: promises[entry]}


def opaque_type_permissions(work):
    source = """pub resource Job<K,V> order rank:K item:V
pub opaque record Bill<T> tag:u8 data:buffer<T>
pub opaque record Total read n:word seed:word derive copy forget zero(n:17,seed:3)
"""
    provider = package(work, "queue", source)
    client = package(work, "reader", """import queue (Job, Bill, Total)
pub fn width():word => sizeof<Bill<owner>>()
pub fn initial():word
  row:Total := ..0
  return row.n
pub fn cmp(a b:&Job<word,buffer<word>>):word
  let result:word
  ref.cmp result a b
  return result
""", "queue")
    promise = invoke(provider, "contract")
    assert promise["Job"]["type"]["permissions"]["ord"] == ["K"]
    (provider / "api.json").write_text(json.dumps(promise))
    manifest = provider / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = provider / "lib.vive"
    assert invoke(client, "run", "--entry", "width")["result"] == 32
    body.write_text(source.replace("seed", "salt").replace("salt:3", "salt:9"))
    assert invoke(client, "run", "--entry", "initial")["result"] == 17
    body.write_text(source.replace("n:17", "n:27"))
    invoke(client, error="Total.type changed")
    body.write_text(source.replace("rank", "priority"))
    invoke(client)
    body.write_text(source.replace("tag:u8", "tag:T"))
    invoke(client, error="Bill.type changed")
    body.write_text(source.replace("order rank:K item:V", "rank:K order item:V"))
    invoke(client, error="Job.type changed")


def sealed_disposal(work):
    source = """opaque record Token dispose c release_value value:word
pub opaque record Price held:Token
pub fn price():Price => Price(Token(1))
"""
    provider = package(work, "costs", source)
    promise = invoke(provider, "contract", "--entry", "Price")
    (provider / "api.json").write_text(json.dumps(promise))
    manifest = provider / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = provider / "lib.vive"
    body.write_text(source.replace("held", "secret"))
    invoke(provider)
    body.write_text(source.replace("dispose c", "dispose clobbers_fp c"))
    invoke(provider, error="Price.type changed")


def referenced_promises(work):
    source = """pub record Price amount:word=35 derive copy forget
pub type Row = Price
pub fn price():Price => Price(35)
"""
    dep = package(work, "costs", source)
    lib = package(work, "shop", "pub import costs (Row, price)\n", "costs")
    offers = invoke(lib, "contract")
    archive = work / "shop.vpkg"
    invoke(lib, "pack", "-o", archive)
    spec = lib / "api.json"
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = dep / "lib.vive"
    for name, field in [("Row", "type"), ("price", "referencedTypes")]:
        assert invoke(archive, "contract", "--entry", name) == {name: offers[name]}
        spec.write_text(json.dumps({name: {field: offers[name][field]}}))
        body.write_text(source)
        invoke(lib)
        body.write_text(source.replace("amount", "cost"))
        invoke(lib, error=name + "." + field + " changed")
    # Publishing the previously hidden name must keep the worker's existing promise.
    body.write_text(source)
    (lib / "lib.vive").write_text("pub import costs (Price, Row, price)\n")
    invoke(lib)
    body.write_text(source.replace("amount", "cost"))
    invoke(lib, error="price.referencedTypes changed")


def template_promises(work):
    source = """codes Tax = Local=7 Other=9
fragment Taxed(place dst, static rate, n:word=rate)
  dst = n
table Charges
  columns extra:u8
  0
pub fragment SetFee(place dst, syntax tag=Local, syntax field=extra)
  fee := Charges::{field}[0]
  expand Taxed(dst, Tax::{tag})
  dst = dst +% fee
codes Shipping = LocalFee=0
fn Local(handling:word=0):word => handling
type Item<T> = T
fn Rate<T>(units:word=0):word => units *% sizeof<T>()
fragment Local(place dst, charge:word=word(Shipping::LocalFee))
  dst = charge
fragment Relay(place dst, syntax deliver, syntax quote, syntax price, syntax request=(dst,quote,price))
  expand deliver(request)
pub fragment Send(place dst, syntax deliver, syntax quote=Local)
  static for service in [Rate]
    expand Relay(dst,deliver,quote,service<Item<u16>>)
pub interface Work
  fn apply(edit worker:Self)
pub signature Bind(limit:word=3)
pub fragment Bind local worker
  worker:Work := fn
    ..body
frame Pool data:owner n:word old:vacant
  state ready n data
pub family Layout name
  pub frame Wire n:word
    expose n
  pub proc name(%Pool.ready)
    return
type Width = u16
pub family Make name Amount=35
  pub fn name(n:Width):word => Amount + word(n)
type Little = bytes<u16le>
type Big = bytes<u16be>
pub fragment Read(place dst, place src, syntax {T}=Little, syntax other=src.Big[0])
  dst = src.{T}[0] ^ other
host H_A item:word
host H_B item:word
type Lane_A = u8
type Lane_B = u16
type Hint = word
pub family Inspect(Name,tag=A,items=[(H_{tag},Lane_{tag}[2],Hint)])
  static for (T,U,unused) in items
    pub fn Name(h:T, lanes:U):word => h.item +% word(lanes[0])
"""
    provider = package(work, "fees", source)
    lib = package(work, "invoice", "pub import fees (SetFee as Set, Make, Bind, Layout, Send, Inspect, Read)\n", "fees")
    app = package(work, "client_fees", """import invoice (Set, Make, Send, Inspect, Read)
instantiate Inspect(read,B)
pub fn decode(data:bytes):word
  x := 0
  expand Read(x, data)
  return x
fragment Local(place dst)
  dst = 99
fragment Deliver(syntax request)
  expand Dispatch request
fragment Dispatch(place dst, syntax choose, syntax rate)
  expand choose(dst)
  dst = dst +% choose()? +% rate()?
instantiate Make base
pub fn main() -> value:word
  x := base(u16(0))?
  expand Set value
  shipping := 1
  expand Send(shipping,Deliver)
  return x +% value +% shipping
""", "invoice")
    promise = invoke(lib, "contract")
    (lib / "api.json").write_text(json.dumps(promise))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    assert invoke(app, "run", "--entry", "read", "--inputs", '[{"item":17},[3,4]]')["result"] == 20
    assert invoke(app, "run", "--entry", "main")["result"] == 42
    assert invoke(app, "run", "--entry", "decode", "--inputs", "hex:0102")["result"] == 0x0303
    body = provider / "lib.vive"
    body.write_text(source.replace("=> handling", "=> handling +% 1"))
    assert invoke(app, "run", "--entry", "main")["result"] == 43
    body.write_text(source.replace("limit:word=3", "limit:word=5"))
    invoke(app, error="Bind.signature changed")
    for old, new, name in [("Local=7", "Local=8", "Set"), ("tag=Local", "tag=Other", "Set"),
                            ("extra:u8", "adjustment:u8", "Set"),
                            ("LocalFee=0", "LocalFee=1", "Send"),
                            ("handling:word=0", "handling:word", "Send"),
                            ("units:word=0", "units:word=1", "Send"),
                            ("dst = n", "dst = n\n  if n == 0 return n", "Set"),
                            ("Amount=35", "Amount=36", "Make"), ("Width = u16", "Width = u8", "Make"),
                            ("H_B item:word", "H_B item:word flag:bool", "Inspect"),
                            ("Lane_B = u16", "Lane_B = u32", "Inspect"),
                            ("u16le", "u16be", "Read"), ("u16be", "u16le", "Read"),
                            ("Wire n:word", "Wire n:word m:word", "Layout"),
                            ("ready n data", "ready n", "Layout"),
                            ("edit worker:Self", "edit state:Self", "Bind")]:
        body.write_text(source.replace(old, new))
        invoke(app, error=name + ".template changed")
    body.write_text("type Spare = u8\nfn service<T>():word => 99\n" + source.replace("Hint = word", "Hint = u8"))
    archive = work / "invoice.vpkg"
    invoke(lib, "pack", "-o", archive)
    for name in ("Set", "Send", "Inspect", "Read"):
        assert invoke(archive, "contract", "--entry", name) == {name: promise[name]}

    # With a marked binder, the bare application names the literal worker.
    literal = body.read_text().replace("for service in", "for {service} in")
    literal = literal.replace("deliver,quote,service", "deliver,Local,service")
    body.write_text(literal)
    (lib / "api.json").write_text(json.dumps(invoke(lib, "contract")))
    body.write_text(literal.replace("units:word=0", "units:word=3"))
    assert invoke(app, "run", "--entry", "main")["result"] == 141


def callback_layout_promises(work):
    source = """bytefields Three_Book 7 tag:u8@0
bytefields Other 2 tag:u8@0
pub fragment Give(place dst,syntax write)
  expand write(dst,Three)
"""
    consumer = """pub import shelf (Give)
bytefields Three_Book 9 tag:u8@0
fragment Write(place dst,syntax name)
  dst.u8[{name}_Book.extent] = 71
pub fragment Store(place dst)
  expand Give(dst,Write)
pub fn run(edit data:mutbytes)
  expand Store(data)
"""
    whole = source.replace("dst,Three)", "dst,Three_Book)")
    default = source.replace("syntax write)", "syntax write,syntax item=Three_Book)").replace(
        "dst,Three)", "dst,item)")
    receive = consumer.replace("{name}_Book", "{name}")
    known = source.replace("syntax write", "syntax write=Write") + """fragment Write(place dst,syntax name)
  dst.u8[{name}_Book.extent] = 71
"""
    cases = {"known": (known, consumer.replace("Give(dst,Write)", "Give(dst)"), "Give"),
             "prefix": (source, consumer, "Give"), "consumer": (source, consumer, "Store"),
             "whole": (whole, receive, "Give"), "default": (default, receive, "Give")}
    for case, (provider, client, entry) in cases.items():
        folder = work / f"callback-layout-{case}"
        folder.mkdir()
        shelf = package(folder, "shelf", provider)
        shop = package(folder, "shop", client, "shelf")
        config = shop / "vive.toml"
        direct = config.read_text().replace("[package]", '[package]\ncontract="api.json"')
        packed = direct.replace('shelf="../shelf"', 'shelf={artifact="../shelf.vpkg"}')
        pins = {}
        # Original, unrelated edit, changed layout, renewal, revert, original approval.
        edits = [(7, 2, 7), (7, 3, 7), (4, 2, 7), (4, 2, 4), (7, 2, 4), (7, 2, 7)]
        for stage, (size, spare, approval) in enumerate(edits):
            body = provider.replace("Book 7", f"Book {size}").replace("Other 2", f"Other {spare}")
            (shelf / "lib.vive").write_text(body)
            invoke(shelf, "pack", "-o", folder / "shelf.vpkg")
            if approval not in pins:
                contract = invoke(shop, "contract", "--entry", entry)
                assert contract[entry]["template"]
                pins[approval] = json.dumps(contract)
            (shop / "api.json").write_text(pins[approval])
            output = [0] * 10
            output[size] = 71
            refusal = entry + ".template changed" if case != "prefix" and size != approval else None
            for route, manifest in enumerate((direct, packed)):
                config.write_text(manifest)
                for cache in ("warm", f"cold-{stage}-{route}"):
                    result = invoke(shop, "run", "--entry", "run", "--inputs", "hex:" + "00" * 10,
                                    cache=cache, error=refusal)
                    if refusal is None:
                        assert result["mutableBytes"] == [output]


def selected_domain_bound(work):
    source = """domain Charge_1 = 0..=12
domain Local = 0..=13
pub fragment Store(place dst,syntax value,syntax K=0)
  dst.u8[1] = u8(Local(word(Charge_{(K+1)}(value))))
"""
    work = work / "selected-domain"
    work.mkdir()
    rates = package(work, "rates", source)
    client = package(work, "shop", """pub import rates (Store)
domain Charge_1 = 0..=99
pub fn run(edit data:mutbytes,n:word)
  data.u8[0] = 91
  expand Store(data,n)
""", "rates")
    body = rates / "lib.vive"
    arguments = ("run", "--entry", "run", "--inputs", "hex:0000", "13")
    raised = source.replace("Charge_1 = 0..=12", "Charge_1 = 0..=13")
    out_of_range = {"status": "err", "result": None, "mutableBytes": [[91, 0]]}
    stored = {"status": "ok", "result": [], "mutableBytes": [[91, 13]]}
    pins = {}
    for contents, expected in ((source, out_of_range), (raised, stored)):
        body.write_text(contents)
        assert invoke(client, *arguments) == expected
        pins[contents] = json.dumps(invoke(client, "contract", "--entry", "Store"))

    manifest = client / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    grant = client / "api.json"
    grant.write_text(pins[source])
    invoke(client, *arguments, error="Store.template changed")
    grant.write_text(pins[raised])
    assert invoke(client, *arguments) == stored
    body.write_text(raised.replace("Local = 0..=13", "Local = 0..=12"))
    assert invoke(client, *arguments) == out_of_range
    body.write_text(source)
    invoke(client, *arguments, error="Store.template changed")
    grant.write_text(pins[source])
    assert invoke(client, *arguments) == out_of_range


def saved_template_dependencies(work):
    fixture = HERE.parent / "compatibility/1.0/local_rate"
    source = fixture.with_suffix(".vive").read_text()
    full = fixture.with_suffix(".json").read_text()
    prior = json.loads(full)
    del prior["LocalRate"]["template"]["constants"]["Fare_East_East::Price"]
    provider = package(work, "rates", source)
    client = package(work, "depot", """pub import rates (LocalRate)
instantiate LocalRate standard
pub fn result():word => standard()?
""", "rates")
    manifest = client / "vive.toml"
    direct = manifest.read_text().replace("[package]", '[package]\ncontract="api.json"')
    packed = direct.replace('rates="../rates"', 'rates={artifact="../rates.vpkg"}')
    for body, earlier, current in [(source, 9, 9),
                                   (source.replace("Base=2", "Base=3"), None, None),
                                   (source.replace("Price=7", "Price=8"), 10, None)]:
        (provider / "lib.vive").write_text(body)
        invoke(provider, "pack", "-o", work / "rates.vpkg")
        for config in (direct, packed):
            manifest.write_text(config)
            for pin, expected in [(json.dumps(prior), earlier), (full, current)]:
                (client / "api.json").write_text(pin)
                if expected is None:
                    invoke(client, error="LocalRate.template changed")
                else:
                    assert invoke(client, "run", "--entry", "result")["result"] == expected

    base = """table Price_A u8 offsets Ends u8
  2 3
pub fragment Rate(place out, syntax quote, syntax key=A)
  expand quote(out,Price_{key})
"""
    prices = package(work, "prices", base)
    payer = package(work, "payer", """import prices (Rate)
fragment Sum(place out, syntax t)
  sum := 0
  for v in t.rows[0]
    sum +%= v
  out = sum
pub fn fee() -> n:word
  expand Rate(n,Sum)
""", "prices")
    (prices / "api.json").write_text(json.dumps(invoke(prices, "contract", "--entry", "Rate")))
    config = prices / "vive.toml"
    config.write_text(config.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = prices / "lib.vive"
    body.write_text(base + "table Price_B u8 offsets Stops u8\n  7 8\n")
    assert invoke(payer, "run", "--entry", "fee")["result"] == 5
    body.write_text(base.replace(" offsets Ends u8", ""))
    invoke(payer, error="Rate.template changed")


def integer_bounds(work):
    source = """pub fn step<T:integer>(x:T):T => x + 1
pub fn select<T:integer>(flag:bool):T => if flag then 3 else 9
fn test<T:integer>(n:T):word => if n == 1 then 1 else 0
fn dispatch<T>(n:T):word => test(n)?
fn real(n:f64):word => 0
bind dispatch<f64> real
fn wrapped<T>(n:T):word => dispatch(n)?
fn special(n:word):word => 0
bind wrapped<word> special
pub fn inspect<T>(n:T):word => wrapped(n)?
fn pair<T>(a b:T):word => 1
pub fn ranked<O:ord>(n:O):word => 0
pub fn keyed<K:key>(n:K):word => 0
pub fn tally<N:integer,F:float,T>(n:N, f:F, x:T):word => 2
"""
    lib = package(work, "integers", source)
    interface = invoke(lib, "interface")
    inspect = "proc/" + next(iter(interface["modules"].values()))["core"]["inspect"]
    (lib / "api.json").write_text(json.dumps(invoke(lib, "contract")))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = lib / "lib.vive"
    # Every carrier holds 2. Every interval containing 3 and 9 holds 5.
    body.write_text(source.replace("+ 1", "+ 2").replace("if flag then 3 else 9", "5")
                    .replace("== 1", "== 2").replace("=> 2", "=> pair(n,n)? +% pair(f,f)?"))
    invoke(lib)
    body.write_text(source.replace("(n:K):word => 0", "(n:K):word => ranked(n)?")
                    .replace("=> 2", "=> keyed(n)? +% 2"))
    invoke(lib)
    for before, after, entry in (("+ 1", "+ 128", "step"), ("+ 1", "+% 1", "step"),
                                 ("3 else 9", "2 else 9", "select"), ("== 1", "== 128", "inspect"),
                                 ("=> 2", "=> pair(x,x)?", "tally"), ("O:ord", "O:key", "ranked")):
        body.write_text(source.replace(before, after))
        invoke(lib, error=f"{entry}.requires now needs")

    # Bypassing the inner selection excludes f64. Restoring it adds a valid caller.
    body.write_text(source.replace("=> dispatch(n)?", "=> test(n)?"))
    invoke(lib, error="inspect.requires now needs")
    (lib / "api.json").write_text(json.dumps(invoke(lib, "contract")))
    assert invoke(lib, "interface")["contracts"][inspect] != interface["contracts"][inspect]
    body.write_text(source)
    invoke(lib)


def imported_result(work):
    caller = package(work, "wrong_result", """import std.words as Search
import std.words (Option as Slot)
pub variant Other = Some item:word | None derive copy forget
pub fn bad(data:span, key:word):Other => Search.find(data, key)?
""")
    with (caller / "vive.toml").open("a") as manifest:
        manifest.write('std={modules=["words"]}\n')
    invoke(caller, error="requires std@1/words.Option<word>")
    proc = subprocess.run([ROOT/"vive", "run", caller/"lib.vive", "--entry", "bad"], capture_output=True)
    assert proc.returncode == 2, proc
    diagnostic = json.loads(proc.stderr)["diagnostic"]
    assert diagnostic["line"] == 4 and "requires Slot<word>" in diagnostic["message"], diagnostic


def dependency_language(work):
    manifest = package(work, "codec", "") / "vive.toml"
    package(work, "adapter", "", "codec")
    client = package(work, "consumer", "", "adapter")
    source = '[package]\nname="codec"\nversion="7"\nlanguage="1"\nmin_compiler="1.0.0"\n'
    manifest.write_text(source)
    if tomllib.loads((ROOT / "core/lakefile.toml").read_text())["version"].startswith("0."):
        assert str(manifest) in invoke(client, error="requires Vive 1.0.0")
        manifest.write_text(source.removesuffix('min_compiler="1.0.0"\n'))
    assert "codec@7" in invoke(client)["packages"]
    # A warm build must still check each dependency's requirements.
    for changed, error in (
        (source.replace('language="1"', ''), "missing package.language"),
        (source.replace('language="1"', 'language="2"'), "unsupported package.language"),
        (source.replace("1.0.0", "1.9999.0"), "requires Vive 1.9999.0"),
    ):
        manifest.write_text(changed)
        assert str(manifest) in invoke(client, error=error)


def reexport_scope(work):
    """An unrelated addition keeps its scope. Redirecting the same alias rebinds callers."""
    package(work, "one", "pub fn read():word => 7\n", module="m")
    other = package(work, "two", "", module="m")
    bridge = package(work, "bridge", "pub import one.m (read as get)\n", "one", "two")
    root = package(work, "client", "import bridge (get)\npub fn test():word => get()?\n", "bridge")
    args = ("run", "--entry", "test")
    assert invoke(root, *args)["result"] == 7
    (other / "lib.vive").write_text("pub fn read():word => 19\n")
    assert invoke(root, *args)["result"] == 7
    (bridge / "lib.vive").write_text("pub import two.m (read as get)\n")
    for cache in ("cache", "cold"):
        assert invoke(root, *args, cache=cache)["result"] == 19


def private_call_defaults(work):
    source = """fn amount(n:word=7):word => n
pub fragment Give(place dst, syntax take=amount)
  dst = take()?
"""
    worker = package(work, "price", source) / "lib.vive"
    client = package(work, "client", """import price (Give)
fn amount(n:word=19):word => n
pub fn test():word
  dst := 0
  expand Give(dst)
  return dst
""", "price")
    args = ("run", "--entry", "test")
    assert invoke(client, *args)["result"] == 7
    worker.write_text(source.replace("=7", "=8"))
    for cache in ("cache", "cold"):
        assert invoke(client, *args, cache=cache)["result"] == 8
    worker.write_text(source.replace("=7", ""))
    invoke(client, error="amount expects 1 inputs")


def interface_reexports(work):
    """A type brings its methods. A fragment keeps its private expansion scope."""
    provider = package(work, "steps", """pub record Box n:word derive copy forget
pub fn Box_read(row:Box):word => row.n
fn Box_hide(row:Box):word => row.n
pub type Alias = Box
pub fn Alias_read(row:Alias):word => 99
record Secret n:word
pub fn extra():word => 17
pub interface Fetch
  fn get(edit self:Self) -> value:word
fragment Finish(n)
  return n +% 1
pub fragment Next(n) local action
  action:Fetch := fn
    expand Finish(n)
  using action
  return Fetch.get(edit action)?
""")
    api = package(work, "step_api", "pub import steps (Box as Item, Next as Step)\n", "steps")
    caller = package(work, "step_user", """import step_api (Item, Step)
interface Fetch
  fn unrelated(edit self:Self)
pub fn advance(n:word):word
  box := Item(n)
  expand Step(box.read()?)
""", "step_api")
    report = invoke(api, "interface")
    module, = report["modules"].values()
    item, step = module["nominals"]["Item"], module["templates"]["Step"]
    read = module["inherent"][item]["read"]
    public = {k for k in report["contracts"] if k.startswith(("proc/", "type/", "template/"))}
    assert public == {"proc/" + read, "type/" + item, "template/" + step}
    args = ("run", "--entry", "advance", "--inputs", "4")
    assert invoke(caller, *args)["result"] == 5
    (api / "lib.vive").write_text("pub import steps (Alias as Item, Next as Step)\n")
    report = invoke(api, "interface")
    module, = report["modules"].values()
    assert module["inherent"][module["nominals"]["Item"]]["read"] == read
    assert invoke(caller, *args)["result"] == 5
    body = provider / "lib.vive"
    body.write_text(body.read_text().replace("pub record Box", "record Box"))
    report = invoke(api, "interface")
    module, = report["modules"].values()
    assert module["inherent"][module["nominals"]["Item"]] == {"read": read}
    assert invoke(caller, *args)["result"] == 5
    archive = work / "step_api.vpkg"
    invoke(api, "pack", "--body", "*", "-o", archive)
    assert invoke(archive, "interface") == report
    manifest = caller / "vive.toml"
    manifest.write_text(manifest.read_text().replace('"../step_api"', '{artifact="../step_api.vpkg"}'))
    assert invoke(caller, *args)["result"] == 5
    (caller / "lib.vive").write_text("import step_api (Item)\npub fn bad(row:Item):word => row\n")
    invoke(caller, error="expected word, found steps@1/lib.vive::Box")


def forwarded_role(work):
    provider = package(work, "labels", "pub fn select(x:word):word\n  return x\n", module="api")
    caller = package(work, "forwarded", "import labels.api as m\n"
                     "pub fn pick(x:word, y:word):word\n  return m.select(..)?\n", "labels", module="main")
    args = ("run", "--entry", "main.pick", "--inputs", "11", "22")
    assert invoke(caller, *args)["result"] == 11
    (provider / "lib.vive").write_text("pub fn select(y:word):word\n  return y\n")
    for cache in ("cache", "cold"):
        assert invoke(caller, *args, cache=cache)["result"] == 22
    (provider / "lib.vive").write_text("pub fn select(edit y:word):word\n  return y\n")
    invoke(caller, error="edit y")


def forwarded_scalar(work):
    source = """proc bridge<T>(ctx:T,other:T) ok = err =
  return ok
end
pub proc hold(ctx:word,other:word) ok = err =
  call bridge<word> ctx other ?
  return ok
end
"""
    client = """import scalars as p
pub proc watch(read ctx:word,other:word) ok = err =
  call p.hold ctx other ?
  return ok
end
"""
    lib = package(work, "scalars", source)
    app = package(work, "caller", client, "scalars")
    packed = package(work, "reader", client)
    with (packed / "vive.toml").open("a") as f:
        f.write('scalars={artifact="../scalars.vpkg"}\n[native]\ntrust=["scalars@1/lib.vive"]\n')
    # Both concrete workers forward a scalar only in an unused block.
    # Reading the second scalar would also require an invalid owner loan.
    dormant = OWNER_LOAN + DORMANT_BRIDGE + """pub proc hold(ctx:word,other:word) ok = err =
  call bridge<word,word> ctx ?
  call bridge<destinations<word>,word> other ?
  return ok
end
"""
    swap = "  locals temp:T\n  move ctx temp\n  move other ctx\n  move temp other\n"
    changed = source.replace("  return ok", swap + "  return ok", 1)

    def verify(body, error=None):
        (lib / "lib.vive").write_text(body)
        invoke(app, error=error)
        invoke(lib, "pack", "--no-summaries", "-o", str(work / "scalars.vpkg"))
        invoke(packed, error=error)

    verify(source)
    verify(changed, "requires edit")
    verify(dormant)
    for reader in (app, packed):
        (reader / "lib.vive").write_text(client.replace("p.hold ctx other", "p.hold other ctx"))
        invoke(reader, error="requires edit")

    # A word retained by the ABI still needs the scalar grant. An
    # alternative that moves the word defeats the general proof, so
    # checking the second argument now reaches the illegal owner loan.
    fixed = dormant.replace("ctx:U", "ctx:word")
    alternate = """proc alternate(read m:Maybe<word>,ctx:word) ok = err =
  locals temp:word
  move ctx temp
  move temp ctx
  return ok
end
bind inspect<word,word> alternate
"""

    def checks_other():
        api = [ROOT / "vive", "api", lib / "lib.vive", "--entry", "hold"]
        hold = json.loads(subprocess.check_output(api))["functions"][0]
        return any({"input": 1} in row["ifChecked"] for row in hold.get("bodyConditionalReads", []))

    assert checks_other()
    verify(fixed)
    # A general grant for the known word avoids instantiating the loan.
    assert not checks_other()
    verify(fixed + alternate, "requires edit")

    # An unmarked relay may still pass a retained word by value. Packing
    # it must not grant a third caller permission to read that word.
    relay = packed / "lib.vive"
    swapped = relay.read_text()
    relay.write_text(swapped.replace("read ctx:", "ctx:"))
    invoke(packed, "pack", "--no-summaries", "-o", work / "reader.vpkg")
    relay.write_text(swapped)
    with zipfile.ZipFile(work / "reader.vpkg") as archive:
        members = json.loads(archive.read("interface.json"))["members"]
    abi = next(m["abi"] for m in members if m["signature"]["sourceName"] == "watch")
    assert 0 in abi["retained"] and 0 not in abi["readOnly"]
    outer = package(work, "outer", client.replace("scalars", "reader").replace("p.hold", "p.watch"))
    with (outer / "vive.toml").open("a") as f:
        f.write('reader={artifact="../reader.vpkg"}\n[native]\ntrust=["reader@1/lib.vive","scalars@1/lib.vive"]\n')
    invoke(outer, error="input 'ctx' requires edit")

    # The bare read formal has the same general permission at a word.
    declared = dormant.replace("read m:Maybe<T>,ctx:U", "read m:Maybe<T>,read ctx:U")
    verify(declared)
    assert not checks_other()
    # Check both substitutions in one file without an imported ABI.
    generic = declared.replace("hold(ctx:word,other:word)", "hold<V>(ctx:word,other:V)")
    generic = generic.replace("bridge<destinations<word>,word>", "bridge<destinations<word>,V>")
    joined = work / "joined.vive"
    watch = (app / "lib.vive").read_text().split("\n", 1)[1]
    for ty in ("word", "destinations<word>"):
        caller = watch.replace("ctx:word", f"ctx:{ty}").replace("p.hold", f"hold<{ty}>")
        joined.write_text(generic + caller)
        result = subprocess.run([ROOT / "vive", "check", joined], capture_output=True, text=True)
        if ty == "word":
            assert result.returncode == 0, result.stderr
        else:
            assert result.returncode and "requires edit" in result.stderr, result.stderr

    # Borrowing a word can require an address while still granting its read.
    borrow = "  locals r:ref<T>\n  ref.local r other\n  drop r\n"
    verify(source.replace("  return ok", borrow + "  return ok", 1))


def exclusive_defaults(work):
    source = """pub fn quantity(edit child:mutslice<word>, n:word=7):word
  return n
pub fn paired(edit left right:mutslice<word>, n:word=7):word
  return n
pub fn measured(edit left right:mutslice<word>, n:word) -> value:word ! code:word
  if left.len == 0 fail n
  return right.len
pub fn add(edit left right:mutslice<f32>)
  left[0] = left[0] + right[0]
"""
    provider = package(work, "quantity", source, module="api")
    caller = package(work, "split", """import quantity.api as m
pub import quantity.api (add as sum)
pub fn nested(edit left right:mutslice<word>) -> out:word
  n := m.quantity(edit left)?
  out = match try m.measured(edit right, edit left, n)
    err(code) => code
    ok(length) => length
pub fn test() -> out:word
  using data:buffer<word> := ..0
  split.call(nested, data, 0, out)?
""", "quantity", module="main")
    window = package(work, "window", """import quantity.api as m
pub fn test():word
  using data:buffer<word> := ..0
  return m.quantity(edit data[..])?
pub fn pair():word
  using data:buffer<word> := ..0
  return m.paired(edit data[..], edit data[..])?
""", "quantity", module="main")
    args = ("run", "--entry", "main.test")
    assert invoke(caller, *args)["result"] == invoke(window, *args)["result"] == 7
    assert invoke(window, "run", "--entry", "main.pair")["result"] == 7
    (provider / "lib.vive").write_text(source.replace("word=7", "word=8"))
    assert invoke(caller, *args)["result"] == 8
    archive = work / "quantity.vpkg"
    invoke(provider, "pack", "--no-summaries", "-o", archive)
    for lib in (provider, archive):
        sig, = invoke(lib, "signature", "--entry", "api.quantity")["signatures"]
        child, count = sig["parameters"]
        assert child["mode"] == "edit" and count["default"] == "8"
        offer = invoke(lib, "contract", "--entry", "api.quantity")["api.quantity"]
        assert offer["readOnly"] == [1] and offer["frame"]["logical"]["defaults"] == [["n", 8]]
    for client in (caller, window):
        manifest = client / "vive.toml"
        manifest.write_text(manifest.read_text().replace('"../quantity"', '{artifact="../quantity.vpkg"}'))
        assert invoke(client, *args)["result"] == 8
    assert invoke(window, "run", "--entry", "main.pair")["result"] == 8
    for lib, name in [(provider, "api.add"), (caller, "main.sum")]:
        assert invoke(lib, "interface")["requires_default_fp"] == [name]
        root, = invoke(lib, "calls", "--entry", name)["roots"]
        details = invoke(lib, "inspect", "--entry", name)
        assert details["worker"] == root and details["default_fp_path"][-1]["procedure"] == "api.add"


def shared_numeric_predicate(work):
    """Two modules instantiate the same integer comparison at the same nominal type."""
    pkg = package(work, "compare", """pub domain Digit = 0..=9
pub fn less<T:integer>(a:T, b:T):bool => a < b
pub fn below(a:Digit, b:Digit):bool => less(a, b)?
""", module="order")
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('[[module]]\nname="range"\nsources=["range.vive"]\n')
    (pkg / "range.vive").write_text("""import order as o
pub fn inside(x:o.Digit):bool => o.less(2, x)? && o.below(x, 7)?
""")
    args = ("run", "--entry", "range.inside", "--inputs")
    assert invoke(pkg, *args, "4")["result"] == 1
    assert invoke(pkg, *args, "2")["result"] == 0


def physical_import_qualifiers(work):
    """Local modules and files share an alias scope, including explicitly selected names."""
    pkg = package(work, "ports", "pub fn value():word => 7\n", module="low")
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('[[module]]\nname="high"\nsources=["high.vive"]\n'
                       '[[module]]\nname="reader"\nsources=["reader.vive","peer.vive"]\n')
    (pkg / "high.vive").write_text("pub fn value():word => 42\n")
    (pkg / "peer.vive").write_text("pub fn pick(x:word):word => x +% 50\n")
    caller = pkg / "reader.vive"
    body = "pub fn get():word => p.value()?\n"
    caller.write_text("import low as p\n" + body)
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 7
    (pkg / "disk.vive").write_text("""pub record Cell n:word derive copy forget
pub fn value():word => 17
pub fn pick(x:word):word => x +% 2
""")
    for target in ("low", '"disk.vive"'):
        caller.write_text(f"import {target} as p\nimport high as `p`\n" + body)
        invoke(pkg, error="duplicate import qualifier 'p'")
    caller.write_text('import "disk.vive" as `my-data` (value)\n'
                      'pub fn get():word\n  cell := `my-data`.Cell(value()?)\n  return cell.n\n')
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 17
    caller.write_text('import "disk.vive" as d\npub fn get():word => pick(1)? +% d.pick(1)?\n')
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 54


def qualifier_and_local_value(work):
    package(work, "pairs", """pub record Pair a b:word derive copy forget
pub fn next(n:word):word => n
""")
    client = package(work, "pair_client", """import pairs as p
pub fn read(n:word):word
  p := p.Pair(n, 2)
  return p.next(p.a)?
""", "pairs")
    assert invoke(client, "run", "--entry", "read", "--inputs", "5")["result"] == 5


def dotted_modules(work):
    package(work, "alpha", "pub fn read():word => 17\n", module="x")
    package(work, "beta", "pub fn read():word => 3\n", module="alpha.x")
    nested = package(work, "beta.alpha", "pub fn read():word => 50\n", module="z")
    client = package(work, "qualified", """import alpha.x
import beta.alpha.x as other
pub fn both():word => x.read()? + other.read()?
""", "alpha", "beta")
    manifest = client / "vive.toml"
    first = manifest.read_text()
    manifest.write_text(first + '"beta.alpha"="../beta.alpha"\n')
    args = ("run", "--entry", "both")
    assert invoke(client, *args)["result"] == 20
    # Adding x introduces a second origin for beta.alpha.x.
    with (nested / "vive.toml").open("a") as spec:
        spec.write('[[module]]\nname="x"\nsources=["new.vive"]\n')
    (nested / "new.vive").write_text("pub fn read():word => 99\n")
    for cache in ("cache", "cold"):
        invoke(client, cache=cache, error="ambiguous imported module 'beta.alpha.x'")
    manifest.write_text(first + 'other={package="beta.alpha", path="../beta.alpha"}\n')
    assert invoke(client, *args)["result"] == 20


def policy_diamond(work):
    methods = """pub method pick<T> in r:ref<T> x:word out?:word ok = out err =
pub proc apply<T> in r:ref<T> x:word out?:word ok = out err =
  call pick<T> r x out ?
  return ok
end
"""
    package(work, "methods", methods)
    for side in ("Left", "Right"):
        body = f"""import methods (pick)
pub record {side} derive forget
proc choose in r:ref<{side}> x:word out?:word ok = out err =
  set out x
  return ok
end
bind pick<{side}> choose
"""
        package(work, side, body, "methods")
    joint = package(work, "joint", "pub import Right as r (Right)\npub import methods (pick)\n",
                    "Left", "Right", "methods")
    (_, pick), = invoke(joint, "interface")["contracts"]["bindings"]
    assert len(pick["targets"]) == 2
    pkg = package(work, "caller", """import joint (Right)
import methods (apply)
pub proc forward in x:word out?:word ok = out err =
  locals p:Right r:ref<Right>
  pack p
  ref.local r p
  call apply<Right> r x out else refused
  drop r
  drop p
  return ok
refused:
  drop r
  drop p
  return err
end
""", "joint", "Left", "methods")
    assert invoke(pkg, "run", "--entry", "forward", "--inputs", "7")["result"] == 7
    for side in ("Left", "Right"):
        source = work / side / "lib.vive"
        source.write_text(source.read_text().replace("choose", "increment").replace("set out x", "add out x 1"))
        changed = invoke(pkg)
        assert ("caller@1" in changed["admitted_packages"]) == (side == "Right"), changed
    assert invoke(pkg, "run", "--entry", "forward", "--inputs", "7")["result"] == 8

    # The joint package publishes both choices even though this caller uses only Right.
    (joint / "both.json").write_text(json.dumps(invoke(joint, "contract", "--entry", "pick")))
    manifest = joint / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="both.json"'))
    invoke(joint)
    left = work / "Left" / "lib.vive"
    left.write_text(left.read_text().replace("bind pick<Left> increment", ""))
    invoke(joint, error="pick.bindings changed")


def open_receiver(work):
    exact = "bind finish<Policy,Ticket> settle\n"
    declarations, _, _ = (METHODS / "receiver.vive").read_text().partition(exact)
    lib = package(work, "receiver", declarations)
    mid = package(work, "mid", """import receiver (Policy, finish)
pub proc relay<T> in p:ref<Policy> item:T result?:word ok p result err p
  call finish<Policy,T> p item result ?
  return ok
end
pub proc use in p:ref<Policy> item:word result?:word ok p result err p
  call relay<word> p item result ?
  return ok
end
""", "receiver")
    before = invoke(mid, "interface")
    # The word call keeps its target. The open relay can now settle Tickets
    # through an exact implementation, so its inferred obligations change.
    (lib / "lib.vive").write_text(declarations + exact)
    warm = invoke(mid, "interface")
    assert warm == invoke(mid, "interface", cache="cold")
    symbol = next(iter(warm["modules"].values()))["core"]["relay"]
    assert warm["contracts"]["proc/" + symbol] != before["contracts"]["proc/" + symbol]


def private_fault(work):
    # Risk already makes the generic potentially faulty. Changing an opaque
    # helper makes even Fast unsafe while the caller owns a Receipt.
    source = (METHODS / "callbacks.vive").read_text()
    source = source.replace("  call digest", "  call opaque ?\n  call digest")
    source += "proc opaque in - ok - err -\n  return ok\nend\n"
    vendor = package(work, "callbacks", source)
    app = package(work, "app", (HERE / "held-callback.vive").read_text(), "callbacks")
    invoke(app)
    (vendor / "lib.vive").write_text(source.removesuffix("  return ok\nend\n") + "  fault\nend\n")
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="has no implicit disposer")


def loan_clients(work, name, member, client, *, native=False):
    lib = package(work, name, "")
    app = package(work, "watcher", client, name)
    packed = package(work, "reader", client)
    with (packed / "vive.toml").open("a") as f:
        f.write(f'{name}={{artifact="../{name}.vpkg"}}\n')
        if native:
            f.write(f'[native]\ntrust=["{name}@1/lib.vive"]\n')

    def verify(body, error=None):
        (lib / "lib.vive").write_text(body)
        invoke(app, error=error)
        invoke(lib, "pack", "--no-summaries", "-o", work / f"{name}.vpkg")
        invoke(packed, cache="packed-cache", error=error)

    # Apply the same promise to the source and packed re-exports.
    manifests = {pkg: (pkg / "vive.toml").read_text() for pkg in (app, packed)}

    def pin(promise):
        for pkg, manifest in manifests.items():
            (pkg / "lib.vive").write_text(f"pub import {name} ({member})\n")
            (pkg / "vive.toml").write_text(manifest.replace("[package]", '[package]\ncontract="api.json"'))
            (pkg / "api.json").write_text(json.dumps({member: promise}))

    return verify, pin


def catalog_promises(work):
    source = """pub record Kind fee:word=17 derive copy forget
pub codes Kind columns weight:word
  First 3
  Second 5
pub table Kind
  columns limit:u16
  11
pub bytefields Header 4 tag:u8@0
bytefields Payload 4 stamp:u16be@1
pub fragment Send(place dst, syntax next, syntax field=Payload.stamp)
  expand next(dst,field)
packed P key:u16le
pub type Words = bytes<P>
"""
    data = package(work, "book", source)
    bridge = package(work, "labels", "pub import book (Kind as Code, Header as Packet, Words, Send)\n", "book")
    client = package(work, "reader", """import labels (Code, Packet, Words, Send)
fragment Write(place dst, syntax field)
  bytes.write dst field 513 ?
pub fn put(edit dst:mutbytes):word
  expand Send(dst,Write)
  return 1
pub fn key(xs:Words):word => word(xs.key[0])
pub fn caller():word
  row := Code()
  return row.fee +% Code::First +% Packet.extent +% Code::First.weight
""", "labels")
    promise = invoke(bridge, "contract")
    del promise["Code::limit"]
    (bridge / "api.json").write_text(json.dumps(promise))
    manifest = bridge / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = data / "lib.vive"
    body.write_text(source.replace("First 3", "First 9").replace("pub table Kind", "table Kind"))
    assert invoke(client, "run", "--entry", "caller")["result"] == 30
    body.write_text(source.replace("fee:word=17", "fee:word=27"))
    invoke(client, error="Code.type changed")
    body.write_text(source.replace("First 3\n  Second 5", "Second 5\n  First 3"))
    invoke(client, error="Code.codes changed")
    body.write_text(source)
    assert invoke(client, "run", "--entry", "put", "--inputs", "hex:ffffff")["mutableBytes"] == [[255, 2, 1]]
    body.write_text(source.replace("u16be@1", "u16le@2"))
    invoke(client, error="Send.template changed")
    body.write_text(source.replace("u8@0", "u8@1"))
    invoke(client, error="Packet.type changed")
    body.write_text(source.replace("u16le", "u16be"))
    invoke(client, error="Words.type changed")


def table_promises(work):
    source = """pub static table Fields
  left 2, right 3
pub table Amounts
  columns rate:u16
  7
pub table Rows u8 offsets starts u16
  "ABC"
"""
    lib = package(work, "prices", source)
    facade = package(work, "stats", "pub import prices (Amounts as Totals, Rows, Fields as Weights)\n", "prices")
    offers = invoke(facade, "contract")
    archive = work / "stats.vpkg"
    invoke(facade, "pack", "--no-summaries", "-o", archive)
    for key in ["Totals::rate", "Rows", "Weights"]:
        assert invoke(archive, "contract", "--entry", key) == {key: offers[key]}
    (facade / "api.json").write_text(json.dumps(offers))
    manifest = facade / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = lib / "lib.vive"
    body.write_text(source.replace("rate:u16\n  7", "rate:u16 rebate:u8\n  9 1"))
    invoke(facade)
    for before, after, error in [("rate:u16", "rate:u32", "Totals::rate.table changed"),
                                 ("left 2, right 3", "left 2", "Weights.table changed"),
                                 ("left 2, right 3", "left 2 0, right 3 0", "Weights.table changed"),
                                 ("starts u16", "starts u32", "Rows.table changed"),
                                 ("rate", "fee", "no public contract for Totals::rate")]:
        body.write_text(source.replace(before, after))
        invoke(facade, error=error)


def receiver_promises(work):
    source = """pub type Key<I> = word
pub record Box n:word derive copy forget
pub fn Box_read(self:Box):Key<u8> => self.n + 1
"""
    verify, pin = loan_clients(work, "sizes", "Box", "pub import sizes (Box)\n")
    verify(source)
    offer = invoke(work / "watcher", "contract", "--entry", "Box")["Box"]
    pin(offer)
    changed = source.replace("Key<u8>", "Key<u16>")
    verify(changed, "Box.methods.read.frame changed")
    verify(source.replace("pub fn", "fn"), "Box.methods.read is unknown")
    verify(source.replace("+ 1", "+% 1") + "pub fn Box_extra(self:Box):word => self.n\n")
    pin({"type": offer["type"]})
    verify(changed)


def applied_workers(work):
    header = "pub type Key<I> = word\ntype Small = Key<u8>\n"
    client = """import sizes as m
fn extent<I>(x:m.Key<I>,n:I):word => sizeof<I>()
pub fn main():word => extent(m.pick()?,0)?
"""
    verify, pin = loan_clients(work, "sizes", "pick", client)
    lib = work / "sizes"
    for result, field in [("Key<u8>", "frame"), ("Small", "referencedTypes"), ("word", "frame")]:
        source = header + f"pub fn pick():{result} => 1\n"
        (lib / "lib.vive").write_text(source)
        if result == "Key<u8>":
            assert invoke(work / "watcher", "run", "--entry", "main")["result"] == 1
        offer = invoke(lib, "contract", "--entry", "pick")["pick"]
        pin({field: offer[field]})
        verify(source)
        changed = source.replace("():word", "():Key<u8>").replace("u8", "u16")
        verify(changed, f"pick.{field} changed")

    # A shared declaration can get the applied alias from a different package.
    keys = package(work, "keys", "pub type Key<I> = word\n")
    lib = package(work, "sizes", "implements pick() => 1\n", keys.name, module="api")
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("sources=", 'interface="api.vive"\nsources='))
    app = package(work, "useSizes", client.replace("import sizes as", "import sizes.api as"), "sizes")
    for width, size in [("u8", 1), ("u16", 2)]:
        (lib / "api.vive").write_text(f"pub import keys (Key)\npub fn pick():Key<{width}>\n")
        assert invoke(app, "run", "--entry", "main")["result"] == size


def frame_promises(work):
    source = """type Width = u8
pub frame State n:word hidden:Width
  expose n
  state ready n hidden
"""
    client = "import frames (State)\npub proc tick(%State.ready)\n  n +%= 1\n"
    verify, pin = loan_clients(work, "frames", "State", client)
    verify(source)
    offer = invoke(work / "frames", "contract", "--entry", "State")["State"]
    pin(offer)
    verify(source.replace("hidden", "scratch").replace("ready n scratch", "ready scratch n"))
    for before, after in [("  expose n\n", ""), ("ready", "busy"), ("u8", "u16")]:
        verify(source.replace(before, after), "State.type changed")


def dormant_binding(work):
    provider = """method keep<T>(x:T) ok = err =
proc exact(x:word) ok = err =
  return ok
end
bind keep<word> exact
pub proc hold<X,T>(x:T) ok = err =
  return ok
unused:
  call keep<T> x ?
  return ok
end
"""
    client = """import words as p
pub proc watch<U>(read x:word) ok = err =
  call p.hold<U,word> x ?
  return ok
end
"""
    # U stays open, but the input check selects exact at word.
    verify, _ = loan_clients(work, "words", "hold", client, native=True)
    verify(provider)
    verify(provider.replace("  return ok", "  set x 23\n  return ok", 1), "requires edit")


def owner_promises(work):
    helper = """pub record Pair<A,B> left:A right:B
proc lend<A,B>(row:Pair<A,B>) ok = err =
  locals key:ref<A>
  ref.local key row.left
  drop key
  return ok
end
"""
    fixed = """pub proc hold(row:Pair<word,destinations<word>>) ok = err =
  call lend<word,destinations<word>> row ?
  return ok
end
"""
    generic = """pub proc via<U,V>(row:Pair<V,U>) ok = err =
  call lend<V,U> row ?
  return ok
end
"""
    client = """import pair as p
pub proc watch(read row:p.Pair<word,destinations<word>>) ok = err =
  call p.hold row ?
  return ok
end
"""
    source = helper + fixed + generic
    verify, pin = loan_clients(work, "pair", "via", client, native=True)
    moved = helper.replace("ref<A>", "ref<B>").replace("row.left", "row.right")
    verify(source)
    verify(moved + fixed + generic, "requires edit")

    # The left field uses V, the second type parameter of via<U,V>.
    pin({"ownerReads": [{"position": 0, "withoutDestinations": [1]}]})
    verify(source)
    verify(moved + fixed + generic, "via.ownerReads no longer preserves input 0")
    verify(source.replace("  ref.local key row.left\n  drop key\n", ""))

    # A mandatory private read restricts V even when the caller can edit.
    pin({"requires": [{"withoutDestinations": 1}]})
    via_edit = generic.replace("(row:", "(edit row:")
    for caller in (via_edit, via_edit.replace("<V,U>", "<V,destinations<U>>")):
        verify(helper.replace("(row:", "(read row:") + caller)
        verify(moved.replace("(row:", "(read row:") + caller, "via.requires now needs")


# The read preserves Empty, so case consumes m even when T has no disposer.
CALLBACK_DRIVER = """variant Maybe<T> = Empty | Full data:T
proc inspect<T>(read m:Maybe<T>,arg:word) ok = err =
  locals r:ref<Maybe<T>>
  ref.local r m
  drop r
  return ok
end
proc visit<T> in row:ref<word> arg:word value?:word ok = value err =
  locals m:Maybe<T>
  inject m Empty
  call inspect<T> m arg -> clear clear
clear:
  case m Empty -> done clear
done:
  ref.word value row
  return ok
end
extern c noescape fn request<T>(row:&word) -> value:word = visit_row via visit<word>
pub fn hold<T>(n:word):word => request<T>(&n)?
"""


def callback_reads(work):
    # The callback keeps its C signature when its private scratch type changes.
    source = CALLBACK_DRIVER
    lib = package(work, "driver", source)
    app = package(work, "observer", """import driver as p
pub fn watch(n:word):word => p.hold<destinations<word>>(n)?
""", "driver")
    invoke(app)
    baseline = invoke(lib, "contract", "--entry", "hold")
    (lib / "lib.vive").write_text(source.replace("via visit<word>", "via visit<T>"))
    invoke(app, error="requires edit")
    (lib / "api.json").write_text(json.dumps(baseline))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    invoke(lib, error="hold.requires now needs")


OWNER_LOAN = """variant Maybe<T> = Empty | Full data:T

proc inspect<T,U>(read m:Maybe<T>,ctx:U) ok = err =
  locals r:ref<Maybe<T>>
  ref.local r m
  drop r
  return ok
end

"""
DORMANT_BRIDGE = """proc bridge<T,U>(ctx:U) ok = err =
  locals m:Maybe<T>
  return ok
unused:
  inject m Empty
  call inspect<T,U> m ctx -> clear clear
clear:
  case m Empty -> done clear
done:
  return ok
end
"""


def plain_owners(work):
    owner = OWNER_LOAN + "pub record Token n:word\n"
    choices = """method keep<P,T,U>(read m:Maybe<T>,ctx:U) ok = err =
proc exact(read m:Maybe<word>,ctx:word) ok = err =
  return ok
end
bind keep<Token,_,_> inspect
bind keep<Token,word,word> exact
"""
    source = owner + choices + DORMANT_BRIDGE.replace("inspect<T,U>", "keep<Token,T,U>") + """pub proc via<T,U>(ctx:U) ok = err =
  return ok
unused:
  call bridge<T,U> ctx ?
  return ok
end
pub proc hold(ctx:Token) ok = err =
  call via<destinations<word>,Token> ctx ?
  return ok
end
"""
    client = """import tokens as p
pub proc watch<T>(read t:p.Token) ok = err =
  call p.hold t ?
  call p.via<word,p.Token> t ?
  return ok
end
"""
    # The chosen body preserves Token without checking the dormant loan of m.
    verify, pin = loan_clients(work, "tokens", "hold", client, native=True)

    def checks_inner():
        api = [ROOT / "vive", "api", work / "tokens/lib.vive", "--entry", "via"]
        site = json.loads(subprocess.check_output(api))["bindings"][0]["applications"][0]
        return [{"input": 0}] in site["checkedBy"]

    verify(source)
    assert not checks_inner()
    # An active call checks m once its enclosing worker is specialized.
    verify(source.replace("  return ok\nunused:\n  inject", "  inject"), "requires edit")
    assert checks_inner()
    pin({"ownerReads": [{"position": 0, "withoutDestinations": []}], "requires": []})
    verify(source)
    changed = source.replace("  locals r:ref<Maybe<T>>", "  locals r:ref<Maybe<T>> tmp:U\n  move ctx tmp\n  move tmp ctx")
    verify(changed, "hold.ownerReads no longer preserves input 0")

    def loan(t):
        return DORMANT_BRIDGE.replace("proc bridge", "pub proc hold").replace(
            "Maybe<T>", f"Maybe<{t}>").replace("inspect<T,U>", f"inspect<{t},U>")

    def checked(k):
        pin({"requires": [
            {"withoutDestinations": k, "ifChecked": [{"input": 0}, {kind: 1}]}
            for kind in ("scalar", "storage")
        ]})

    # A caller of inspect keeps its promise when an unused binding disappears.
    checked(0)
    direct = loan("T")
    verify(owner + choices + direct)
    verify(owner + direct)

    # A fixed destination excludes every substitution under these checks.
    fixed = owner + loan("destinations<word>")
    verify(fixed, "hold.requires now needs")
    checked(None)
    verify(fixed)
    verify(owner + direct)

    # One argument fills both roles. Its scalar case already satisfies the loan.
    shared = owner + loan("U")
    pin({"requires": [{"withoutDestinations": 1, "ifChecked": [{"input": 0}, {"storage": 1}]}]})
    verify(shared)
    # The old row excludes a stored destination in U when the input is checked.
    verify(owner.replace("ctx:U", "read ctx:U") + direct)
    verify(owner + direct, "hold.requires now needs")
    pin({"requires": []})
    verify(shared, "hold.requires now needs")


POSITIONAL_LOAN = OWNER_LOAN.replace("ctx:U", "ctx:Maybe<U>") + """proc hidden<T,U,V>(read ctx:Maybe<U>,read carry:Maybe<V>) ok = err =
  locals m:Maybe<T>
  return ok
unused:
  inject m Empty
  call inspect<T,U> m ctx -> clear clear
clear:
  case m Empty -> done clear
done:
  return ok
end

proc dormant<T,U,V>(read carry:Maybe<V>) ok = err =
  locals a:Maybe<U>
  return ok
unused:
  inject a Empty
  call hidden<T,U,V> a carry -> first first
first:
  case a Empty -> done first
done:
  return ok
end

pub proc hold<T,U,V>() ok = err =
  locals token:Maybe<V>
  inject token Empty
  call dormant<T,U,V> token -> clear clear
clear:
  case token Empty -> done clear
done:
  return ok
end
"""


def positional_loans(work):
    # Reviewing the forwarded carry reaches both private workers. Using
    # the other input adds a second type condition on that review.
    source = POSITIONAL_LOAN
    moved = source.replace("inspect<T,U> m ctx", "inspect<T,V> m carry")
    client = """import positions as p
pub proc watch() ok = err =
  call p.hold<destinations<word>,word,destinations<word>> ?
  return ok
end
"""
    verify, pin = loan_clients(work, "positions", "hold", client)
    verify(source)
    verify(moved, "requires edit")

    # Both U and V must store destinations before the read can constrain T.
    pin({"requires": [{"withoutDestinations": 0, "ifChecked": [{"storage": 1}, {"storage": 2}]}]})
    verify(source)
    verify(moved, "hold.requires now needs")

    # Checking only V covers a check of both. Executing the same calls
    # can expose the invalid loan even when V stores no destinations.
    pin({"requires": [{"withoutDestinations": 0, "ifChecked": [{"storage": 2}]}]})
    verify(source)
    verify(moved)
    active = source.replace("  return ok\nunused:\n", "")
    verify(active, "hold.requires now needs")
    pin({"requires": [{"withoutDestinations": 0}]})
    verify(active)
    verify(moved)


def dispatch_promises(work):
    lib = package(work, "decode", 'pub import "relay.vive" (Keys_one as first)\n')
    (lib / "relay.vive").write_text('pub import "detail.vive" (Inspect as Keys)\n')
    detail = lib / "detail.vive"
    source = """type N = u8
pub interface Inspect<T>
  fn one(self:Self):T
fn extract(n:word):N => N(n)?
impl Inspect<N> for word
  one = extract
"""
    detail.write_text(source)
    app = package(work, "next", """import decode (first)
pub fn main():word
  n:word := 255
  x := first(n)?
  return word(x +% 1)
""", "decode")
    pin = invoke(lib, "contract", "--entry", "first")
    spec = lib / "choices.json"
    spec.write_text(json.dumps(pin))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="choices.json"'))
    detail.write_text(source.replace("extract", "parse"))
    assert invoke(app, "run", "--entry", "main")["result"] == 0
    detail.write_text(source.replace("u8", "u16"))
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="first.bindings changed")
    del pin["first"]["bindings"]
    spec.write_text(json.dumps(pin))
    assert invoke(app, "run", "--entry", "main")["result"] == 256


def export_promises(work):
    # No caller instantiates T. An edit can strengthen the open obligation
    # even when the result slots and present-day specializations agree.
    template = """pub proc compute<T> in x:ref<T> out?:word ok = out err =
  set out 42
  return ok
end
"""
    lib = package(work, "stable", template)
    app = package(work, "downstream", "", "stable")
    baseline = invoke(lib, "contract")
    spec = lib / "promises.json"
    spec.write_text(json.dumps(baseline))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="promises.json"'))
    invoke(app)
    (lib / "lib.vive").write_text(template.replace("set out 42", "ref.hash out x"))
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="compute.requires now needs")
    newer = invoke(lib, "contract")
    spec.write_text(json.dumps(newer))
    invoke(app)
    # Changing just the ceiling must take effect on a fully warm cache.
    spec.write_text(json.dumps(baseline))
    invoke(app, error="compute.requires now needs")
    spec.write_text(json.dumps(newer))
    (lib / "lib.vive").write_text(template)
    invoke(app)
    artifact = work / "stable.vpkg"
    invoke(lib, "pack", "--no-summaries", "-o", str(artifact))
    assert invoke(artifact, "contract", "--entry", "compute") == baseline

    # An open policy for T cannot impose a requirement on U instead.
    source = """pub method pick<T> in out?:word ok out err -
pub proc choose<T,U> in out?:word ok out err -
  call pick<T> out ?
  return ok
end
"""
    (lib / "lib.vive").write_text(source)
    spec.write_text(json.dumps(invoke(lib, "contract", "--entry", "choose")))
    invoke(app)
    (lib / "lib.vive").write_text(source.replace("call pick<T>", "call pick<U>"))
    invoke(app, error="choose.requires now needs")

    # Both versions are well-typed. Only the original parent is promised.
    borrowed = """pub proc keep in a:ref<word> b:ref<word> out?:ref<word>@a ok = out err =
  borrow.place out a
  return ok
end
"""
    (lib / "lib.vive").write_text(borrowed)
    spec.write_text(json.dumps(invoke(lib, "contract")))
    invoke(app)
    (lib / "lib.vive").write_text(borrowed.replace("@a", "@b").replace("out a", "out b"))
    invoke(app, error="keep.frame changed")

    # A returned take and an edit leave exactly the same slots live on both exits.
    source = (HERE.parent / "compatibility/1.0/exit_promises.vive").read_text()
    body = lib / "lib.vive"
    body.write_text(source)
    frame = invoke(lib, "contract", "--entry", "confirm")["confirm"]["frame"]
    assert frame["logical"]["consumed"] == ["t"]
    pin = {"confirm": {"frame": frame}, "serial": {"ensures": ["withoutRefusal"]}}
    spec.write_text(json.dumps(pin))
    invoke(app)
    body.write_text(source.replace("take t:Ticket) -> t ! t", "edit t:Ticket)").replace("return move t", "return"))
    invoke(app, error="confirm.frame changed")

    # Overflow can refuse or fault without changing the refusal payload.
    checked = source.replace("+%", "+")
    body.write_text(checked)
    invoke(app, error='serial.ensures no longer provides "withoutRefusal"')
    body.write_text("arithmetic trap\n" + checked)
    invoke(app)
    pin["serial"]["ensures"].append("faultFree")
    spec.write_text(json.dumps(pin))
    invoke(app, error='serial.ensures no longer provides "faultFree"')

    # The caller grants edit access even when the body leaves the word unchanged.
    source = "pub fn observe(edit n:word) -> out:word => n\n"
    (lib / "lib.vive").write_text(source)
    spec.write_text(json.dumps(invoke(lib, "contract")))
    invoke(app)
    (lib / "lib.vive").write_text(source.replace("edit n", "n"))
    invoke(app, error="observe.frame changed")


def exposed_frame(work):
    provider = package(work, "layout", "pub frame Cell hidden:word n:word\n  expose n\npub fn spare():word => 0\n")
    source = "import layout (Cell)\npub proc bump(%Cell)\n  n +%= 1\n"
    buyer = package(work, "framed", source, "layout")
    invoke(provider, "pack", "--body", "*", "-o", work / "layout.vpkg")
    manifest = buyer / "vive.toml"
    manifest.write_text(manifest.read_text().replace('"../layout"', '{artifact="../layout.vpkg"}'))
    invoke(buyer)
    (buyer / "lib.vive").write_text(source.replace("n +%=", "hidden +%="))
    invoke(buyer, error="unknown place 'hidden'")
    (buyer / "lib.vive").write_text(source.replace("n +%= 1", "n = `(private field hidden)`"))
    invoke(buyer, error="unknown slot")


def review_shapes(work):
    source = """pub record Schema<T> value:T n:word=1 derive copy forget
pub fn Schema_count<T>(self:&Schema<T>):word => self.n
pub fn choose<T>(left:&Schema<T>, right:&Schema<T>, n:word=0) -> result:&T@left
  result = &left.value
pub fragment Copy(v, place dest)
  dest = v
"""
    request, report = work / "request", work / "report"
    request.write_text(json.dumps(dict(identity="review@1", directory=str(work), imports=[], providers=[],
                                       sources=["lib.vive"])))

    def capture(text):
        (work / "lib.vive").write_text(text)
        subprocess.run([ROOT/"core/.lake/build/bin/packageCore", "source-contract", request, report], check=True)
        return json.loads(report.read_bytes())

    old = capture(source)
    assert capture("fn helper(x:word):word\n  return x +% 17\n" + source) == old
    data = "pub codes Schema = Fee=7\npub static table Schema\n  Low 2\n"
    combined = capture(source + data)
    assert combined == capture(data + source)
    assert combined["types"] == old["types"]
    changed = capture(source.replace("word=1", "word=3").replace("word=0", "word=2")
                      .replace("@left", "@right").replace("&left.value", "&right.value") + "  ..body\n")
    before, after = (r["procedures"]["choose"]["frame"] for r in (old, changed))
    assert before["logical"]["defaults"] != after["logical"]["defaults"]
    assert before["slots"][-1]["from"] != after["slots"][-1]["from"]
    assert old["types"]["Schema"]["fieldDefaults"] != changed["types"]["Schema"]["fieldDefaults"]
    assert not old["templates"]["Copy"]["requires_body"] and changed["templates"]["Copy"]["requires_body"]

    serial = """fn value(n:word):word => n
pub fn spend(weights:bytes, n:word) !{spawn}
  guard n < 100
pub fn step<T>(weights:bytes, n:word) !{spawn}
  guard n < 100
bind step<word> spend
"""
    def workers(body):
        rows = capture(serial.replace("pub fn step", body + "pub fn step"))["procedures"]
        return rows["spend"], rows["step"]["bindings"]["targets"][0][1]

    for row in workers(""):
        assert not row["parallel"] and 0 in row["retained"]
    for row in workers("  invoke parallel value(n, a) | value(n, b) ?\n"):
        assert row["parallel"]
    for row in workers("  other:u8[5] := ..0\n  part:mutbytes := edit other[..]\n  save part 71\n"):
        assert 0 not in row["retained"]

    # Only the word override loses the captured slice. Forwarding the
    # caller's loan instead of a local one changes that caller's duty.
    relay = """fn spend(data:word[], n:word)
  guard (f64(n) + f64(n)).bits > 0
  aux:u8[5] := ..0
  part:mutbytes := edit aux[..]
  save part 71
fn step<T>(data:word[], n:word)
  guard n < 100
bind step<word> spend
pub fn hold<T>(weights:word[], n:word)
  row:word[1] := [17]
  local := row[..]
  step<T>(local,n)?
"""
    for actual in ("local", "weights"):
        published = capture(relay.replace("step<T>(local,n)", f"step<T>({actual},n)"))
        file = json.loads(subprocess.check_output([ROOT/"vive", "api", work/"lib.vive"]))
        binding, = file["bindings"]
        target = next(c for c in binding["choices"] if c["kind"] == "exact")
        assert "ambient" in target["bodyExcludes"] and target["bodyDescriptorWrites"] == [0]
        for caller in (binding, published["procedures"]["hold"]):
            call, = caller["applications"]
            duty = {"kind": "retained", "ifCaptured": 0, "position": 0}
            assert (duty in call.get("requires", [])) == (actual == "weights")

    frame = "pub frame Pool data:owner n:word old:vacant\n  expose n\n  state ready n data\npub fn spare():word => 0\n"
    layout = capture(frame)
    assert layout["frames"]["Pool"] == {
        "slots": ["owner", "word", "vacant"], "exposed": {"n": 1}, "states": {"ready": [0, 1]}}
    assert layout == capture(frame.replace("n data", "data n").replace("data", "private_slot"))
    assert layout != capture(frame.replace("ready n data", "ready n"))
    generated = "pub family PoolLayout\n" + "".join("  " + row for row in frame.splitlines(True)[:3])
    old = capture(generated)
    assert old == capture(generated.replace("n data", "data n"))
    assert old != capture(generated.replace("pub frame", "frame"))
    # The instantiating file can use every field of its generated layout.
    assert old != capture(generated.replace("data", "private_slot"))
    private = frame.replace("pub frame", "frame")
    borrowed = private + "pub signature Borrow(%Pool.ready)\n"
    captured = private + "pub family Use name\n  pub proc name(%Pool.ready)\n    return\n"
    (work / "pool.vive").write_text(borrowed)
    facade = capture("pub import pool (Borrow)\n")
    assert facade["frames"]["pool.vive::Pool"] == layout["frames"]["Pool"]
    for declaration in (frame, generated, borrowed, captured):
        typed = "type Key = u8\n" + declaration.replace("data:owner", "data:Key")
        old = capture(typed)
        assert old == capture(typed.replace("n data", "data n"))
        assert old["referencedTypes"] != capture(typed.replace("u8", "u16"))["referencedTypes"]

    typed = "type Key<I> = word\ntype Small = Key<u8>\n"
    for decl in ["pub fn size():Small => 1", "pub record Row key:Small derive copy forget"]:
        public = typed + decl + "\n"
        assert capture(public)["referencedTypes"] != capture(public.replace("u8", "u16"))["referencedTypes"]

    labels = 'pub family Labels name\n  table {name} u8 offsets starts u8\n    "a b"\n    ""\n'
    old = capture(labels)
    assert old != capture(labels.replace("starts", "bounds"))
    assert old != capture(labels.replace("a b", "a  b"))

    gate = "pub fragment Gate(n:word)\n  if n != 0 return n\n"
    exits = capture(gate)["templates"]
    assert exits == capture(gate.replace("n != 0", "(n !=\n    0)"))["templates"]
    assert exits == capture(gate.replace("return n", "return 7"))["templates"]
    for replacement in ("return n, 7", "fail"):
        assert exits != capture(gate.replace("return n", replacement))["templates"]
    arms = "pub fragment Gate(n:word)\n  match n\n    0 => return .(n)\n    _ => fail\n"
    reviewed = capture(arms)
    assert reviewed == capture(arms.replace("=> ", "=>\n      "))
    assert reviewed != capture(arms.replace("return .(n)", "fail"))
    condition = gate.replace("if n != 0", "if all [static for a in [0 0] => a] == n")
    assert capture(condition)["templates"]["Gate"]["exits"] == exits["Gate"]["exits"]
    column = "pub fragment Gate(syntax send)\n  send [static for a in [0 1] => a]\n"
    assert capture(column) == capture(column.replace("=> a]", "=> a +% 7]"))
    assert capture(column) != capture(column.replace("=> a]", "=> a], 4"))
    loop = "pub fragment Step(n:word, syntax sep)\n  match n\n    0 sep break\n    _ sep continue\n"
    supplied_loop = loop.replace("sep)", "sep, syntax when=while)").replace("match n", "when n")
    selected_loop = ("pub fragment Step(n:word, syntax actions=[while])\n"
                     "  static for op in actions\n    op n\n      0 => break\n      _ => continue\n")
    for body in (loop, supplied_loop, selected_loop):
        assert capture(body) != capture(body.replace("break", "continue"))
    selected = "pub fragment Gate(n:word, syntax sep=+, syntax send=if)\n  match n\n    0 sep send n\n    _ => fail\n"
    assert capture(selected) != capture(selected.replace("send n", "send n, 4"))
    action = "pub fragment Gate(n:word,syntax send,static live=0)\n  static if live == 1\n    static for op in [send]\n      if n == 0 op n\n  return 2\n"
    for body in (action, action.replace("[send]", "send")):
        assert capture(body) != capture(body.replace("op n", "op n, 4"))
    relay = ("pub fragment Gate(n:word,syntax acts)\n  static for op in acts\n    expand Inner(n,op)\n"
             "fragment Inner(n:word,syntax send)\n  if n == 0 send 3\n  fail\n")
    for body in (relay, relay.replace("n,op", "n,`op`")):
        assert capture(body) != capture(body.replace("send 3", "send 3, 4"))
    shadow = ("pub fragment Gate(n:word,syntax acts)\n  expand Pass(n,acts)\n"
              + relay.replace("pub fragment Gate(n:word,syntax acts)", "fragment Pass(n:word,syntax acts,syntax op=guard)"))
    assert capture(shadow) != capture(shadow.replace("send 3", "send 3, 4"))
    quote = ("codes F_A = Price=3\ncodes F_B = Price=6\npub fragment Gate(place dst,syntax actions=[B])\n"
             "  static for tag in actions\n    expand Charge(dst,`tag`)\n"
             "fragment Charge(place dst,syntax choice,fee:u8=F_{choice}::Price)\n  dst = word(fee)\n")
    assert capture(quote) != capture(quote.replace("Price=3", "Price=5"))
    fixed = "pub fragment Gate(n:word)\n  expand Inner(n,return)\n" + action.replace("pub fragment Gate", "fragment Inner")
    for dead in (action.replace("if live", "if 0"), fixed):
        assert capture(dead)["templates"]["Gate"] == capture(dead.replace("op n", "op n, 4"))["templates"]["Gate"]
    update = "pub fragment Gate(place dst,n:word,syntax handle=+,syntax send=if)\n  dst +%= n / 0 handle send 3\n"
    assert capture(update) != capture(update.replace("send 3", "send 3, 4"))
    compact = "pub fragment Count(n:word,syntax dst,syntax x)\n  match n\n    0 => ctz dst x\n"
    assert capture(compact) == capture(compact.replace("ctz dst x", "add dst x x"))
    keywords = "pub fragment Gate syntax x syntax test=if syntax op=return\n  test 0 == {x} {op} 7\n"
    assert capture(keywords)["templates"]["Gate"]["exits"] == [{"command": "op", "operands": 1}]
    operand = keywords.replace("{op} 7", "{op} {x} +% 1")
    assert capture(operand)["templates"]["Gate"]["exits"][0]["command"] == "op"
    shadow = "pub fragment Gate syntax x syntax op=guard\n  static for op in [return]\n    if x == 0 op 9\n"
    assert capture(shadow) != capture(shadow.replace("[return]", "[fail]").replace("op 9", "op"))
    required = keywords.replace("=if", "")
    assert capture(required) != capture(required.replace("{op} 7", "fail"))
    probe = "fn probe(x:word)\n  guard x == 0\npub fragment Gate syntax x\n  if try probe x\n    ..body\n"
    assert not capture(probe)["templates"]["Gate"].get("exits")
    predicate = "fn probe(a b c:word)\n  guard a == b\npub fragment Gate syntax x syntax y syntax z\n  if try probe x y z\n    return 3\n"
    assert capture(predicate)["templates"]["Gate"]["exits"] == [{"exit": "ok", "operands": 1}]
    supplied = predicate.replace("syntax z", "syntax z syntax test syntax call syntax target")
    for callee in ("probe", "target"):
        header = supplied.replace("if try probe", "test call " + callee)
        assert capture(header) != capture(header.replace("return 3", "fail"))
    typed = ("pub interface Work\n  fn apply(edit worker:Self)\nfn target():word => 1\n"
             "pub fragment Gate syntax id syntax mark syntax bind syntax make syntax target=Work\n"
             "  id mark target bind make\n    ..body\n")
    assert any(e.get("body") == "worker" for e in capture(typed)["templates"]["Gate"]["exits"])
    probe = work / "both.vive"
    probe.write_text("""import lib (Gate,Work)
pub fn run():word
  n := 0
  expand Gate(w,:, :=,fn)
    return
  using w
  Work.apply(edit w)?
  expand Gate(static,for,in,[first,last],cell)
    n +%= 1
  return n
""")
    assert json.loads(subprocess.check_output([ROOT/"vive", "run", probe, "--entry", "run"]))["result"] == 2
    guarded = typed.replace("target=Work", "target=Work syntax test=1")
    guarded = guarded.replace("  id mark", "  static if {test} == 1\n    id mark").replace("    ..body", "      ..body")
    guard_report = capture(guarded)["templates"]["Gate"]
    assert not guard_report.get("exits")
    assert any(e.get("body") == "worker" for e in guard_report["selections"][0]["exits"])
    recover = "pub fragment Gate syntax n syntax handle=or syntax send=return\n  got := 1 / {n} handle send 9\n"
    for handler in (recover, recover.replace("=or", "").replace("=return", "")):
        assert capture(handler)["templates"]["Gate"]["exits"] == [{"command": "send", "operands": 1}]
        ordered = handler + "  ..body\n"
        assert capture(ordered) != capture(ordered.replace("send 9", "send 3"))
    propagate = "pub fragment Gate syntax mark=?\n  got := 1 / 0 mark\n  ..body\n"
    assert capture(propagate) != capture(propagate.replace("/ 0", "/ 1"))
    inputs = "pub fragment Gate syntax a syntax b\n  got := a\n  ..body\n"
    assert capture(inputs) != capture(inputs.replace(":= a", ":= b"))
    values = inputs.replace("syntax ", "")
    assert capture(values) == capture(values.replace(":= a", ":= b"))
    automatic = """fn inc(edit n:word, by:word):word
  n = n +% by
  return n
pub fragment Gate place n
  by := 1
  unused := inc(..)
  if n == 1
    ..body
"""
    assert capture(automatic) != capture(automatic.replace("by := 1", "by := 2"))
    explicit = automatic.replace("inc(..)", "inc(edit n, 1)")
    assert capture(explicit) != capture(explicit.replace("edit n, 1", "edit n, 2"))
    relay = ("fragment Inner by\n  if by == 1\n    ..body\n"
             "pub fragment Gate syntax op=expand syntax args=..\n  by := 1\n  op Inner(args)\n    ..body\n")
    assert capture(relay) != capture(relay.replace("by := 1", "by := 2"))
    static = "pub fragment Gate syntax op=for\n  static {op} {i} in [1]\n    return 4\n"
    assert capture(static) != capture(static.replace("return 4", "fail"))
    for op in ("ret{tail}", "{head}r{tail}", "{head}{tail}"):
        branch = f"pub fragment Gate syntax n syntax head syntax tail\n  if n == 0 {op} 7\n"
        action = {"command": op} if op == "{head}{tail}" else {"exit": "ok"}
        assert capture(branch)["templates"]["Gate"]["exits"] == [dict(action, operands=1)]
    handler = "pub fragment Gate syntax n syntax letter=r\n  got := 1 / n o{letter} {letter}eturn 9\n  ..body\n"
    assert capture(handler) != capture(handler.replace("eturn 9", "eturn 3"))
    pair = gate.replace("return n", "return n n")
    assert capture(pair) == capture(pair.replace("return n n", "return n, n"))

    visit = """fragment Check(place x)
  guard x != 0
pub fragment Visit(place x)
  expand Check x
  ..body
"""
    original = capture(visit)
    assert original == capture(visit.replace("Check", "Other"))
    assert original != capture(visit.replace("x != 0", "x == 0"))
    assert original != capture(visit.replace("  expand Check x\n  ..body", "  ..body\n  expand Check x"))
    edits = "pub fragment Visit(syntax x)\n  while x != 0\n    ..body\n    {x} -%= 1\n"
    assert capture(edits) != capture(edits.replace("..body\n    {x} -%= 1", "{x} -%= 1\n    ..body"))

    select = """static table Choices
  1, 2
fragment Check(place x, place y)
  static for v in Choices
    if x == v
      ..body
pub fragment Visit(place a, place b)
  expand Check(a,b)
    ..body
"""
    original = capture(select)
    assert original != capture(select.replace("1, 2", "1, 3"))
    assert original != capture(select.replace("place x, place y", "place y, place x"))
    price = "codes Fee = Low=1\n" + visit.replace("x != 0", "x != Fee::Low")
    assert capture(price) != capture(price.replace("Low=1", "Low=2"))

    counts = "static table Choices\n  1, 2\npub fragment Visit\n  static for _ in Choices\n    ..body\n"
    assert capture(counts) != capture(counts.replace("1, 2", "1, 2, 2"))
    supplied = """static table Choices
  1 4, 2 5
pub fragment Visit syntax x syntax y syntax sep=in
  static for x y sep Choices
    ..body
"""
    assert capture(supplied) != capture(supplied.replace("1 4, 2 5", "2 5, 1 4"))
    literal = "pub fragment Visit(place x)\n  static for (a,b) in [(1,2),(3,4)]\n    x += a\n    ..body\n"
    assert capture(literal) == capture(literal.replace("[(1,2),(3,4)]", "[ (1,\n    2), (3, 4) ]"))
    assert capture(literal) == capture(literal.replace("[(1,2),(3,4)]", "[\n    (1,2),\n    (3,4),\n  ]"))
    chosen = "pub fragment Visit(place x,syntax head,syntax op,syntax sep)\n  head op {i} sep [1,3]\n    x += {i}\n    ..body\n"
    assert capture(chosen) == capture(chosen.replace("[1,3]", "[\n    1,3,\n  ]"))
    assert capture(chosen.replace("[1,3]", "[]")) != capture(chosen.replace("[1,3]", "[\n    ,\n  ]"))
    for intro in ("head op", "static for", "static expand"):
        indexed = f"pub fragment Visit syntax head syntax op syntax sep\n  {intro} i, in act sep [A return]\n    if true act 7\n"
        original = capture(indexed)
        assert original == capture(indexed.replace("[A return]", "[\n    A return,\n  ]"))
        assert original != capture(indexed.replace("A return", "A fail").replace("act 7", "act"))
    nested = """pub fragment Visit syntax head syntax op
  {head} {op} in intro kind sep in [A static for in]
    intro kind i, in act sep [B return]
      if true act 7
"""
    assert capture(nested) != capture(nested.replace("B return", "B fail").replace("act 7", "act"))
    block = nested.replace("if true", "..body\n      if true")
    assert capture(block) == capture(block.replace("[B return]", "[\n      B return,\n    ]"))
    layered = """pub fragment Visit
  static for link in [in]
    static for intro kind sep link [static for in]
      intro kind name act sep [A return]
        if true act 7
"""
    original = capture(layered)
    assert original != capture(layered.replace("A return", "A fail").replace("act 7", "act"))
    assert original == capture(layered.replace("[static for in]", "[\n      static for in,\n    ]"))
    catches = """fn ask(x:word):word
  if x == 0 fail
  return x
pub fragment Visit
  static for intro step link in [static for in]
    static for handle send link [or return]
      got := ask(0) handle send 7
  ..body
"""
    for row in (catches, catches.replace("static for handle", "intro step handle")):
        blocked = capture(row)
        assert blocked != capture(row.replace("ask(0)", "ask(1)"))
        assert blocked == capture(row.replace("[or return]", "[\n      or return,\n    ]"))
    fields = supplied.replace("static table Choices\n  1 4, 2 5", "record Choices a b:u8 derive copy forget")
    fields = fields.replace("sep Choices", "sep Choices(..)")
    assert capture(fields) != capture(fields.replace("a b:u8", "a b c:u8"))
    raw = select.replace("  static for v in Choices\n    if x == v\n      ..body", "  select.lt y x 5 23 17\n  ..body")
    assert capture(raw) != capture(raw.replace("select.lt y", "select.lt x"))
    label = "pub fragment Visit(syntax n)\n  if n == 1 goto end\n  ..body\n  end:\n"
    assert capture(label) != capture(label.replace("..body\n  end:", "end:\n  ..body"))

    value = "pub fragment Pick(syntax x)\n  v := match x\n    0 => 9\n    _ =>\n      ..body\n      yield 9\n  x = v\n"
    assert capture(value) != capture(value.replace("0 =>", "1 =>"))
    resident = "pub fragment Enter syntax path\n  repeat 2\n    edit path[0] as row ?\n      ..body\n      row +%= 3\n"
    splice, = capture(resident)["templates"]["Enter"]["exits"]
    assert splice["body"] == "edit" and not splice.get("in_loop")
    picked = resident.replace("syntax path", "syntax path syntax op=edit").replace("edit path", "op path")
    assert capture(picked)["templates"]["Enter"]["exits"] == [splice]

    handler = "pub fragment Check(n:word)\n  guard n != 0 or return 2\n"
    assert capture(handler) != capture(handler.replace("or return 2", "or fail"))

    stop = "fragment Stop(n:word)\n  break\npub fragment Gate(n:word)\n  expand Stop(n)\n"
    assert capture(stop) != capture(stop.replace("  expand", "  repeat n\n    expand"))
    selected = "pub fragment Gate(syntax head=static)\n  head for cmd in [return]\n    if true cmd\n"
    assert capture(selected) != capture(selected.replace("[return]", "[break]"))

    worker = "pub fragment Gate(place dst,syntax make=fn)\n  read := make():word\n    ..body\n  dst = read()?\n"
    loop = worker.replace("    ..body", "    static for op in [repeat]\n      op 1\n        ..body\n    return 7")
    branch = loop.replace("[repeat]", "[if]").replace("op 1", "op true")
    assert capture(worker) != capture(loop) != capture(branch)
    wrapped = worker.replace("make():word", "fn(i:word\n  ):word").replace("read()?", "read(dst)?")
    splice, = capture(wrapped)["templates"]["Gate"]["exits"]
    assert splice["body"] == "worker"
    assert capture(worker) != capture(worker.replace("():word", "():u8"))
    internal = worker.replace("    ..body", "    return 7")
    assert capture(internal) == capture(internal.replace(":word\n    return 7", ":word => 7"))

    # A generated header uses the defining file's defaults and private aliases.
    typed = "type Width = u16\nsignature: x:Width\npub family Typed name\n  pub fn name(x):word => word(x)\n"
    old = capture(typed)
    assert capture("\n" + typed) == old
    assert capture(typed.replace("signature:", "places"))["templates"] != old["templates"]
    assert capture(typed.replace("u16", "u32"))["referencedTypes"] != old["referencedTypes"]
    whole = typed.replace("signature: x:Width", "signature Read(x:Width):word").replace("name(x):word", "{name}:Read")
    assert capture(whole)["referencedTypes"] != capture(whole.replace("u16", "u32"))["referencedTypes"]
    sized = """codes Keys columns mask:u8
  Start 3
codes Alt columns mask:u8
  Start 7
pub family Make name Keys=Alt
  pub fn name(x:u8[`Keys`::Start.`mask`]):word => 1
"""
    sizes = capture(sized)["templates"]
    assert sizes != capture(sized.replace("Start 3", "Start 4"))["templates"]
    assert sizes == capture(sized.replace("Start 7", "Pad 2\n  Start 9"))["templates"]
    annotated = typed.replace("signature: x:Width\n", "").replace("name(x)", "name(x:Width)")
    assert capture(annotated) != capture(annotated.replace("u16", "u32"))
    for local in (annotated + "  type Width = word\n", annotated.replace("name(x:", "name<Width:integer>(x:")):
        assert capture(local) == capture(local.replace("u16", "u32"))
    nested = """import widths as w
fragment With(place dst, syntax T=w.Width)
  f := fn(n:T):word => word(n)
  dst = f(u16(3))?
pub fragment Read(place dst)
  expand With dst w.Width
"""
    explicit = nested.replace("expand With dst w.Width", "expand With dst u16")
    widths = work / "widths.vive"
    widths.write_text("pub type Width = u16\n")
    before, fixed = capture(nested), capture(explicit)
    widths.write_text("pub type Width = u32\n")
    assert capture(nested)["referencedTypes"] != before["referencedTypes"]
    assert capture(explicit) == fixed
    fragment = "type Width = u16\npub fragment Convert(place dst, input:Width)\n  dst = word(input)\n"
    assert capture(fragment) != capture(fragment.replace("u16", "u32"))
    supplied = fragment.replace("input:Width", "syntax Width, input:Width")
    assert capture(supplied) == capture(supplied.replace("u16", "u32"))
    defaulted = """type Width<P> = u16
pub fragment Convert(place dst, input:T, syntax N=1, syntax T=Width<word>[N])
  dst = word(input[0])
"""
    assert capture(defaulted) != capture(defaulted.replace("u16", "u32"))
    # The two calls share syntax arguments. Only the second needs the default.
    delegated = """fragment Set(place dst, input:word=3)
  dst = input
pub fragment Read(place dst)
  expand Set dst 7
  expand Set dst
"""
    assert capture(delegated)["templates"] != capture(delegated.replace("=3", ""))["templates"]
    # Equal public defaults can still impose different sizes after forwarding.
    sizes = """fragment Read(place out, v:word[2*x+y], syntax x, syntax y)
  out = v[0]
fragment Pass(place out, v, syntax left, syntax right)
  expand Read(out, v, left, right)
pub fragment Take(place out, v, syntax a=1, syntax b=1)
  expand Pass(out, v, a, b)
"""
    extra = "  expand Pass(out, v, b, a)\n"
    assert capture(sizes + extra)["templates"] != capture(sizes)["templates"]
    static = sizes.replace("syntax left, syntax right", "static left, static right")
    assert capture(static + extra)["templates"] != capture(static)["templates"]
    fixed = sizes.replace("2*x+y", "5").replace("b=1", "b=2")
    assert capture(fixed + extra)["templates"] == capture(fixed)["templates"]
    fee = """codes Fee = Red=1 Blue=2
fragment Charge(place out, static rate, n:word=rate)
  out = n
pub fragment Price(place out, syntax tag=Red)
  expand Charge(out, Fee::{tag})
"""
    assert capture(fee)["templates"] != capture(fee.replace("Blue=2", "Blue=3"))["templates"]
    fixed = fee.replace("Fee::{tag}", "Fee::Red")
    assert capture(fixed)["templates"] == capture(fixed.replace("Blue=2", "Blue=3"))["templates"]
    # A helper's parameter name matters when .. supplies it.
    body = "fragment Set(place out, input)\n  out = input\n"
    for args in ("out input", ".."):
        call = f"pub fragment Read(place out, input)\n  expand Set {args}\n"
        renamed = body.replace("input", "data")
        assert (capture(body + call) == capture(renamed + call)) == (args != "..")
    dimension = """codes Sizes = Cells=1
pub fragment First(place out, input:word[Book::Cells], syntax Book=Sizes)
  out = input[0]
"""
    assert capture(dimension)["templates"] != capture(dimension.replace("Cells=1", "Cells=2"))["templates"]
    state = """frame State n:word
  expose n
pub family Build name
  pub proc name(%State)
    return
"""
    assert capture(state)["templates"] != capture(state.replace("%State", "%State.empty"))["templates"]
    group = "pub family Make name\n  signature {name} x:word=3\n"
    old = capture(group)["templates"]
    assert capture(group.replace(" x:word=3", "(x:word=3)"))["templates"] == old
    for edit in (("=3", ""), ("signature", "pub signature"), ("=3", "=3 -> y:word")):
        assert capture(group.replace(*edit))["templates"] != old
    family = """codes Size = Slots=2
pub family Make name
  pub type {name} = word[Size::Slots]
  pub codes {name}Mode = Lower Upper
"""
    old = capture(family)["templates"]
    assert capture(family.replace("Lower Upper", "Lower=0 Upper=1"))["templates"] == old
    assert capture(family.replace("Slots=2", "Slots=1"))["templates"] != old
    assert capture(family.replace("Lower Upper", "Upper Lower"))["templates"] != old
    column = """codes Ink = Red=2 Blue=5
pub family Palette name key=Red
  pub codes name columns color:u8<Ink>
    First key
"""
    old = capture(column)["templates"]
    explicit = column.replace("<Ink>", "").replace("First key", "First Ink::{key}")
    assert capture(explicit)["templates"] == old
    assert capture(column.replace("Blue=5", "Blue=4"))["templates"] != old
    # First reads the file catalog. Width and Last use the generated Ink.
    sequence = """codes Ink = Red=3
codes Price = Red=4 Green=5
pub family Make
  pub record Width data:u8[Ink::*.len] derive copy forget
  pub codes First columns n:u8<Ink>
    One Red
  static codes Ink
    static for key in [Green]
      {key}
  pub static codes Last columns n:u8
    static for key in Ink
      {key} Price::{key}
"""
    old = capture(sequence)["templates"]
    assert capture(sequence.replace("Red=3", "Red=7"))["templates"] != old
    assert capture(sequence.replace("Green=5", "Green=8"))["templates"] != old
    assert capture(sequence.replace("Red=3", "Red=3 Blue=10").replace("Red=4", "Red=9"))["templates"] == old
    # Either catalog can supply the inner loop, depending on the caller.
    choices = """codes Ink = Red
codes Price = Red=3 Green=4 Blue=5
pub family Make enabled=0
  static if enabled == 1
    codes Ink = Green
  pub static codes Out columns n:u8
    static for book in [Ink]
      static for key in book
        {key} Price::{key}
"""
    named = choices.replace("enabled=0\n  static if enabled == 1\n    codes Ink",
                            "suffix=nk\n  codes I{suffix}")
    for selection in (choices, named):
        old = capture(selection)["templates"]
        assert capture(selection.replace("Green=4", "Green=6"))["templates"] != old
        assert capture(selection.replace("Red=3", "Red=6"))["templates"] != old
        assert capture(selection.replace("Blue=5", "Blue=6"))["templates"] == old
    supplied = named.replace("suffix=nk", "palette=Ink").replace("I{suffix}", "Ink").replace("[Ink]", "[palette]")
    old = capture(supplied)["templates"]
    assert capture(supplied.replace("Red=3", "Red=6"))["templates"] != old
    assert capture(supplied.replace("Blue=5", "Blue=6"))["templates"] != old
    projected = """codes Ink = Red=2 Blue=5
codes Labels = First Last
fragment Rows(syntax color)
  static for tag in Labels
    {tag} color
pub family Palette name key=Red Book=Ink width=u8
  pub static codes name columns color:width<{Book}>
    expand Rows(key)
"""
    old = capture(projected)["templates"]
    for a, b in (("First Last", "Last First"), ("Blue=5", "Blue=7"), ("{tag} color", "{tag} Red")):
        assert capture(projected.replace(a, b))["templates"] != old
    fixed = projected.replace("Rows(key)", "Rows(Red)")
    assert capture(fixed.replace("Blue=5", "Blue=7"))["templates"] == capture(fixed)["templates"]
    # The shorthand and explicit member have the same spelling in two scopes.
    pigment = work / "pigment.vive"
    pigment.write_text("codes Ink = Red=3\npub fragment Paint(syntax key)\n  order key Ink::Red\n")
    owner = """import pigment (Paint)
codes Ink = Red=2
pub family Palette name
  pub static codes name columns shade:u8<Ink> cost:u8
    expand Paint(Red)
"""
    old = capture(owner)["templates"]
    assert capture(owner.replace("Red=2", "Red=5"))["templates"] != old
    pigment.write_text(pigment.read_text().replace("Red=3", "Red=4"))
    assert capture(owner)["templates"] != old
    packed = 'codes Ink = Red=3\npub fragment Seed\n  First Ink::Red be"AB"\n'
    assert capture(packed)["templates"] != capture(packed.replace("Red=3", "Red=4"))["templates"]
    # Two catalogs with the same name supply distinct prices.
    helper = """codes Ink_R = Red=3
codes Ink_B = Red=4
fragment Member(syntax book, syntax hue, syntax label=Red)
  First {book}::{label}
  Own Ink_{hue}::Red
pub fragment Paint(syntax source, syntax shade)
  expand Member(source,shade)
"""
    choices = """import pigment (Paint)
codes Ink_R = Red=2 Blue=5
codes Ink_B = Red=7
pub family Palette name color=R
  pub static codes name columns cost:u8
    expand Paint(Ink_{color},color)
"""
    for recipe, rows in (
        (choices, helper),
        (choices.replace("Ink_{color},", "Ink_{color}::Red,"), helper.replace("{book}::{label}", "book")),
    ):
        pigment.write_text(rows)
        old = capture(recipe)["templates"]
        assert capture(recipe.replace("Red=7", "Red=8"))["templates"] != old
        assert capture(recipe.replace("Blue=5", "Blue=8"))["templates"] == old
        pigment.write_text(rows.replace("Red=4", "Red=8"))
        assert capture(recipe)["templates"] != old
    # A private key can make the generated lookup ambiguous.
    labels = """codes Ink columns text:bytes
  Red "cat"
  Blue "owl"
fragment Emit(syntax book, syntax color)
  First (book::{color}.text)
pub family Labels name {source}=Ink
  pub static codes name lookup find by key columns key:bytes
    static for (palette,member) in [({source},Red)]
      expand Emit(palette,member)
    Next "dog"
"""
    old = capture(labels)["templates"]
    wrapped = labels.replace("[({source},Red)]", "[\n      ({source},Red)]")
    assert capture(wrapped)["templates"] == old
    assert capture(wrapped.replace("cat", "dog"))["templates"] != old
    assert capture(labels.replace("owl", "dog"))["templates"] == old
    assert capture(labels.replace('"cat"', r'b"c\x61t"'))["templates"] == old
    spread = labels.replace("book::{color}.text", "..book.text")
    assert capture(spread.replace("owl", "dog"))["templates"] != capture(spread)["templates"]
    passed = labels.split("fragment Emit", 1)[0] + """fragment Row(syntax part)
  First (part)
pub family Labels name source=Ink
  pub static codes name columns key:bytes
    expand Row(..source.text)
"""
    assert capture(passed.replace("owl", "fox"))["templates"] != capture(passed)["templates"]
    # The caller can also own the entire catalog and expand a public fragment.
    rows = labels.split("pub family Labels", 1)[0] + """pub fragment Rows(syntax {source}=Ink)
  static for (palette,member) in [({source},Red)]
    expand Emit(palette,member)
"""
    old = capture(rows)["templates"]
    assert capture(rows.replace("First (", "Other ("))["templates"] != old
    wrapped = rows.replace("[({source},Red)]", "[({source},Red)\n  ]")
    assert capture(wrapped)["templates"] == old
    assert capture(wrapped.replace("cat", "dog"))["templates"] != old
    assert capture(rows.replace("owl", "dog"))["templates"] == old
    supplied = "pub fragment Rows(syntax Emit)\n  expand Emit(First)\n"
    assert capture(supplied)["templates"] != capture(supplied.replace("First", "Next"))["templates"]
    # A single return can serve as a member. An arithmetic expression cannot.
    dual = "pub fragment Finish(syntax n=0)\n  return 3\n"
    assert capture(dual)["templates"] != capture(dual.replace("3", "7"))["templates"]
    worker = dual.replace("3", "3 + n")
    assert capture(worker)["templates"] == capture(worker.replace("3", "7"))["templates"]
    # The same private catalogs can set a worker's size, a cell or the
    # names a loop declares. A caller can override the default shade.
    tint = """codes Tint_R = Color=3
codes Tint_B = Color=4
codes Other = Color=9
pub family Make name shade=R
"""
    for decl in (
        "  pub fn name(v:u8[Tint_{shade}::Color]):word => 1\n",
        "  pub codes name columns cost:u8<Tint_{shade}>\n    One Color\n",
        "  static for key n in Tint_{shade}\n    pub fn {key}():word => n\n",
    ):
        recipe = tint + decl
        old = capture(recipe)["templates"]
        assert capture(recipe.replace("Color=4", "Color=5"))["templates"] != old
        assert capture(recipe.replace("Color=9", "Color=5"))["templates"] == old
    table = tint.replace("codes Tint_B = Color=4", "static table Tint_B\n  Color 4")
    table += "  static for key n in Tint_{shade}\n    pub fn {key}():word => n\n"
    assert capture(table)["templates"] != capture(table.replace("Color 4", "Blue 4"))["templates"]
    lookup = """codes Prices columns cost:u8
  One 7
pub fragment Read(place out, syntax field)
  expand Pick(out, field)
fragment Pick(place out, syntax key)
  out = Prices::{key}[0]
"""
    old = capture(lookup)["templates"]
    assert capture(lookup.replace("cost:u8", "cost:f32"))["templates"] != old
    fixed = lookup.replace("Pick(out, field)", "Pick(out, cost)")
    assert capture(fixed.replace("One 7", "Two 9"))["templates"] == capture(fixed)["templates"]
    supplier = package(work, "rates", lookup)
    buyer = package(work, "cart", """pub import rates (Read)
codes Buyer columns fee:word
  A 3
pub fn main() -> n:word
  expand Read(n,One.cost+%Buyer::fee)
pub fn size() -> n:word
  expand Read(n,*.len+%Buyer::fee)
""", "rates")
    pin = invoke(buyer, "contract", "--entry", "Read")
    body = supplier / "lib.vive"
    repriced = lookup.replace("One 7", "One 9")
    extended = lookup.replace("One 7", "One 7\n  Two 9")
    assert invoke(buyer, "run", "--entry", "main")["result"] == 10
    assert invoke(buyer, "run", "--entry", "size")["result"] == 4
    body.write_text(repriced)
    assert invoke(buyer, "run", "--entry", "main")["result"] == 12
    body.write_text(extended)
    assert invoke(buyer, "run", "--entry", "size")["result"] == 5
    (buyer / "api.json").write_text(json.dumps(pin))
    spec = buyer / "vive.toml"
    spec.write_text(spec.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    invoke(buyer, error="Read.template changed")
    body.write_text(repriced)
    invoke(buyer, error="Read.template changed")
    member = lookup.replace("{key}[0]", "{key}.cost")
    assert capture(member.replace("One 7", "Two 7"))["templates"] != capture(member)["templates"]
    default = lookup.partition("pub fragment")[0] + (
        "pub fragment Read(place out, syntax book=Prices)\n  out = book::cost[0]\n")
    assert capture(default.replace("cost:u8", "fee:u8"))["templates"] != capture(default)["templates"]
    pinned = default.replace("One 7", "cost 7").replace(
        "syntax book=Prices)\n  out = book::cost[0]", "v:word=Prices::cost[0])\n  out = v")
    old = capture(pinned)["templates"]
    assert capture(pinned.replace("cost 7", "Two 9"))["templates"] == old
    assert capture(pinned.replace("cost:u8", "cost:f32"))["templates"] != old
    (work / "read_price.vive").write_text(
        "pub fragment Read(place out, syntax item, n:word=item)\n  out = n\n")
    quote = """import read_price (Read)
table Prices u16
  11
pub fragment Quote(place out, syntax i=0)
  expand Read(out, Prices[i])
"""
    call, = capture(quote)["templates"]["Quote"]["expansions"]
    assert call["columnTypes"] == {"item": "word"}
    changed, = capture(quote.replace("Prices u16", "Prices f32"))["templates"]["Quote"]["expansions"]
    assert changed["columnTypes"] == {"item": "f32"}
    given = quote.replace("Prices[i])", "Prices[i], 11)")
    assert capture(given.replace("Prices u16", "Prices f32")) == capture(given)
    indexed = default.replace("book=Prices", "`cell`=Prices::cost").replace("book::cost[", "`cell`[")
    old = capture(indexed)["templates"]["Read"]
    assert old["columnTypes"]["Prices::cost"] == "word"
    assert capture(indexed.replace("One 7", "Two 9"))["templates"]["Read"] == old
    assert capture(indexed.replace("cost:u8", "fee:u8"))["templates"]["Read"] != old
    joined = indexed.replace("`cell`=Prices::cost", "stem=Prices::co, syntax `cell`={stem}st")
    assert capture(joined)["templates"]["Read"]["columnTypes"] == old["columnTypes"]
    field = default.replace("book=Prices", "key=cost[0]").replace("book::cost[0]", "Prices::{key}")
    selected = capture(field)["templates"]["Read"]
    assert selected["columnTypes"] == old["columnTypes"]
    assert selected["constants"]["Prices::One"] == 0
    rows = ("table T u8 offsets start u8\n  1 4\n"
            "pub fragment Total(place out, syntax list=T.rows)\n"
            "  sum := 0\n  for v in list[0]\n    sum +%= v\n  out = sum\n")
    total = capture(rows)["templates"]["Total"]
    assert total["rowTypes"] == {"T.rows": "word"}
    assert capture(rows.replace(" offsets start u8", ""))["templates"]["Total"] != total
    scoped = rows.replace("pub fragment", "fragment") + """record Grid rows:word[2][1] derive copy forget
pub fragment Sum(place out)
  T := Grid([[2,7]])
  expand Total(out, T.rows)
"""
    assert capture(scoped) == capture(scoped.replace(" offsets start u8", ""))
    defaulted = scoped.replace("expand Total(out, T.rows)", "expand Total(out)")
    offered, = capture(defaulted)["templates"]["Sum"]["expansions"]
    assert offered["rowTypes"] == {"T.rows": "word"}
    (work / "rates.vive").write_text("pub table rows u16\n  3\n")
    both = 'import "rates.vive" as T\n' + rows.replace("sum := 0", "sum := list[0]")
    mixed = capture(both)["templates"]["Total"]
    assert mixed["rowTypes"] == mixed["columnTypes"] == {"T.rows": "word"}
    caller = both[:both.index("pub fragment")] + """pub fragment Total(place out, syntax take, syntax list=T.rows)
  expand take(out, list)
"""
    offered, = capture(caller)["templates"]["Total"]["expansions"]
    assert offered["rowTypes"] == offered["columnTypes"] == {"T.rows": "word"}
    chosen = caller.replace("expand take(out, list)", "static for item in [T[0]]\n    expand take(out, item)")
    select, = capture(chosen)["templates"]["Total"]["selections"]
    assert select["expansions"][0]["columnTypes"] == {"T": "word"}
    catalog = """codes Prices columns fee:u16
  Low 11
pub fragment Quote(place out, syntax take, syntax book=Prices)
  expand take(out, book)
"""
    for offer in (catalog, catalog.replace("out, book)", "out, ..)")):
        call, = capture(offer)["templates"]["Quote"]["expansions"]
        assert call["constants"]["Prices::Low.fee"] == 11
        assert call["columnTypes"] == {"Prices::fee": "word"}
    member = catalog.replace("book=Prices)", "book=Prices::Low)")
    call, = capture(member)["templates"]["Quote"]["expansions"]
    assert call["constants"]["Prices::Low.fee"] == 11
    live = catalog.replace("syntax book=Prices", "Prices:word=23").replace("out, book", "out, Prices")
    call, = capture(live)["templates"]["Quote"]["expansions"]
    assert call["constants"]["Prices::Low.fee"] == 11
    protected_price = """codes pick = Low=5
codes Fees = Low=6
pub fragment Cost(place out, syntax take, syntax `pick`=Fees)
  static for i in [1]
    pick := 3
    out +%= {pick}
"""
    for use_price in ("    out +%= {pick}::Low\n", "    expand take(out,{pick})\n"):
        active = protected_price + use_price
        review = capture(active)["templates"]
        assert capture(active.replace("Low=5", "Low=4"))["templates"] != review
        assert capture(active.replace("Low=6", "Low=4"))["templates"] == review
        # Identical terms on either side of the declaration select different catalogs.
        both = active.replace("    pick :=", use_price + "    pick :=")
        review = capture(both)["templates"]
        for edit in ("Low=5", "Low=6"):
            assert review != capture(both.replace(edit, "Low=4"))["templates"]
    names = """codes Names = Paid=1 Spare=2
codes Paid = Fee=6
codes Spare = Fee=7
codes spot = Fee=5
pub fragment Cost(place dst, syntax charge, syntax id=1)
  spot := 1
  expand charge(dst,{spot})
  static for outer in [2]
    static book := nameof(Names,id)
    expand charge(dst,book)
"""
    review = capture(names)["templates"]
    for edit in ("Fee=5", "Fee=6", "Fee=7"):
        assert capture(names.replace(edit, "Fee=4"))["templates"] != review
    assert capture(names.replace("Paid=1 Spare=2", "Paid=2 Spare=1"))["templates"] != review
    fixed = names.replace("Names,id", "Names,1")
    assert capture(fixed.replace("Fee=7", "Fee=4")) == capture(fixed + "type Ambient = u8\n") == capture(fixed)
    applied = names.replace("static book", "static {book}").replace("charge(dst,book)", "CostOf(dst)")
    applied += "fragment CostOf(place dst, price:word={book}::Fee)\n  dst +%= price\n"
    assert capture(applied) != capture(applied.replace("Fee=6", "Fee=4"))
    private = applied.replace("{book}::Fee", "3")
    assert capture(private) == capture(private.replace("Paid=1 Spare=2", "Paid=2 Spare=1"))
    external = names.replace("syntax id=1", "syntax labels").replace("Names,id", "labels,1")
    external += "type Rate = u8\n"
    protected = external.replace("labels", "{labels}").replace("outer in [2]", "labels in [Names]")
    quoted = external.replace("syntax labels", "syntax `labels`").replace("labels,1", "{labels},1")
    for offered in (external, protected, quoted):
        review = capture(offered)
        assert capture(offered.replace("Rate = u8", "Rate = u16")) != review
        assert capture(offered.replace("Fee=6", "Fee=9")) != review
    local = "codes labels = Paid=1\n" + external.replace("labels,1", "`labels`,1")
    review = capture(local)
    assert capture(local.replace("Rate = u8", "Rate = u16")) == review
    assert capture(local.replace("Fee=6", "Fee=9")) != review
    # A selected name can be a default or an argument supplied to a
    # private helper. Changing which member has that number changes
    # the choice even when both layouts are already visible.
    named = """codes Names = Paid=1 Spare=2
type Paid = u8
type Spare = u16
pub fragment Bill(place out,static key=nameof(Names,1))
  out = sizeof<{key}>()
"""
    supplied = named.replace("pub fragment Bill", "fragment Price")
    supplied += "pub fragment Bill(place out)\n  expand Price(out,nameof(Names,1))\n"
    alias = named.replace("static key=nameof", "syntax op=nameof,static key=op")
    for template in (named, supplied, alias):
        price = capture(template)
        assert capture(template.replace("Paid=1 Spare=2", "Paid=2 Spare=1")) != price
        assert capture(template.replace("Spare=2", "Spare=9")) == price
    protected = "codes labels = Spare=1\n" + named.replace(
        "static key=nameof(Names", "syntax labels=Names,static key=nameof(`labels`")
    price = capture(protected)
    assert capture(protected.replace("Spare=1", "Paid=1")) != price
    assert capture(protected.replace("Paid=1 Spare=2", "Paid=2 Spare=1")) == price

    aliases = """type Lane_1 = u8
type Lane_2 = u16
type Lane_Paid = u32
type Lane_02 = u64
pub fragment Width(place dst,static tag=1)
  dst = sizeof<Lane_{tag}>()
"""
    for offered in (aliases, aliases.replace("{tag}", "`tag`")):
        price = capture(offered)
        assert capture(offered.replace("Lane_2 = u16", "Lane_2 = u32")) != price
        assert capture(offered.replace("Paid = u32", "Paid = u8")) != price
        assert capture(offered.replace("Lane_02 = u64", "Lane_02 = u16")) == price

    annotated = """codes Labels = Paid=1
type Item_Paid = u8
type Item_tag = u16
fragment Get(place dst,static tag=nameof(Labels,1),v:Item_`tag`=130)
  dst = word(v +% v) >> 2
pub fragment Width(place dst)
  expand Get(dst)
"""
    price = capture(annotated)
    assert capture(annotated.replace("Paid = u8", "Paid = u16")) != price
    assert capture(annotated.replace("tag = u16", "tag = u8")) == price

    choice = """codes Book_1 = Narrow=1
codes Book_2 = Narrow=1 Wide=2
codes Book_02 = Narrow=1 Wide=2
type Narrow = u8
type Wide = u16
pub fragment Width(place dst,static i=1,static name=nameof(Book_{i},1))
  dst = sizeof<{name}>()
"""
    labels = """codes Names = A=1 B=2
codes A_Book = Narrow=1
codes B_Book = Narrow=1 Wide=2
type Narrow = u8
type Wide = u16
pub fragment Width(place dst,static key=nameof(Names,1),static ty=nameof({key}_Book,1))
  dst = sizeof<{ty}>()
"""
    local_labels = labels.replace(",static ty=nameof({key}_Book,1))",
                                  ")\n  static ty := nameof(`key`_Book,1)")
    for entry in (labels, local_labels):
        assert capture(entry.replace("Narrow=1 Wide=2", "Narrow=2 Wide=1")) != capture(entry)

    external = """codes Low = Paid=1 Spare=2
type Paid = u8
type Spare = u16
pub fragment Width(place dst,static key,syntax first=key)
  static name := nameof ( {first}, 1 )
  dst = sizeof<{name}>()
"""
    price = capture(external)
    assert capture(external.replace("Spare = u16", "Spare = u32")) != price
    assert capture(external.replace("Paid=1 Spare=2", "Paid=2 Spare=1")) != price

    local = """codes Names = Paid=1 Spare=2
type Item_Paid = u8
type Item_Spare = u16
type Item_Other = u32
fragment Read(place dst,static id)
  static name := nameof(Names,id)
  dst = sizeof<Item_{name}>()
pub fragment Width(place dst,static id=1)
  expand Read(dst,id)
"""
    price = capture(local)
    assert capture(local.replace("Spare = u16", "Spare = u8")) != price
    assert capture(local.replace("Other = u32", "Other = u16")) == price

    price = capture(choice)
    for symbol, selected in (("Book_2", True), ("Book_02", False)):
        changed = choice.replace(symbol + " = Narrow=1 Wide=2", symbol + " = Narrow=2 Wide=1")
        assert (capture(changed) != price) == selected

    worker = """codes Names = Paid=1 Spare=2
type Paid = u8
type Spare = u16
pub family Bill(name,apply)
  pub fn name() -> out:word
    static key := nameof(Names,1)
    expand apply(out,key)
"""
    before = capture(worker)
    assert capture(worker.replace("Paid = u8", "Paid = u32")) != before
    assert capture(worker.replace("Spare = u16", "Spare = u64")) == before
    nested = worker.replace("Bill(name,apply)", "Bill(name,apply,`labels`)")
    nested = nested.replace("static key := nameof(Names,1)\n    expand",
                            "static for labels in [Names]\n      static key := nameof({labels},1)\n      expand")
    assert capture(nested.replace("Spare = u16", "Spare = u64")) != capture(nested)
    same = nested.replace("for labels", "for `labels`")
    assert capture(same.replace("Spare = u16", "Spare = u64")) == capture(same)
    emitted = worker.replace("    static key := nameof(Names,1)\n", "")
    emitted = emitted.replace("  pub fn", "  static key := nameof(Names,1)\n  pub fn")
    assert capture(emitted.replace("Paid = u8", "Paid = u32")) == capture(emitted)
    assert capture(emitted.replace("Paid=1 Spare=2", "Spare=1 Paid=2")) != capture(emitted)
    marked = emitted.replace("out,key", "out,{key}")
    assert capture(marked.replace("Paid = u8", "Paid = u32")) == capture(marked)
    prefixed = marked.replace("out,{key}", "out,Fee_{key}") + "type Fee_Paid = u8\n"
    assert capture(prefixed.replace("Fee_Paid = u8", "Fee_Paid = u32")) != capture(prefixed)
    assert capture(prefixed + "type Fee_Spare = u16\n") == capture(prefixed)
    quoted_type = """type Fee_Paid = u16
type Paid_Fee = u32
fragment Read(place dst, syntax key, n:Fee_{key}, size:word=sizeof<{key}_Fee>())
  dst = word(n) +% size
pub fragment Pay(place dst, place n)
  expand Read(dst,`Paid`,n)
"""
    before = capture(quoted_type)
    assert capture(quoted_type.replace("u16", "u64")) != before
    assert capture(quoted_type.replace("u32", "u64")) != before
    two = """table X u8 offsets XEnd u8
  4 8
table Y u16 offsets YEnd u8
  7
pub fragment Total(place out)
  expand Use(out, X)
  expand Use(out, Y)
fragment Use(place dst, syntax book)
  expand Read(dst, book.rows[0])
fragment Read(place dst, syntax items)
  for v in items
    dst +%= v
"""
    old = capture(two)["templates"]["Total"]
    assert {tuple(c["rowTypes"]) for c in old["expansions"] if "rowTypes" in c} == {("X.rows",), ("Y.rows",)}
    flat = 'import "rates.vive" as X\n' + two.replace(" offsets XEnd u8", "")
    assert capture(flat)["templates"]["Total"] != old
    selected = lookup.replace("out = Prices::{key}[0]", "static for cell in [Prices::{key}]\n    out = cell[0]")
    assert capture(selected.replace("cost:u8", "cost:f32"))["templates"] != capture(selected)["templates"]
    loop = lookup.replace("  out = Prices", "  static for key in [cost]\n    out = Prices")
    wider = loop.replace("cost:u8", "cost:u8 spare:u8").replace("One 7", "One 7 4")
    assert capture(wider)["templates"] == capture(loop)["templates"]
    table = "table Price\n  columns cost:u8\n  7\n"
    codes = "codes Price columns cost:f32\n  Item 5\n"
    for file, local, visible in [(table, codes, True), (codes, table, False)]:
        body = "pub family Make name field\n  " + local.rstrip().replace("\n", "\n  ")
        body += "\n  pub fn name():word => Price::{field}[0]\n"
        changed = file.replace("u8", "f64").replace("f32", "u8")
        assert (capture(file + body)["templates"] != capture(changed + body)["templates"]) == visible
    flat = "table Fee_A u8\n  7\npub family Make name key\n  pub fn name"
    for worker, exposes in [
        ("(Fee_A:u8[2]):word =>", False),
        ("():word\n    static if true\n      Fee_A:u8[1] := [11]\n    return", False),
        ("():word\n    n := 0\n    for Fee_A in 0..2\n      n +%= Fee_A\n    return n +", True),
    ]:
        provider = flat + worker + " Fee_{key}[0]\n"
        changed = provider.replace("Fee_A u8", "Fee_A f32")
        assert (capture(provider)["templates"] != capture(changed)["templates"]) == exposes
    length = tint + "  pub record name data:u8[Tint_{shade}::*.len] derive copy forget\n"
    assert capture(length)["templates"] != capture(length.replace("Color=4", "Color=4 Blue=5"))["templates"]
    for size in (
        length.replace(".len]", ".`len`]"),
        length.replace("shade=R", "shade=R suffix=en").replace(".len]", ".l{suffix}]"),
    ):
        old = capture(size)["templates"]
        assert capture(size.replace("Color=4", "Color=4 Blue=5"))["templates"] != old
        assert capture(size.replace("Color=4", "Color=5"))["templates"] == old

    member = length.replace("shade=R", "member shade=R").replace("::*.len]", "::{member}.len]")
    assert capture(member.replace("Color=4", "Color=4 Blue=5"))["templates"] != capture(member)["templates"]
    seller = package(work, "palette", member)
    customer = package(work, "canvas", """pub import palette (Make)
codes Spare = X=1
instantiate Make(Size,Color+Spare::*,B)
""", "palette")
    before = invoke(customer, "contract")
    (seller / "lib.vive").write_text(member.replace("Color=4", "Color=5"))
    after = invoke(customer, "contract")
    assert [pin["Size"]["type"]["fields"][0]["ty"]["count"] for pin in (before, after)] == [5, 6]
    assert before["Make"] != after["Make"]
    # Pin only the template to distinguish its refusal from the emitted type change.
    (customer / "api.json").write_text(json.dumps({"Make": before["Make"]}))
    spec = customer / "vive.toml"
    spec.write_text(spec.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    invoke(customer, error="Make.template changed")

    default = tint.split("pub family", 1)[0] + "pub fragment Price(syntax shade, n:word=Tint_{shade}::Color)\n  return n\n"
    assert capture(default)["templates"] != capture(default.replace("Color=4", "Color=5"))["templates"]
    delegated = """codes Tone_R = Tag
codes Tone_B = Tag
codes Fee = R=3 B=7
fragment Read(v:u8[Tone_{shade}::*.len], place out, syntax shade, syntax fee, n:word=2+fee)
  out = n
pub fragment Price(place out, v, syntax color=R)
  expand Read(v, out, color, Fee::{color})
"""
    prices = capture(delegated)["templates"]
    assert prices != capture(delegated.replace("Tone_B = Tag", "Tone_B = Tag Pad"))["templates"]
    assert prices != capture(delegated.replace("B=7", "B=8"))["templates"]
    fixed = delegated.replace("Fee::{color}", "(Fee::B+1)")
    prices = capture(fixed)["templates"]
    assert prices != capture(fixed.replace("B=7", "B=8"))["templates"]
    assert prices == capture(fixed.replace("R=3", "R=4"))["templates"]
    # One iteration supplies both a type bound and a captured default.
    rates = work / "rates.vive"
    prices = "pub codes Price = Size=1 Fee=4 Other=9\n"
    menu = """import rates as R
fragment Read(place out, x:word[book.Price::Size], syntax book, fee:word, due:word=fee)
  out = due
pub fragment Take(place out, x, syntax choice=R)
  static for menu in [choice]
    expand Read(out,x,menu,menu.Price::Fee)
"""
    rates.write_text(prices)
    old = capture(menu)["templates"]
    for edit in (("Size=1", "Size=2"), ("Fee=4", "Fee=7")):
        rates.write_text(prices.replace(*edit))
        assert capture(menu)["templates"] != old
    rates.write_text(prices.replace("Other=9", "Other=5"))
    assert capture(menu)["templates"] == old
    # A fixed fee must still fit the private helper's typed input.
    fixed = menu.replace("[choice]", "[R]").replace("fee:word, due:word=fee", "fee:u8")
    fixed = fixed.replace("out = due", "out = word(fee)")
    old = capture(fixed)["templates"]
    rates.write_text(rates.read_text().replace("Fee=4", "Fee=256"))
    assert capture(fixed)["templates"] != old
    literal = fixed.replace("menu.Price::Fee", "255")
    assert capture(literal)["templates"] != capture(literal.replace("255", "256"))["templates"]
    # A helper can require a place or a static word through a syntax input.
    for mode, body in (("place", "arg = 7"), ("static", "out = arg")):
        required = f"""fragment Use(place out,{mode} arg)
  {body}
fragment Via(place out,syntax arg)
  expand Use(..)
pub fragment Choose(place out,syntax a,syntax b)
  static for target in [a]
    expand Via(out,target)
"""
        old = capture(required)["templates"]
        assert capture(required.replace("[a]", "[b]"))["templates"] != old
        granted = required.replace("syntax a,syntax b", f"{mode} a,{mode} b")
        assert capture(granted.replace("[a]", "[b]"))["templates"] == capture(granted)["templates"]
    # A private column and an explicit input with the same letters can
    # impose different widths through an intervening row.
    read_width = """codes Left = Width=1
codes Right = Width=1
fragment Read(place dst,x:word[key::Width],syntax key)
  dst = x[0]
"""
    widths = """pub fragment Choose(place dst,x,syntax {book}=Left)
  static for book in [Right]
    static for item in [{book}]
      expand Read(dst,x,item)
"""
    # The promise must include the layout the default reads on this row.
    slots = work / "slots.vive"
    inner = """type T = u32
type Y = u8
fragment Assign(place dst,syntax key,syntax n=sizeof<{key}>())
  dst = n
pub fragment Inner(place dst,syntax %s)
  static for %s in [Y]
    expand Assign(dst,%s)
"""
    outer = """import slots (Inner)
type T = u64
type X = u16
pub fragment Decide(place dst)
  static for %s in [X]
    expand Inner(dst,%s)
"""
    probe = work / "slot_result.vive"
    probe.write_text('import "lib.vive" (Decide)\npub fn size() -> out:word\n  expand Decide(out)\n')
    for caller, supplied, formal, column, forwarded, layout in (
        ("T", "`T`", "{T}", "{T}", "`T`", "u32"),
        ("T", "`T`", "{T}", "{Other}", "{T}", "u64"),
        ("T", "`T`", "{T}", "{T}", "{T}", "u8"),
        ("T", "`T`", "{T}", "Q", "{T}", "u64"),
        ("{T}", "T", "{`T`}", "Q", "{T}", "u16"),
        ("{`T`}", "`T`", "T", "{`T`}", "T", "u64"),
        ("{`T`}", "{`T`}", "T", "{`T`}", "T", "u16"),
        ("{`T`}", "`T`", "T", "{`T`}", "{`T`}", "u8"),
        ("{`T`}", "`T`", "key", "key", "key", "u16"),
        ("{`T`}", "`T`", "key", "key", "{key}", "u16"),
        ("R", "T", "Q", "{`T`}", "Q", "u64"),
        ("R", "{`T`}", "Q", "{`T`}", "Q", "u8"),
    ):
        provider = inner % (formal, column, forwarded)
        client = outer % (caller, supplied)
        slots.write_text(provider)
        old = capture(client)
        observed = subprocess.check_output([ROOT/"vive", "run", probe, "--entry", "size"])
        assert json.loads(observed)["result"] == int(layout[1:]) // 8
        assert capture(client + "type Spare = u64\n") == old
        slots.write_text(provider.replace(layout, "array<u8,9>"))
        assert capture(client.replace(layout, "array<u8,9>"))["referencedTypes"] != old["referencedTypes"]
    # The protected caller column supplies X through the helper's bare
    # input. The middle fragment also binds T, but cannot issue Y here.
    client = outer % ("{`T`}", "`T`")
    issued = "type Box<U> = U\n" + (inner % ("T", "T", "{T}")).replace("dst = n", "dst = word(n)")
    for heading in ("syntax key,syntax n=sizeof<key>()",
                    "syntax key,n:word=sizeof<key>()",
                    "syntax `key`,n:word=sizeof<`key`>()",
                    "syntax key,syntax kind=Box<key>,n:kind=2",
                    "syntax key,syntax kind=Box<key>,n:word=sizeof<kind>()"):
        provider = issued.replace("syntax key,syntax n=sizeof<{key}>()", heading)
        slots.write_text(provider)
        before = capture(client)
        observed = subprocess.check_output([ROOT/"vive", "run", probe, "--entry", "size"])
        assert json.loads(observed)["result"] == 2
        assert capture(client.replace("u16", "u32"))["referencedTypes"] != before["referencedTypes"]
        slots.write_text(provider.replace("u8", "u64"))
        assert capture(client) == before
    counted = client.replace("  static for", "  dst = 0\n  static for")
    provider = issued.replace("syntax n=sizeof<{key}>()", "n:word=sizeof<key>()")
    provider = provider.replace("dst = word(n)", "dst = dst *% 16 +% word(n)")
    for columns, last in (("X T", 8), ("X X", 2)):
        client = counted.replace("in [X]", f"in [{columns}]")
        slots.write_text(provider)
        before = capture(client)
        observed = subprocess.check_output([ROOT/"vive", "run", probe, "--entry", "size"])
        assert json.loads(observed)["result"] == 2 * 16 + last
        assert capture(client.replace("u16", "u8"))["referencedTypes"] != before["referencedTypes"]
        other = capture(client.replace("u64", "u8"))["referencedTypes"]
        assert (other != before["referencedTypes"]) == (columns == "X T")
        slots.write_text(provider.replace("u8", "u16"))
        assert capture(client) == before
    # The helper's constant carries the caller's catalog across another call.
    client = """import slots (Inner)
codes Offset = Next=1
type Right3 = u16
type Right4 = u64
pub fragment Decide(place dst)
  expand Inner(dst,Right,(Offset::Next+2))
"""
    for use in ("n:word=sizeof<stem{(idx)}>()", "n:stem{(idx)}=2"):
        provider = f"""codes Offset = Next=2
type Right3 = u8
fragment Size(place dst,syntax stem,static idx,{use})
  dst = word(n)
pub fragment Inner(place dst,syntax name,static k)
  expand Size(dst,name,k)
"""
        slots.write_text(provider)
        before = capture(client)
        observed = subprocess.check_output([ROOT/"vive", "run", probe, "--entry", "size"])
        assert json.loads(observed)["result"] == 2
        assert capture(client.replace("u16", "u32"))["referencedTypes"] != before["referencedTypes"]
        assert capture(client.replace("u64", "u32")) == before
        slots.write_text(provider.replace("u8", "u64"))
        assert capture(client) == before

    # A column can read the type whose name also denotes the destination.
    captured = """type dst = array<u8,3>
type Peer = array<u8,7>
type Spare = array<u8,5>
fragment Charge(place out,syntax x,v:word=sizeof<{x}>())
  out = out *% 10 +% v
pub fragment Decide(place dst)
  dst = 0
  static for k in [dst,Peer]
    expand Charge(dst,k)
"""
    before = capture(captured)
    observed = subprocess.check_output([ROOT/"vive", "run", probe, "--entry", "size"])
    assert json.loads(observed)["result"] == 37
    assert capture(captured.replace("u8,5", "u8,6")) == before
    assert capture(captured.replace("u8,3", "u8,4"))["referencedTypes"] != before["referencedTypes"]
    rows = capture(captured.replace("[dst,Peer]", "[Spare,Peer,Spare]"))
    selection, = rows["templates"]["Decide"]["selections"]
    types = rows["referencedTypes"]
    assert [[types[k]["resolved"]["count"] for k in step["references"]]
            for step in selection["expansions"]] == [[5], [7]]
    observed = subprocess.check_output([ROOT/"vive", "run", probe, "--entry", "size"])
    assert json.loads(observed)["result"] == 575
    # Relaying a selected column through a helper must leave the displaced
    # layout private even when every fragment calls the argument "key".
    for column, operand in (("{key}", "{key}"), ("key", "{key}"), ("key", "key")):
        relay = (inner % ("key", column, operand)).replace("expand Assign", "expand Relay")
        relay += "fragment Relay(place dst,syntax key)\n  expand Assign(dst,{key})\n"
        client = outer % ("R", "T")
        slots.write_text(relay)
        before = capture(client)
        observed = subprocess.check_output([ROOT/"vive", "run", probe, "--entry", "size"])
        assert json.loads(observed)["result"] == 1
        assert capture(client.replace("u64", "u32")) == before
        slots.write_text(relay.replace("u8", "u16"))
        assert capture(client)["referencedTypes"] != before["referencedTypes"]
    # An exact hole can be spelled differently from the formal it
    # selects. Unknown private names in that file are still unreachable.
    for caller, key, hole in (("R", "T", "{`T`}"), ("{`T`}", "Q", "{T}")):
        client = outer % (caller, "`T`")
        provider = (inner % (key, key, hole)) + "type Spare = u16\n"
        slots.write_text(provider)
        old = capture(client)
        slots.write_text(provider.replace("Spare = u16", "Spare = u64"))
        assert capture(client) == old
    # A differently named input can bind the same catalog name.
    catalog = inner.replace("sizeof<{key}>()", "word({key}::Fee)")
    catalog = catalog.replace("type T = u32", "codes T = Fee=4").replace("type Y = u8", "codes Y = Fee=1")
    client = (outer % ("T", "`T`")).replace("type T = u64", "codes T = Fee=3")
    client = client.replace("type X = u16", "codes X = Fee=2")
    slots.write_text(catalog % ("{Q}", "{Q}", "`T`"))
    old = capture(client)["templates"]
    slots.write_text(slots.read_text().replace("Fee=4", "Fee=8"))
    assert capture(client)["templates"] != old
    slots.write_text(catalog % ("{T}", "T", "{T}"))
    assert capture(client.replace("Fee=3", "Fee=8"))["templates"] != capture(client)["templates"]
    # Neither intervening call names the selected column.
    slots.write_text("""fragment Measure(place dst,syntax n=sizeof<{T}>())
  dst = n
pub fragment Inner(place dst)
  expand Measure(dst)
""")
    client = (outer % ("{T}", "T")).replace("Inner(dst,T)", "Inner(dst)")
    old = capture(client)
    assert capture(client.replace("u16", "u32"))["referencedTypes"] != old["referencedTypes"]
    assert capture(client + "type Spare = u16\n") == old
    # A required role can come from a protected parameter even when
    # explicit interpolation reads a replaceable collection.
    forwarded = """pub fragment Choose(place dst,x,syntax `key`=Left,syntax rows=[Right])
  static for {key} in rows
    expand Read(dst,x,..)
"""
    explicit = forwarded.replace("Read(dst,x,..)", "Read dst x {`key`}")
    composed = """pub fragment Choose(place dst,x,syntax part=Book)
  static expand slot_{part} in [Right]
    expand Read(dst,x,slot_{part})
"""
    same_names = """pub fragment Choose(place dst,x,syntax a=Left,syntax b=Left)
  static for a in [Right]
    expand Read(dst,x,b)
"""
    # A private call can fix b's own catalog or alias a by name.
    fixed_names = same_names.replace("pub fragment Choose", "fragment Pick") + """pub fragment Choose(place dst,x)
  expand Pick(dst,x)
"""
    left, right = {"Left"}, {"Right"}
    for body, active in (
        (widths, left), (widths.replace("[{book}]", "[book]"), right),
        (forwarded, left), (explicit, left), (explicit.replace("key", "true"), left),
        (composed, right), (same_names, left | right), (fixed_names, left),
        (fixed_names.replace("syntax b=Left", "syntax b=a"), right),
    ):
        current = read_width + body
        old = capture(current)["templates"]
        for name in ("Left", "Right"):
            changed = current.replace(f"{name} = Width=1", f"{name} = Width=2")
            assert (capture(changed)["templates"] != old) == (name in active)
    # A comma in a type whose name is still open belongs to the type.
    # The following range supplies the helper's last input.
    sized = """type T = u32
type Lane = u8
record Pair<L,R> left:L right:R derive copy forget
fragment Give(place dst,n:word,bias:u8)
  dst = n +% word(bias)
pub fragment Build(place dst,bias:u8=1,syntax `T`=Lane)
  expand Give(dst,sizeof<Pair<{T},u8>>(),..)
"""
    compact = sized.replace("Give(dst,sizeof<Pair<{T},u8>>(),..)", "Give dst sizeof<array<{T},2>>() ..")
    for current in (sized, compact):
        old = capture(current)
        call, = old["templates"]["Build"]["expansions"]
        assert call["inputs"][-1]["name"] == "bias"
        assert capture(current.replace("Lane = u8", "Lane = u16")) != old
        assert capture(current.replace("T = u32", "T = u64")) == old
    # Braces in a quoted operand leave the two syntax arguments separate.
    compared = """codes Fee = Base=7
fragment Bill(place dst,syntax first,syntax enabled,n:word=word(Fee::Base))
  if enabled
    dst = n
pub fragment Use(place dst)
  expand Bill(dst,x<b"{}",4>(3))
"""
    old = capture(compared)
    call, = old["templates"]["Use"]["expansions"]
    assert call["constants"] == {"Fee::Base": 7}
    assert capture(compared.replace("Base=7", "Base=8")) != old
    # A caller can keep the type arguments together or pass two comparisons.
    choices = """codes Fee = Base=7 Spare=9
fragment Bill(place dst,syntax first,syntax second,price:word=1)
  dst = price
pub fragment Use(place dst,syntax n=Name)
  expand Bill(dst,{n}<6,4>(3),word(Fee::Base))
"""
    default, supplied = capture(choices)["templates"]["Use"]["expansions"]
    assert default["defaults"] == [[3, "1"]]
    assert supplied["inputs"][-1]["constants"] == {"Fee::Base": 7}
    bare = choices.replace("(dst,{n}<6,4>(3),word(Fee::Base))",
                           " dst {n}<6 4>(3) word(Fee::Base) +% word(2)")
    # The same number can fill an array count and start a comparison.
    counted = """codes Fee = Base=7 Spare=9
fragment Bill(place dst,size:word,first:word,second:word,price:word=word(Fee::Base))
  if first == 1 && second == 1
    dst = size +% price
pub fragment Use(place dst,syntax n=4,syntax op=+%)
  expand Bill(dst,sizeof<array<u8,{n}>>(),{n}<6,4>(3) op word(0))
"""
    # The inner applications can expose commas shared with the outer one.
    nested = """codes Fee = Base=7 Spare=9
fragment Bill(place dst,syntax a,syntax b,syntax c,syntax d,syntax e,price:word=1)
  dst = price
pub fragment Use(place dst,syntax n=4)
  expand Bill(dst,{n}<{n}<6,4>.x,{n}<7,5>.y,4>(3),word(Fee::Base))
"""
    # A declared syntax default can supply the opening angle.
    partial = """codes Fee = Base=7 Spare=9
fragment Bill(place dst,syntax a,syntax b,price:word=word(Fee::Base))
  dst = price
pub fragment Use(place dst,syntax start=Name<6)
  expand Bill(dst,{start},4>(3),word(1))
"""
    # Required inputs can move across the range without taking a default.
    ranged = """codes Fee = Base=7 Spare=9
fragment Bill(place dst,syntax a,price:word,syntax extra)
  dst = price
pub fragment Use(place dst,syntax start=Name<6,syntax stop=4>(3),syntax extra=ignore)
  expand Bill(dst,start,stop,word(Fee::Base),..)
"""
    # One supplied opener groups three positions. Another input splits two.
    mixed = """codes Fee = Base=7 Spare=9
fragment Bill(place dst,syntax a,syntax b,syntax c,price:word=1)
  dst = price
pub fragment Use(place dst,syntax start=Name<6,syntax n=4)
  expand Bill(dst,{start},4,5>(3),{n}<6,4>(3),word(Fee::Base))
"""
    # Overriding only the first of two equal defaults can fill the price.
    paired = """codes Fee = Base=7 Spare=9
fragment Bill(place dst,syntax a,syntax b,syntax c,syntax d,price:word=1)
  dst = price
pub fragment Use(place dst,syntax first=Name<6,syntax second=Name<6)
  expand Bill(dst,{first},4,5>(3),{second},4,5>(3),word(Fee::Base))
"""
    # A comparison can pass a whole lexical fragment to a caller's helper.
    offered = """codes Fee = Base=7 Spare=9
fragment Worker(place dst,price:word=word(Fee::Base))
  dst = price
pub fragment Use(place dst,syntax op,syntax n=Name)
  expand op(dst,n<6,Worker,4>(3))
"""
    fixed = offered.replace("n<6", "Name<6")
    assert capture(fixed.replace("Base=7", "Base=8")) == capture(fixed)
    # Across two relays, the list still supplies Worker through the input
    # cmd. The private fragment named cmd has an unrelated price.
    relayed = """codes Fee = Base=7 Spare=9
fragment Worker(place dst,price:word=word(Fee::Base))
  dst = price
fragment cmd(place dst,price:word=word(Fee::Spare))
  dst = price
pub fragment Use(place dst,syntax op,syntax n=Name<6,syntax cmd=Worker)
  expand Pass(op,(dst,n,cmd,4>(3)))
fragment Pass(syntax op,syntax request)
  expand Wrap(op,(0,request))
fragment Wrap(syntax op,syntax nested)
  expand op(0,nested)
"""
    braced_column = """codes Fee = Base=7
codes Other = Base=17
fragment Read(place dst,syntax {c},price:word=word({c}::Base))
  dst = price
pub fragment Use(place dst)
  static for {c} in [Fee]
    static for `c` in [Other]
      expand Read(..)
"""
    saved = capture(braced_column)
    assert capture(braced_column.replace("Base=7", "Base=8")) != saved
    assert capture(braced_column.replace("Base=17", "Base=18")) == saved
    for column, operand in (("{c}", "{`c`}"), ("{`c`}", "{c}")):
        supplied = f"""codes Fee = Base=7
codes Other = Base=17
fragment Read(place dst,syntax key,price:word=word({{key}}::Base))
  dst = price
pub fragment Use(place dst,syntax `c`=Fee)
  static for {column} in [Other]
    expand Read(dst,{operand})
"""
        wrapped = supplied.replace("pub fragment Use(", "fragment Select(")
        wrapped += "pub fragment Use(place dst,syntax input=Fee)\n  expand Select(dst,input)\n"
        for input_case in (supplied, wrapped):
            saved = capture(input_case)
            assert capture(input_case.replace("Base=7", "Base=8")) != saved
            assert capture(input_case.replace("Base=17", "Base=18")) == saved
    # Two equal-arity readings put Fee in b or c. The default range needs c.
    forwarded = """codes Fee = Base=7 Spare=9
fragment Read(place dst,syntax c,price:word=word({c}::Base))
  dst = price
fragment Bill(place dst,syntax a,syntax b,syntax c,syntax d,syntax gap=..)
  expand Read(gap)
pub fragment Use(place dst,syntax n,syntax m)
  expand Bill(dst,n<6,4>(3),Fee,m<6,4>(3))
"""
    # Repeating the dot forwards c, which the loop rebinds. The new
    # loop name spare was not visible when the dot was written.
    dot = """codes Fee = Base=7
codes Far = Base=17
codes Local = Base=27
pub fragment Use(place dst,syntax op,syntax c=Local,syntax pair=(.))
  static for (c,spare) in [(Fee,Far)]
    expand op pair
"""
    saved = capture(dot)
    assert capture(dot.replace("Base=7", "Base=8")) != saved
    assert capture(dot.replace("Base=17", "Base=18")) == saved
    # The first dot belongs to Bill. Read gets c from Bill even inside Relay.
    assembled = "codes Local = Base=17\n" + forwarded.replace(
        "fragment Bill(", """fragment Relay(place dst,syntax c,syntax first,syntax last=.)
  expand Read({first}{last})
fragment Bill(""").replace("gap=..", "dot=.").replace("Read(gap)", "Relay(dst,Local,dot)")
    assert capture(assembled.replace("Base=17", "Base=18")) == capture(assembled)
    deep = """codes Fee = Base=7 Spare=9
fragment Hop0(place dst,syntax c,price:word=word({c}::Base))
  dst = price
"""
    deep += "".join(f"fragment Hop{i}(place dst,syntax c)\n  expand Hop{i-1}(dst,c)\n"
                    for i in range(1, 513))
    deep += "pub fragment Use(place dst)\n  expand Hop512(dst,Fee)\n"
    for current in (choices, bare, counted, nested, partial, ranged, mixed, paired, offered, relayed, forwarded, assembled, deep):
        old = capture(current)
        assert capture(current.replace("Base=7", "Base=8")) != old
        assert capture(current.replace("Spare=9", "Spare=10")) == old
    # Each column can independently supply a part of the same u8 input.
    prices = """codes Left = Width=1 Fee=3 Spare=5
codes Right = Width=2 Fee=4 Spare=6
fragment Bill(place dst,n:u8)
  dst = word(n)
fragment Relay(place dst,syntax k,syntax m,syntax n=m)
  static for U in [k]
    expand Bill(dst,
      U::{n})
fragment Forward(place dst,syntax k,syntax m,syntax op=Relay)
  expand op(..)
fragment Pick(place dst,syntax a,syntax b,syntax c,syntax d)
  static for (a,{b}) in [(Right,Fee)]
    expand Bill(dst,c::{d})
pub fragment Choose(place dst,syntax book=Left,syntax tag=Width)
  expand Pick(dst,book,tag,Left,Width)
"""
    client_helper = (prices.replace("Pick(place dst,", "Pick(place dst,syntax op,")
                     .replace("Choose(place dst,", "Choose(place dst,syntax op,")
                     .replace("Pick(dst,", "Pick(dst,op,").replace("Bill(dst,c::{d})", "op(dst,c::{d})"))
    # Identical selectors in separate loops read different private prices.
    separate = prices.partition("fragment Bill")[0] + """pub fragment Choose(place dst,syntax op)
  static for book in [Left]
    expand op(dst,book::Width +% book::Fee)
  static for book in [Right]
    expand op(dst,book::Width +% book::Fee)
"""
    bound = separate.replace("expand op(dst,book::Width +% book::Fee)",
                             "static n := book::Width + book::Fee\n    expand op(dst,n)")
    indirect = prices.replace("Bill(dst,c::{d})", "Forward(dst,c,{d})")
    for current in (prices, indirect, client_helper, separate, bound):
        old = capture(current)["templates"]
        for item in ("Width=1", "Width=2", "Fee=3", "Fee=4", "Spare=5", "Spare=6"):
            label = item.partition("=")[0]
            changed = current.replace(item, f"{label}=256")
            assert (capture(changed)["templates"] != old) == (label != "Spare")
    # The loop can read the price before the helper receives its operand.
    for term in ("static n := c::{d}\n    expand op(dst,n)",
                 "static for n in [c::{d}]\n      expand op(dst,n)",
                 "static if c::{d} > 254\n      expand op(dst,256)\n    static else\n      expand op(dst,1)"):
        current = client_helper.replace("expand op(dst,c::{d})", term)
        selected, = capture(current)["templates"]["Choose"]["expansions"]
        assert selected["constants"] == {"Left::Width": 1, "Right::Width": 2, "Left::Fee": 3, "Right::Fee": 4}
        fixed = current.replace("Pick(dst,op,book,tag", "Pick(dst,op,Left,Width")
        for expr, value in (("c::{d}", {"Left::Width": 1}), ("a::{d}", {"Right::Width": 2}),
                            ("c::{b}", {"Left::Fee": 3}), ("a::{b}", {"Right::Fee": 4})):
            selected, = capture(fixed.replace("c::{d}", expr))["templates"]["Choose"]["expansions"]
            assert selected["constants"] == value
    # The same spelling can read different catalogs on either side of an input.
    scoped_defaults = """codes Book = Fee=7
codes Price = Fee=4
fragment Read(place dst,a:word=Book::Fee,syntax Book=Price,b:word=Book::Fee)
  dst = a *% 10 +% b
pub fragment Choose(place dst)
  expand Read(dst)
"""
    old = capture(scoped_defaults)["templates"]
    for price in ("Fee=7", "Fee=4"):
        assert capture(scoped_defaults.replace(price, "Fee=8"))["templates"] != old
    # The helper name is chosen before the statement binds its columns.
    # That same column supplies an input width after both expansions.
    route = """codes First = Width=1
codes Second = Width=1
fragment Read_First(place dst,x:word[set::Width],syntax set)
  dst = x[0]
fragment Via(place dst,x,syntax key)
  expand Read_{key}(dst,x,key)
pub family Choose name
  static for book in [First]
    fn name(x:word[1]):word
      dst := 0
      static for book in [Second]
        expand Via(dst,x,book)
      return dst
"""
    old = capture(route)["templates"]
    assert capture(route.replace("Read_First", "Other"))["templates"] != old
    assert capture(route.replace("Second = Width=1", "Second = Width=2"))["templates"] != old
    assert capture(route.replace("First = Width=1", "First = Width=2"))["templates"] == old
    # Supplying T in a worker selects the helper Read_T before the
    # private T column passes Second through Via to size its input.
    worker = route.partition("pub family")[0] + """pub family Choose name {T}=First
  fn name(x:word[1]):word
    dst := 0
    static for T in [Second]
      expand Via(dst,x,{T})
    return dst
"""
    other = """fragment Read_T(place dst,x:word[set::Width],syntax set)
  dst = x[0]
"""
    for current, active in ((worker, False), (other + worker, True)):
        changed = current.replace("Second = Width=1", "Second = Width=2")
        assert (capture(changed)["templates"] != capture(current)["templates"]) == active
    # The column can match the supplied L or the completed name Left.
    # The same prefix written as a helper default keeps its own scope.
    joined = """codes Left = Width=1
codes Right = Width=2
codes Righteft = Width=3
fragment Read(place dst,syntax key=L,n:u8={key}eft::Width)
  dst = word(n)
pub fragment Choose(place dst,syntax column=Left)
  static for column in [Right]
    expand Read(dst,L)
"""
    for current, active in ((joined, (1, 2, 3)), (joined.replace("Read(dst,L)", "Read(dst)"), (1,))):
        old = capture(current)["templates"]
        for width in (1, 2, 3):
            changed = current.replace(f"Width={width}", "Width=256")
            assert (capture(changed)["templates"] != old) == (width in active)
    # Equal defaults can select different helpers when a caller overrides them.
    selected = """fragment Read_A(place dst,left:word[2])
  dst = left[0]
fragment Read_B(place dst,left:word[1])
  dst = left[0]
fragment Via(place dst,left,right,syntax op)
  expand op(..)
pub fragment Choose(place dst,x,y,syntax key=A,syntax other=A)
  expand Via(dst,x,y,Read_{key})
"""
    old = capture(selected)["templates"]
    assert capture(selected.replace("Read_{key}", "Read_{other}"))["templates"] != old
    # A caller's own helper can use .. to require left with a particular width.
    external = """fragment Via(place dst,left,right,syntax op)
  expand op(..)
pub fragment Choose(place dst,x,y,syntax key)
  expand Via(dst,x,y,key)
"""
    assert capture(external)["templates"] != capture(external.replace("dst,x,y,key", "dst,y,x,key"))["templates"]
    # A caller-supplied helper may require x:u8, even through .. or a syntax input.
    price_header = """codes Price = Fee=7 Other=4
fragment Via(place dst,syntax x,syntax key)
  expand key(..)
pub fragment Choose(place dst,syntax op)
"""
    for call in ("expand op(dst,Price::Fee)", "expand Via(dst,Price::Fee,op)",
                 "static x := Price::Fee\n  expand op(..)"):
        priced = price_header + "  " + call + "\n"
        old = capture(priced)["templates"]
        assert capture(priced.replace("Fee=7", "Fee=256"))["templates"] != old
        assert capture(priced.replace("Other=4", "Other=2"))["templates"] == old
    # Both providers write Pair<X,Y>. Their typed operands require different widths.
    (work / "widths.vive").write_text("pub type A = word[5]\npub type B = word[7]\npub type Pair<L,R> = L\n")
    for name, x, y in (("narrow", "A", "B"), ("wide", "B", "A")):
        (work / f"{name}.vive").write_text(f"""import widths (Pair, {x} as X, {y} as Y)
pub fragment Read(place out, xs:Pair<X,Y>)
  out = xs[0]
""")
    take = """import narrow as n
import wide as w
codes Gate = Open=1
pub fragment Take(place out, a, b, static flag=1)
  static if flag == Gate::Open
    expand n.Read(out,(a))
  static else
    expand w.Read(out,(a))
"""
    reviewed = capture(take)["templates"]
    for edit in (("Open=1", "Open=2"), ("(a)", "(b)"),
                 ("  static else", "    expand w.Read(out,(a))\n  static else")):
        assert capture(take.replace(*edit))["templates"] != reviewed
    same = take.replace("w.Read", "n.Read")
    assert capture(same.replace("Open=1", "Open=2"))["templates"] == capture(same)["templates"]
    loop = take.partition("  static if")[0].replace("place out, a, b", "syntax out, syntax a, syntax b")
    loop += "  static for i in ..Gate::Open\n    expand w.Read(out,a)\n"
    assert capture(loop.replace("Open=1", "Open=0"))["templates"] != capture(loop)["templates"]
    worker = """import wide as w
codes Gate = Open=1
pub family Build flag=1
  pub fn read(xs:word[5]):word
    out := 0
    static if flag != Gate::Open
      expand w.Read(out,xs)
    return out
"""
    assert capture(worker.replace("Open=1", "Open=2"))["templates"] != capture(worker)["templates"]
    # Even an empty mask requires a catalog. Both slots use the same shade.
    mask = tint.replace("Tint_R", "Tint_R_R").replace("Tint_B", "Tint_B_B").replace("Other", "Tint_B_R")
    mask += "  pub codes name columns cost:u8<Tint_{shade}_{shade}.mask>\n    One 0\n"
    old = capture(mask)["templates"]
    assert capture(mask.replace("Tint_B_B", "Missing"))["templates"] != old
    assert capture(mask.replace("Tint_B_R", "Missing"))["templates"] == old
    # Only the labels and their order determine positional fields.
    fields = tint.replace("Color=4", "Red=1 Blue=4")
    fields += "  pub record name ..Tint_{shade}:u8 derive copy forget\n"
    old = capture(fields)["templates"]
    assert capture(fields.replace("Red=1 Blue=4", "Blue=4 Red=1"))["templates"] != old
    assert capture(fields.replace("Blue=4", "Blue=6"))["templates"] == old
    record = """record Point x y:u8 derive copy forget
pub family Make name
  static for field i in Point(..)
    pub fn {field}():word => i
"""
    default = record.replace("Make name", "Make name source=Point(..)").replace("in Point(..)", "in source")
    pattern = default.replace("source=Point(..)", "suffix source=P{suffix}(..)")
    sibling = record.replace("  static for", "  codes Point = Z\n  static for")
    for reflected in (record, default, pattern, sibling):
        old = capture(reflected)["templates"]
        assert capture("codes Point = Z\n" + reflected)["templates"] == old
        assert capture(reflected.replace("x y:u8", "y x:u8"))["templates"] != old
        assert capture(reflected.replace("x y:u8", "x y:word"))["templates"] == old
    # The loop emits a sibling named Keys before the nested selector.
    generated = """codes Keys = other
codes Fee = x=7 other=9
pub family Make name
  static for kind in [codes]
    {kind} Keys = x
    static for item in Keys
      static amount := Fee::{item}
      pub fn name(k:word=amount):word => k
"""
    old = capture(generated)["templates"]
    assert capture(generated.replace("{kind}", "codes"))["templates"] == old
    assert capture(generated.replace("x=7", "x=8"))["templates"] != old
    supplied = generated.replace("Make name", "Make name kinds=[codes]").replace("in [codes]", "in kinds")
    constants = capture(supplied.replace("other=9", "other=9 spare=5"))["templates"]["Make"]["constants"]
    assert constants["Fee::x"] == 7 and "Fee::spare" not in constants
    variant = supplied.replace("[codes]", "[variant] cell=x").replace("{kind} Keys = x", "mobile {kind} Keys = {cell}")
    assert capture(variant)["templates"]["Make"]["constants"]["Fee::x"] == 7
    layout = """type Lane = u8
pub family Make name kind=record
  pub mobile kind name repr C x:Lane derive copy forget
"""
    assert capture(layout.replace("u8", "u32")) != capture(layout)
    handle = "pub family Make tag\n  pub opaque Handle_{tag}\n"
    assert capture(handle.replace("Handle_", "Ticket_")) != capture(handle)
    annotated = """codes Fee = x=7
pub family Make name
  static for kind cols in [codes columns]
    pub static kind name cols price:u8<Fee>
      Buy x
"""
    assert capture(annotated)["templates"]["Make"]["constants"]["Fee::x"] == 7
    frame = """pub family Make name
  static for flag op in [pub frame]
    flag {op} State x:u8
"""
    assert capture(frame)["templates"] == capture(frame.replace("flag {op}", "pub frame"))["templates"]
    table = """static table Widths
  9
pub family Make name
  static table Widths
    3
  static for n in Widths
    pub proc name(x:u8[n]) ok(=) err(=)
      return
"""
    assert capture(table)["templates"]["Make"]["selections"][0]["rows"] == [["3"]]
    projected = table.replace("Widths\n    3", "Widths =\n    static for width in [3]\n      {width}")
    assert capture(projected)["templates"]["Make"]["selections"][-1]["rows"] == [["3"]]
    # One table selects both a generated alias and its namesake catalog.
    origin = work / "layout.vive"
    raw = "record Raw x y:word derive copy forget\npub type Base = Raw\n"
    origin.write_text(raw)
    selector = """  codes Point = a b
  static table Choices
    P{suffix}(..)
    Point
  static for key in Choices
    static for item i in key
      static amount := Fee::{item}
      pub fn {item}(k:word=amount):word => k +% i
"""
    last = "type Last<X,Y> = Y"
    foreign = "record Foreign z w:word derive copy forget\ntype Last<X,Y> = Foreign"
    branch = "static if gate == 1\n  " + last
    point = "type Point = Last<word,Base>"
    part = "type Point = Last<word,Part>"
    for provider, siblings in (
        # A sibling shadows a provider name. Earlier provider aliases
        # keep their own binding, even when offered a different argument.
        ("type Last<X,Y> = Base", "record Base z w:word derive copy forget\n" + point),
        (last + "\nrecord Other z w:word derive copy forget", "type Other = Last<word,Base>\ntype Point = Other"),
        # Both declarations in a branch appear together.
        (last + "\nrecord Point z w:word derive copy forget",
         "static if gate == 1\n  type Other = Last<word,Base>\n  type Point = Other"),
        ("record Other z w:word derive copy forget",
         "static if gate == 1\n  type Other = Base\n  type Point = `Other`"),
        (foreign + "\nrecord Skip unused:word derive copy forget", branch + "\ntype Point = Last<Skip,Base>"),
        (foreign + "\ntype Part = Foreign", branch + "\n  type Part = Base\n" + part),
        # A sibling can appear after the alias but before the selector.
        (foreign + "\ntype Part = Foreign", branch + "\n" + part + "\ntype Part = Base"),
        (last + "\nrecord Part z w:word derive copy forget", part + "\nstatic if gate == 1\n  type Part = Base"),
        (last, point),
    ):
        rules = ("import layout (Base)\ncodes Fee = x=7 y=11 a=13 b=19 unused=3\n"
                 + provider + "\npub family Make suffix gate=1\n  " + siblings.replace("\n", "\n  ") + "\n" + selector)
        old = capture(rules)["templates"]
        for edit in (("x=7", "x=8"), ("b=19", "b=20")):
            assert capture(rules.replace(*edit))["templates"] != old, siblings
        assert capture(rules.replace("unused=3", "unused=4"))["templates"] == old, siblings
    origin.write_text(raw.replace("x y:", "y x:"))
    assert capture(rules)["templates"] != old
    # A quoted collection keeps its literal root through interpolation.
    shadowed = "codes Keys = Key=3\ncodes Alt = Key=4\npub family Make name Keys=Alt\n"
    for decl in (
        "  static for tag i in `Keys`\n    pub fn {tag}():word => i\n",
        "  static for book in [`Keys`]\n    static for tag i in book\n      pub fn {tag}():word => i\n",
        "  pub record {name} data:u8[`Keys`::Key] derive copy forget\n",
        "  pub codes {name} columns n:u8<`Keys`.mask>\n    One Key\n",
    ):
        recipe = shadowed + decl
        old = capture(recipe)["templates"]
        assert capture(recipe.replace("Key=3", "Key=5"))["templates"] != old
        assert capture(recipe.replace("Key=4", "Key=5"))["templates"] == old
    marked = shadowed.replace("Keys=Alt", "{Keys}=Alt") + "  pub codes name columns n:u8<{Keys}>\n    One Key\n"
    assert capture(marked.replace("Key=4", "Key=5"))["templates"] != capture(marked)["templates"]
    selected = """codes Keys = A B
pub family Make name enabled=1
  static if enabled == 1
    static for suffix in Keys
      pub record {name}{suffix} m n:word derive copy forget
"""
    old = capture(selected)["templates"]
    grouped = selected.replace("== 1", "==1").replace("m n:word", "m:word n:word")
    assert capture(grouped)["templates"] == old
    # A bound name before its own colon is literal. Before another grouped field it substitutes.
    names = "pub family Make name key\n  pub record {name} key value:word derive copy forget\n"
    assert capture(names) != capture(names.replace("key value:", "key:word value:"))
    for edit in (("A B", "B"), ("== 1", "== 0"), ("n:word", "n:u8")):
        assert capture(selected.replace(*edit))["templates"] != old
    field = """codes Size = Cells=1 count=5
pub family Make name count=Cells
  pub record {name} derive copy forget
    data:word[Size::{count}]
"""
    old = capture(field)["templates"]
    implicit = field.replace("  pub record", "  places: word[Size::{count}]\n  pub record")
    assert capture(implicit.replace("data:word[Size::{count}]", "data"))["templates"] == old
    # A caller can replace Cells with the member literally named count.
    assert capture(field.replace("count=5", "count=4"))["templates"] != old
    assert capture(field.replace("Cells=1", "Cells=2"))["templates"] != old
    fixed = field.replace("::{count}", "::Cells")
    assert capture(fixed.replace("count=5", "count=4"))["templates"] == capture(fixed)["templates"]
    dynamic = """pub family Limits name maximum
  pub domain {name} = 0..=maximum
"""
    assert capture(dynamic)["templates"] != capture(dynamic.replace("0..", "1.."))["templates"]
    scoped = """pub family Make {name} count
  places: word
  pub record {name} n derive copy forget
  namespace {name}
    places: u8
    arithmetic wrapping
    pub fn next x -> y => x + 1
    pub fn start(n=count):word => word(n)
"""
    old = capture(scoped)["templates"]
    for edit in (("places: word", "places: u16"), ("wrapping", "checked"),
                 ("record {name}", "record name"), ("namespace {name}", "namespace name")):
        assert capture(scoped.replace(*edit))["templates"] != old
    leaves = """pub family Build name
  asm fn {name}Native n:word -> y:word
    target x86_64
    instructions
      movq %[n], %[y]
  end
  pub fn {name}(x:word=3):word = core(out)
    set out 7
    return ok
  end
"""
    old = capture(leaves)
    assert capture(leaves.replace("out", "value")) == old
    assert capture(leaves.partition(" = core(")[0] + " => 7\n") == old
    for edit in (("n:word", "n:u8"), ("=3", "")):
        assert capture(leaves.replace(*edit))["templates"] != old["templates"]
    # Removing the last selected instruction can invalidate an existing client.
    gate = """codes Ink = Red=7
asm fragment Emit n
  static if n == 7
    movq ${n}, %[width]
pub family Make flag=0
  asm fn lanes -> width:word
    target x86_64
    instructions
      static enabled := Ink::Red
      static if flag == 1
        expand Emit enabled
      static else
        expand Emit enabled
        expand Emit 4
  end
"""
    reviewed = capture(gate)["templates"]
    assert capture(gate.replace("Red=7", "Red=4"))["templates"] != reviewed
    direct = gate.replace("expand Emit enabled", "expand Emit Ink::Red").replace("${n}", "$7")
    assert capture(direct.replace("Red=7", "Red=4"))["templates"] != capture(direct)["templates"]
    removed = gate.replace("static else\n        expand Emit enabled", "static else")
    assert capture(removed)["templates"] != reviewed
    counted = gate.replace("static if n == 7", "static for i in ..n")
    assert capture(counted.replace("Red=7", "Red=0"))["templates"] != capture(counted)["templates"]
    literal = gate.replace("n == 7", "true")
    shadowed = gate.replace("  static if n", "  static n := 7\n  static if n")
    for body in (literal, shadowed):
        assert capture(body)["templates"] == capture(body.replace("Red=7", "Red=4"))["templates"]
    # Forwarding a caller’s key can select an empty assembly clause.
    instructions = """asm fragment Emit_A n
  movq ${n}, %[width]
asm fragment Emit_B n
  static if n == 4
    movq ${n}, %[width]
asm fragment Via key
  static for row in [key]
    expand Emit_{row} 7
pub asm fragment Make a=A b=A
  expand Via a
"""
    old = capture(instructions)["templates"]
    assert capture(instructions.replace("expand Via a", "expand Via b"))["templates"] != old
    assert capture(instructions.replace("movq", "mov"))["templates"] == old
    # The caller can override the tag and dispatch each row's first field.
    offered = """asm fragment Emit_A
  movq $3, %[width]
asm fragment Emit_B(price=7)
  movq ${price}, %[width]
pub asm fragment Give(put, tag=A, items=[(Emit_{tag},1)])
  expand put(items)
"""
    old = capture(offered)["templates"]
    assert capture(offered.replace("price=7", "price"))["templates"] != old
    # Two identical spellings can name different private emitters.
    wire = work / "emitter.vive"
    relay = """asm fragment Emit_B(price=97)
  movq ${price}, %[width]
asm fragment Render(keys)
  static for selected in keys
    expand selected
asm fragment Apply(items)
  static for (key,other) in items
    expand Render([key])
pub asm fragment Relay(first, items=[(first,Emit_B)])
  expand Apply(items)
"""
    wire.write_text(relay)
    local = """import "emitter.vive" (Relay)
asm fragment Emit_B(price=7)
  movq ${price}, %[width]
pub asm fragment Give
  expand Relay(Emit_B)
"""
    old = capture(local)["templates"]
    assert capture(local.replace("price=7", "price"))["templates"] != old
    wire.write_text(relay.replace("price=97", "price"))
    assert capture(local)["templates"] == old
    output = "type Width = u16\npub signature Read():Width\n"
    assert capture(output)["referencedTypes"] != capture(output.replace("u16", "u32"))["referencedTypes"]
    group = "record Item n:u16\nrecord Row a b:Item\npub signature Read x.a(n):&Row\n"
    old = capture(group)
    assert capture(group.replace("u16", "u32"))["referencedTypes"] != old["referencedTypes"]
    assert capture(group.replace("x.a(n)", "x.b(n)"))["templates"] != old["templates"]

    # Callers can project both fields without importing the two record names.
    tree = "record Leaf n:word\nrecord Branch child:Leaf\npub type Tree = Branch\n"
    old = capture(tree)
    assert capture(tree + "record Scratch x:word\n") == old
    branch = old["types"]["Tree"]["resolved"]["name"]
    leaf = old["referencedTypes"][branch]["fields"][0]["ty"]["name"]
    assert capture(tree.replace("n:word", "size:word"))["referencedTypes"][leaf]["fields"][0]["name"] == "size"

    # The public alias exposes a private packed field, including its byte order.
    packet = "packed P key:u16le\npub type Words = bytes<P>\n"
    old = capture(packet)
    assert capture(packet + "packed Scratch x:u32be\n") == old
    new = capture(packet.replace("u16le", "u16be"))
    assert old["referencedTypes"] != new["referencedTypes"]

    # The cut keeps Packet's key. A private implementation read stays private.
    shadows = """type key = bytes<u24be>
type u16le = bytes<u24be>
type Local = bytes<u24be>
type data = bytes<u24be>
packed Packet key:u16be
fn cells(data:bytes) -> result:bytes<Packet>@data
  return data.Packet
pub fragment Read(place dst, place src, syntax {T}=u16le, syntax e=cells(src)?[1..].key[0])
  dst = src.{T}[0] ^ e ^ src.Local[0]
signature Input(data:bytes<Packet>)
pub family Get(Name, {K}=key, e=row.data.key[0])
  pub fn Name(..row:Input):word
    return row.data[1..].{K}[0] ^ e
"""
    # The first arm fixes the layout even when the chosen arm lends raw bytes.
    choice = shadows.partition("signature Input")[0].replace(
        "cells(src)?[1..].key[0]", "((if src.len < 2 then cells(src)? else src)[1..].key[0])")
    types = shadows.partition("pub fragment")[0]
    local_packet = types + """fn pair(src:bytes) -> body:bytes<Packet>@src, n:word
  return src.Packet, 0
pub fragment Read(place dst, place src, syntax {T}=key)
  body, n := pair(src)?
  place saved = body
  dst = saved.{T}[n]
"""
    worker_packet = types + """pub family Get(Name, e=saved.key[0])
  pub fn Name(src:bytes):word
    saved:bytes<Packet> := src[..]
    x := e
    return e +% x
"""
    assert capture(worker_packet) == capture(worker_packet.replace("x := e", "x := e\n    key := src[..]"))
    shadowed = worker_packet.replace("    x := e", """    if src.len < 5
      saved:bytes := src[..]
      return e
    x := e""")
    both = capture(shadowed)
    assert both != capture(shadowed.replace("key:u16be", "key:u16le"))
    assert both != capture(shadowed.replace("type key = bytes<u24be>", "type key = bytes<u24le>"))
    for example in (shadows, choice, local_packet, worker_packet):
        pinned = capture(example)
        assert pinned == capture(example.replace("u24be", "u32le"))
        assert pinned["referencedTypes"] != capture(example.replace("key:u16be", "key:u16le"))["referencedTypes"]

    # An open first arm accepts both a slice and a typed octet view.
    prefix = "type key = bytes<u16be>\npacked Packet key:u16le\n"
    open_read = """pub fragment Read(place dst, place b, place c, place n, syntax {K}=key)
  tmp := if n == 0 then b[..] else c.Packet
  dst = tmp.{K}[0]
"""
    worker = """pub family Get(Name, {K}=key)
  pub fn Name(b:slice<u8>, c:bytes, n:word):word
    tmp := if n == 0 then b[..] else c.Packet
    return tmp.{K}[0]
"""
    array_read = open_read.replace("tmp :=", "local:u8[2] := [2,1]\n  tmp :=").replace("b[..]", "local[..]")
    rows = open_read.replace("tmp := if n == 0 then b[..] else c.Packet", "tab := [c,c]\n  tmp := tab[n].Packet")
    table_input = rows.replace("tab := [c,c]\n  tmp := tab", "tmp := b")
    generic = """type Fields<I> = bytes<Packet>
fn load<T:integer>(src:bytes, i:T) -> out:Fields<T>@src => src.Packet
"""
    returned = generic + open_read.replace("c.Packet", "load(c,n)?")
    explicit = returned.replace("load(c,n)?", "load<word>(c,n)?")
    nested = returned.replace("tmp :=", "peer := load(c,n)?\n  tmp :=")
    nested = nested.replace("else load(c,n)?", "else (if n == 1 then peer else c.Packet)")
    nested_open = open_read.replace("else c.Packet", "else (if n == 1 then c.Packet else b[..])")
    examples = [(open_read, (True, True)), (nested_open, (True, True)),
                (worker.replace("slice<u8>", "view<u8>"), (False, True))]
    examples.extend((body, (True, False)) for body in (worker, array_read, rows, table_input, returned, explicit, nested))
    for body, expected in examples:
        original = capture(prefix + body)
        packet_changed = original != capture(prefix.replace("key:u16le", "key:u16be") + body)
        alias_changed = original != capture(prefix.replace("bytes<u16be>", "bytes<u16le>") + body)
        assert (packet_changed, alias_changed) == expected, body

    quoted = """type Key = bytes<u16le>
type Local = bytes<u16be>
fragment Take(place dst, place src, syntax pick)
  dst = src.{pick}[0]
pub fragment Decode(place dst, place src, syntax {c}=Local)
  static for c in [Key]
    expand Take(dst,src,`c`)
"""
    assembled = quoted.replace("src.{pick}", "src.Lane{pick}").replace("type ", "type Lane")
    default = assembled.replace("syntax pick)", "syntax {pick}, syntax e=src.Lane{pick}[0])")
    default = default.replace("dst = src.Lane{pick}[0]", "dst = e")
    peers = quoted.replace("syntax {c}=Local", "syntax c=Chosen")
    peers = peers.replace("for c in [Key]", "for (c,{`c`}) in [(Local,Key)]")
    for example in (quoted, assembled, default, peers):
        selected = capture(example)
        assert selected == capture(example.replace("u16be", "u32be"))
        assert selected != capture(example.replace("u16le", "u16be"))

    named = """type Left = u16
type Right = u32
fragment Width(place dst, syntax pick, n:word=word({pick}.bit_width))
  dst = n
fragment Choose(place dst, syntax {`T`})
  static for (T,{`T`}) in [(Left,Right)]
    expand Width(dst,{`T`})
pub fragment Read(place dst)
  expand Choose(dst,{Beta})
"""
    chosen = capture(named)
    assert chosen == capture(named.replace("u16", "u64"))
    assert chosen != capture(named.replace("u32", "u64"))
    assert chosen != capture(named.replace("Width(dst,{`T`})", "Width(dst,T)"))

    writes = """type Wide = bytes<u64be>
type Narrow = bytes<u16le>
fragment Store(place data, syntax key)
  data.{key}[0] = 513
fragment Relay(place data, syntax key)
  expand Store(data,{key})
fragment Choose(place data, syntax {T})
  static for {Beta} in [Narrow]
    expand Relay(data,{T})
pub fragment Put(place data)
  static for {Beta} in [Wide]
    expand Choose(data,{Beta})
"""
    rebound = writes.replace("{Beta} in [Narrow]", "{T} in [Narrow]")
    direct = rebound.replace("expand Relay(data,{T})", "data.{T}[0] = 513")
    for example, selected in ((writes, "u64be"), (rebound, "u16le"), (direct, "u16le")):
        contract = capture(example)
        for layout in ("u64be", "u16le"):
            edited = capture(example.replace(layout, "u32be"))
            assert (contract != edited) == (layout == selected)

    # Only the named input follows its column, even if all three
    # operands have the same supplied spelling.
    siblings = writes.partition("fragment Relay")[0] + """type Old = bytes<u32le>
fragment Work(place data,syntax key,syntax other,syntax peer)
  static for key in [Narrow]
    static for other in [Wide]
      expand Store(%s)
pub fragment Put(place data)
  expand Work(data,Old,Old,Old)
"""
    for operand, selected in (("..", "u16le"), ("data,key", "u16le"), ("data,peer", "u32le")):
        example = siblings % operand
        contract = capture(example)
        for ty in ("u16le", "u64be", "u32le"):
            assert (capture(example.replace(ty, "u24be")) != contract) == (ty == selected)

    labels = """domain A_left = 1..=11
domain A_right = 1..=13
domain B_right = 1..=17
fragment Limit(place dst, syntax k, value:word=word({k}.max))
  dst = value
pub fragment Quote(place out, syntax key=left)
  static for (stem,side) in [(A,key)]
    expand Limit(out,{stem}_{side})
"""
    contract = capture(labels)
    for number in (11, 13, 17):
        edited = capture(labels.replace(f"1..={number}", "1..=19"))
        assert (edited != contract) == (number != 17)

    reader = """codes A_left = Pick=7
fragment Limit(place dst, syntax k, value:word=word({k}::Pick))
  dst = value
fragment Read(place dst, syntax bag)
  static for side in [right]
    static for pick in bag
      expand Limit(dst,{pick})
pub fragment Here(place dst, syntax side, syntax bag)
  static for side in [right]
    expand Read(dst,{bag})
"""
    forwarded = """import "impl.vive" (Here)
codes A_left = Pick=11
codes A_right = Pick=13
pub fragment Quote(place out, syntax side=left)
  expand Here(out,side,[A_{side}])
"""
    (work / "impl.vive").write_text(reader)
    contract = capture(forwarded)
    for number in (11, 13):
        assert capture(forwarded.replace(f"Pick={number}", "Pick=19")) != contract
    (work / "impl.vive").write_text(reader.replace("Pick=7", "Pick=19"))
    assert capture(forwarded) == contract

    lanes = """type A_left = bytes<u24le>
type LaneA_left = bytes<u16be>
type LaneA_right = bytes<u32le>
type LaneB_left = bytes<u64be>
fragment Write(place data, syntax items)
  static for side in [right]
    static for item in items
      data.{item}[0] = 513
      data.Lane{item}[1] = 515
pub fragment Store(place data, syntax side, syntax bag)
  static for side in [right]
    expand Write(data,{bag})
"""
    writes = """import "impl.vive" (Store)
type A_left = bytes<u16le>
type A_right = bytes<u32be>
pub fragment Set(place data, syntax key=left)
  expand Store(data,key,[A_{key}])
"""
    (work / "impl.vive").write_text(lanes)
    layouts = capture(writes)["referencedTypes"].values()
    assert {t["resolved"]["kind"] for t in layouts} == {
        "bytes<u16le>", "bytes<u32be>", "bytes<u16be>", "bytes<u32le>"}

    (work / "impl.vive").write_text("""type Cell = bytes<u16be>
pub fragment Read(place dst, place src, syntax items)
  static for {T} in items
    dst = src.{T}[0]
""")
    rows = """import "impl.vive" (Read)
type Cell = bytes<u16le>
pub fragment Decode(place dst, place src, syntax items=[Cell])
  expand Read(dst, src, items)
"""
    assert {t["resolved"]["kind"] for t in capture(rows)["referencedTypes"].values()} == {"bytes<u16le>"}

    (work / "impl.vive").write_text(source)
    forwarded = capture('pub import "impl.vive" (choose as pick, Schema as Box)\n')
    assert list(forwarded["procedures"]) == ["pick"] and list(forwarded["types"]) == ["Box"]
    assert not forwarded["templates"]
    assert forwarded["procedures"]["pick"]["definition"] == ["review@1/impl.vive", "choose"]
    assert forwarded["methods"]["Box"]["count"]["definition"] == ["review@1/impl.vive", "Schema_count"]

    # The union of effects stays fixed when a second specialization calls tick.
    def adjust(first):
        source = ("pub method adjust<P> in val seed:word out?:word ok out err -\n"
                  "extern c threadsafe fn tick(key:word) = custom nowait bump@key\n")
        for ty, tick in (("u8", first), ("word", True)):
            source += f"pub proc by_{ty} in val x:word y?:word ok y err -\n"
            if tick:
                source += "  call tick x ?\n"
            source += f"  set y x\n  return ok\nend\nbind adjust<{ty}> by_{ty}\n"
        (work / "impl.vive").write_text(source)
        return capture("pub import impl (adjust)\n")["procedures"]["adjust"]["bindings"]

    assert adjust(False) != adjust(True)

    # ask<Pass,word> needs adjust<word> through a private receiver worker.
    impl = work / "impl.vive"
    wrapper = impl.read_text() + """pub opaque record Pass
pub method forward<R,P> in val seed:word out?:word ok out err -
fn via<P>(val x:word):word => adjust<P>(x)?
bind forward<Pass,_> via
pub fn ask<R,P>(n:word):word => forward<R,P>(n)?
"""
    impl.write_text(wrapper)

    def bindings(selection):
        return capture(f"pub import impl ({selection})\n")["referencedBindings"]

    old = {s: bindings(s) for s in ("ask", "Pass")}
    impl.write_text(wrapper.replace("bind adjust<word>", "bind adjust<u32>"))
    for s, before in old.items():
        assert bindings(s) != before

    # visit<i8> falls back to first. An exact word override cannot discharge
    # the fallback's integer range requirement for i8.
    fallback = """fn first<T:integer>(n:T):word => if n == 1 then 1 else 0
fn exact(n:word):word => 0
bind first<word> exact
pub fn visit<T>(n:T):word => first(n)?
"""
    old = capture(fallback)
    assert capture(fallback.replace("== 1", "== 128"))["referencedBindings"] != old["referencedBindings"]

    # The i8 override of outer skips the range check. A direct call does not.
    guarded = """fn test<T:integer>(n:T):word => if n == 128 then 1 else 0
fn inner<T>(n:T):word => test(n)?
fn outer<T>(n:T):word => inner(n)?
fn wide(n:word):word => 20
fn small(n:i8):word => 10
bind inner<word> wide
bind outer<i8> small
pub fn visit<T>(n:T):word => outer(n)?"""
    old = capture(guarded)
    assert capture(guarded + " +% inner(n)?")["procedures"]["visit"] != old["procedures"]["visit"]

    # The same private target cannot serve visit<word,u32> after a tuple swap.
    pairs = """method pair<P,Q> in out?:word ok out err -
fn exact():word => 9
bind pair<word,u32> exact
fn step<A,B>():word => pair<A,B>()?
pub fn visit<A,B>():word => step<A,B>()?
"""
    old = capture(pairs)
    changed = capture(pairs.replace("pair<A,B>", "pair<B,A>"))
    assert changed["referencedBindings"] == old["referencedBindings"]
    assert changed["procedures"]["visit"] != old["procedures"]["visit"]

    # A private helper can discharge the binding before the generic caller
    # inherits any requirements. Swapping its tuple still changes spawn safety.
    closed = pairs.replace("=> step<A,B>", "=> step<word,u32>") + """extern c fn host() -> out:word = query
fn foreign():word => host()?
bind pair<u32,word> foreign
"""
    old = capture(closed)
    changed = capture(closed.replace("pair<A,B>", "pair<B,A>"))
    assert changed["procedures"]["visit"] != old["procedures"]["visit"]

    # An unsafe override can also be reached after a recursive tuple swap.
    pure = """extern c fn host() -> out:word = query
fn unsafe_leaf():word => host()?
fn pair<P,Q>():word => 2
bind pair<u32,word> unsafe_leaf
fn step<P,Q>(d:word):word
  if d == 0
    return pair<P,Q>()?
  return step<P,Q>(d -% 1)?
pub fn visit<A>():word => step<word,A>(1)?
"""
    old = capture(pure)
    override = capture(pure + "bind pair<word,word> unsafe_leaf\n")
    switched = capture(pure.replace("return step<P,Q>", "return step<Q,P>"))
    assert override["referencedBindings"] != old["referencedBindings"]
    assert switched["procedures"]["visit"] != old["procedures"]["visit"]

    # Both calls select pair. Only the first has to satisfy isolation.
    calls = pure.split("pub fn visit")[0] + """pub fn visit<A,B>():word
  isolated invoke step<{first},word>(1, x)?
  y := step<{last},word>(1)?
  return x +% y
"""
    before = capture(calls.format(first="A", last="B"))
    after = capture(calls.format(first="B", last="A"))
    assert before["procedures"]["visit"] != after["procedures"]["visit"]

    # The unrelated unsafe override already excludes workerSafe from the ABI.
    # Removing threadsafe from the fallback also breaks spawning visit<word>.
    trusted = pure.replace("=> 2", "=> read_safe()?") + "extern c threadsafe fn read_safe() -> out:word = reader\n"
    before = capture(trusted)
    assert capture(trusted.replace("threadsafe ", ""))["referencedBindings"] != before["referencedBindings"]

    (work / "policy.vive").write_text("""pub domain Digit = 0..=9
pub family Reader(name)
  pub fn name(x:Digit):word => word(x)
pub interface Worker
  fn apply(edit self:Self)
""")
    callbacks = capture("""pub import "policy.vive" (Worker as Action)
pub extern c noescape default_fp fn enter<W>(edit worker:W) = vv_with_default_fp via Action.apply<W>
""")["procedures"]
    duty, = callbacks["enter"]["requires"]
    assert duty["binding"]["method"] == "::".join(callbacks["Action_apply"]["definition"])
    assert duty["binding"]["types"] == [{"var": {"name": "W"}}]

    (work / "other.vive").write_text((work / "policy.vive").read_text())
    left = capture("pub import policy (Digit, Reader)\n")
    right = capture("pub import other (Digit, Reader)\n")
    assert left["types"]["Digit"] == capture("pub import policy (Digit, Digit as D)\n")["types"]["Digit"]
    assert left["types"]["Digit"] != right["types"]["Digit"]
    assert left["templates"]["Reader"] != right["templates"]["Reader"]

    pair = capture("""import "policy.vive" (Worker as First)
import "other.vive" (Worker as Second)
pub fn visit<W>(edit worker:W)
  First.apply(edit worker)?
  Second.apply(edit worker)?
""")
    bindings = {d["binding"]["method"] for d in pair["procedures"]["visit"]["requires"]}
    assert bindings == {"review@1/policy.vive::Worker_apply", "review@1/other.vive::Worker_apply"}

    (work / "maker.vive").write_text("""pub family Maker(name)
  interface Fetch
    fn get(edit self:Self) -> value:word
  pub fn name(n:word):word
    action:Fetch := fn
      return n
    using action
    return Fetch.get(edit action)?
""")
    made = capture('import "maker.vive" (Maker)\ninstantiate Maker(answer)\n')
    assert list(made["procedures"]) == ["answer"]

    table = "pub table values u16 offsets starts u8\n  257 3\n  5 8\n"
    before = capture(table)["tables"]
    moved = table.replace("257 3\n  5", "257\n  3 5")
    after = capture(moved)["tables"]
    assert before["values"] == after["values"] and before["starts"] != after["starts"]
    # sample.rows still uses the offset worker even without a spelling for starts.
    for data, expected in ((table, before), (moved, after)):
        (work / "impl.vive").write_text(data)
        selected = capture("pub import impl (values as sample)\n")
        index = selected["tables"]["sample"]["header"][-2]
        assert selected["referencedTables"][index]["cells"] == expected["starts"]["cells"]

    held = (METHODS / "callbacks.vive").read_text().replace("pub proc forwarded", "proc forwarded")
    call, = capture(held)["procedures"]["hold"]["applications"]
    assert {"kind": "disposeOnFault", "parameter": "T"} in call["requires"]

    # The fallback has a different resource path from the exact worker.
    source = """extern c threadsafe fn flush(id:word) = external_flush effect sync@id
pub record Pair
  left right:word
fn second(a b:word)
  invoke flush(b)?
fn action<T>(a b:word)
  invoke flush(a)?
bind action<u32> second
fn via<P>(edit pair:Pair)
  invoke action<P>(pair.right, pair.left)?
pub fn visit<A>(edit pair:Pair)
  permit[sync@pair.right] invoke via<A>(pair)?
"""
    before = capture(source)
    changed = capture(source.replace("flush(a)", "flush(b)"))
    assert before["referencedBindings"] != changed["referencedBindings"]
    changed = capture(source.replace("sync@pair.right", "sync@pair.left"))
    assert before["procedures"]["visit"] != changed["procedures"]["visit"]

    # Calling a private child worker adds coordinate slots on both sides
    # of the permission. Each supplied method still observes public slot 1.
    source = """extern c threadsafe fn flush(id:word) = external_flush effect sync@id
pub record Pair
  first second:word
fn via<P>(edit child:mutslice<word>, edit pair:Pair)
  invoke flush(pair.first)?
fn other(edit child:mutslice<word>, edit pair:Pair)
  invoke flush(pair.second)?
bind via<u32> other
pub fn visit<A>(edit child:mutslice<word>, edit pair:Pair)
  permit[sync@pair.first] invoke via<A>(child,pair)?
"""
    inventory = capture(source)
    call, = inventory["slices"]["visit"][""]["applications"]
    binding = inventory["referencedBindings"][call["name"]]
    exact, = binding["targets"]
    assert call["requires"][0]["permissions"] == ["sync@1.first"]
    for effects in (exact[1]["effects"], binding["fallback"]["bodyEffects"]):
        assert effects[0]["resource"]["input"]["slot"] == 1

    lib = package(work, "children🌱", source)
    promise = invoke(lib, "contract", "--entry", "visit")
    (lib / "api.json").write_text(json.dumps(promise))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    # Inserting another worker renumbers the method without changing its grant.
    (lib / "lib.vive").write_text("fn earlier(edit c:mutslice<word>):word => 0\n" + source)
    invoke(lib)
    (lib / "lib.vive").write_text(source.replace("sync@pair.first", "sync@pair.second"))
    invoke(lib, error="visit.requires now needs")

    test = "pub fn test<T:integer>(edit a b:mutslice<word>, n:T):word => if n == 1 then 1 else 0\n"
    before = capture(test)["slices"]["test"]
    after = capture(test.replace("== 1 ", "== 128 "))["slices"]["test"]
    assert all(before[form]["requires"] != after[form]["requires"] for form in before)

    # Disjoint windows still share a saved-word stack. The default can
    # write the independent descriptor, whichever position it occupies.
    inputs = "child:mutslice<word> a:mutbytes b:mutbytes c:mutbytes"
    model = f"""proc deliver<T> in {inputs} ok = err =
  save c 19
  return ok
end
proc other in {inputs} ok = err =
  save b 19
  return ok
end
bind deliver<u32> other
pub proc windows<T> in child:mutslice<word> x:mutbytes y:mutbytes ok = err =
  call deliver<T> child x[0,1] x[1,1] y ?
  return ok
end
"""
    client = work / "caller.vive"
    client.write_text("""import lib (windows)
pub proc answer in child:mutslice<word> a:mutbytes b:mutbytes ok = err =
  call windows<word> child a b ?
  return ok
end
""")
    check = [ROOT / "vive", "check", client]
    api = [ROOT / "vive", "api", work / "lib.vive"]
    previous = capture(model)
    binding = json.loads(subprocess.check_output(api))["bindings"]
    subprocess.run(check, check=True, stdout=subprocess.DEVNULL)
    call, = previous["slices"]["windows"][""]["applications"]
    assert sorted(u["position"] for u in call["requires"] if "ifShared" not in u and "ifCaptured" not in u) == [1, 2]
    assert {"kind": "sharedBank", "position": 3, "ifShared": 2} in call["requires"]
    for changed in (model.replace("save c", "save b"), model.replace("x[1,1] y", "y x[1,1]")):
        assert capture(changed) != previous
        assert json.loads(subprocess.check_output(api))["bindings"] != binding
        failure = subprocess.run(check, capture_output=True)
        assert failure.returncode and b"shares its auxiliary bank with 'deliver." in failure.stderr, failure

    # Two overrides preserve different inputs. Swapping them in a
    # private helper leaves the aggregate read-only set unchanged.
    scalars = """fn deliver<T>(edit a b c:word)
  return
fn first(edit a b c:word)
  c = 19
fn second(edit a b c:word)
  b = 19
bind deliver<word> first
bind deliver<u32> second
fn via<T>(edit a b c:word)
  invoke deliver<T>(a,b,c)?
pub fn use<T>(edit x y z:word)
  invoke via<T>(x,y,z)?
"""
    client.write_text("""import lib (use)
pub fn answer(edit x y:word)
  invoke use<word>(x,x,y)?
""")
    before = capture(scalars)["procedures"]["use"]
    binding = json.loads(subprocess.check_output(api))["bindings"]
    subprocess.run(check, check=True, stdout=subprocess.DEVNULL)
    after = capture(scalars.replace("(a,b,c)", "(a,c,b)"))["procedures"]["use"]
    assert before["readOnly"] == after["readOnly"] and before["applications"] != after["applications"]
    assert json.loads(subprocess.check_output(api))["bindings"] != binding
    failure = subprocess.run(check, capture_output=True)
    assert failure.returncode and b"verified read-only scalar" in failure.stderr, failure

    # A different implementation can keep each owner's storage. Neither
    # position appears in the permission common to all implementations.
    owners = """pub record Pool p:destinations<word>
pub proc select<K>(a:Pool,b:Pool) ok = err =
  return ok
end
proc left(a:Pool,b:Pool) ok = err =
  locals k:ref<Pool>
  ref.local k a
  drop k
  return ok
end
proc right(a:Pool,b:Pool) ok = err =
  locals k:ref<Pool>
  ref.local k b
  drop k
  return ok
end
bind select<word> right
bind select<u32> left
pub proc hold<T>(a:Pool,b:Pool) ok = err =
  call select<T> a b ?
  return ok
end
"""
    watch = """import lib as p
pub proc watch(read a:p.Pool,b:p.Pool) ok = err =
  call p.hold<word> a b ?
  return ok
end
"""
    # The private helper needs a preserved input even if both public
    # inputs accept edits. An exact binding can skip ensure's loan.
    conditional = """pub record Pool p:destinations<word>
pub record Box<T> item:T
proc choose<K>(a:Box<K>,b:Box<K>) ok = err =
  locals key:ref<K>
  ref.local key b.item
  drop key
  return ok
end
proc safe(a:Box<word>,b:Box<word>) ok = err =
  return ok
end
bind choose<word> safe
proc ensure<K>(read a:Box<K>) ok = err =
  locals key:ref<K>
  ref.local key a.item
  drop key
  return ok
end
proc quiet(read a:Box<Pool>) ok = err =
  return ok
end
bind ensure<Pool> quiet
proc helper<T>(read a:Box<T>,b:Box<T>) ok = err =
  call choose<T> a b ?
  call ensure<T> a ?
  return ok
end
pub proc hold<T>(edit row:Box<T>,edit alt:Box<T>) ok = err =
  call helper<T> row alt ?
  return ok
end
"""
    mutable = """import lib as p
pub proc watch(edit row:p.Box<p.Pool>,edit alt:p.Box<p.Pool>) ok = err =
  call p.hold<p.Pool> row alt ?
  return ok
end
"""
    # Both positions need preservation on every call. Changing which
    # public input supplies each slot adds no condition to the method.
    both = conditional.replace("edit ", "").replace("read a:Box<T>,b", "read a:Box<T>,read b")
    assert capture(both) == capture(both.replace("helper<T> row alt", "helper<T> alt row"))

    dormant = conditional.replace("  call helper", "  return ok\nunused:\n  call helper")
    direct = conditional.replace("  call choose", "  locals key:ref<T>\n  ref.local key a.item\n  drop key\n  call choose")
    for source, changed, caller, worker, fact in (
        (owners, owners.replace("select<T> a b", "select<T> b a"), watch, "hold", "applications"),
        (owners, owners.replace("  return ok", "  locals k:ref<Pool>\n  ref.local k a\n  drop k\n  return ok", 1),
         watch.replace("<word>", "<i32>"), "select", "bodyOwnerWrites"),
        (owners, owners.replace("select<K>(a", "select<K>(edit a"),
         watch.replace("<word>", "<i32>"), "select", "bodyOwnerWrites"),
        (conditional, direct, mutable, "hold", "bodyWithoutDestinations"),
        (conditional, conditional.replace("choose<T> a b", "choose<T> b a"), mutable, "hold", "applications"),
        (dormant, dormant.replace("choose<T> a b", "choose<T> b a"), mutable, "hold", "applications"),
    ):
        client.write_text(caller)
        old = capture(source)["procedures"][worker]
        subprocess.run(check, check=True, stdout=subprocess.DEVNULL)
        new = capture(changed)["procedures"][worker]
        assert old["ownerReads"] == new["ownerReads"] and old.get(fact) != new.get(fact)
        failure = subprocess.run(check, capture_output=True)
        assert failure.returncode and b"requires edit" in failure.stderr, failure

    # Activating a checked method can start a private read at the concrete tuple.
    live = CALLBACK_DRIVER.replace("via visit<word>", "via visit<T>") + """proc quiet(read m:Maybe<word>,arg:word) ok = err =
  return ok
end
bind inspect<word> quiet
"""
    inactive = live.replace("  inject m Empty", "  ref.word value row\n  return ok\nunused:\n  inject m Empty")

    # A caller can select a worker at <T,U> without lending its input.
    # A dormant private read can also require that worker to preserve it.
    mixed = POSITIONAL_LOAN.replace(
        "variant Maybe", "pub record Pool p:destinations<word>\npub variant Maybe"
    ).replace(
        "proc inspect<T,U>(read m:", "proc select<T,U>(m:"
    ).replace(
        "hold<T,U,V>()", "hold<T,U,V>(m:Maybe<T>,n:Maybe<T>,aux:Maybe<word>,other:Maybe<U>)"
    ).replace("  inject token Empty", """  call inspect<T,word> m aux ?
  call inspect<T,word> n aux ?
  inject token Empty""") + """
proc inspect<T,U>(read m:Maybe<T>,ctx:Maybe<U>) ok = err =
  call select<T,U> m ctx ?
  return ok
end
proc fixed(m:Maybe<Pool>,ctx:Maybe<word>) ok = err =
  return ok
end
bind select<Pool,word> fixed
"""
    watch = """pub proc watch(m:p.Maybe<p.Pool>,n:p.Maybe<p.Pool>,aux:p.Maybe<word>,other:p.Maybe<p.Pool>) ok = err =
  call p.hold<p.Pool,p.Pool,p.Pool> m n aux other ?
  return ok
end
"""
    active = mixed.replace("  inject token Empty", "  call select<T,U> m other ?\n  inject token Empty")
    unchecked, editable = (s.replace("dormant<T,U,V>(read carry", "dormant<T,U,V>(carry")
                           for s in (mixed, active))
    for before, after, caller in (
        (inactive, live, "pub fn watch(n:word):word => p.hold<destinations<word>>(n)?\n"),
        (unchecked, mixed, watch),
        (editable, active, watch),
        # A dormant declared read must leave the active input visible.
        (editable.replace("select<T,U> m other", "select<T,U> n other"), editable,
         watch.replace("watch(m:", "watch(read m:")),
        (editable, editable.replace("  return ok\nunused:\n", ""), watch),
    ):
        client.write_text("import lib as p\n" + caller)
        earlier = capture(before)["procedures"]["hold"]["applications"]
        binding = json.loads(subprocess.check_output(api))["bindings"]
        subprocess.run(check, check=True, stdout=subprocess.DEVNULL)
        assert earlier != capture(after)["procedures"]["hold"]["applications"]
        assert binding != json.loads(subprocess.check_output(api))["bindings"]
        failure = subprocess.run(check, capture_output=True)
        assert failure.returncode and b"requires edit" in failure.stderr, failure

    # An integer parameter has no fixed scalar representation in the ABI.
    pair = "pub fn pair<T:integer>(edit a b:T)\n"
    before = capture(pair + "  return\n")["procedures"]["pair"]
    after = capture(pair + "  let t:T\n  move a t\n  move b a\n  move t b\n")["procedures"]["pair"]
    assert before.get("bodyScalarWrites", []) == [] and after["bodyScalarWrites"] == [0, 1]

    # An unreachable call grows U forever if the scalar report
    # specializes every written instruction.
    loop = """pub proc loop<T,U>(a:T) ok = err =
  return ok
unused:
  call loop<T,cell<U>> a ?
  return ok
end
pub proc via(x:word) ok = err =
  call loop<word,word> x ?
  return ok
end
"""
    cycle = capture(loop)["procedures"]["via"]
    assert not cycle["readOnly"] and cycle["bodyScalarWrites"] == [0]
    bounded = capture(loop.replace("loop<T,U>", "loop<T:integer,U>"))["procedures"]
    assert bounded["via"]["readOnly"] == [0] and not bounded["loop"].get("bodyScalarWrites")

    # Split and range workers carry different numbers of private bounds.
    forms = capture("""extern c threadsafe fn tick(key:word) = custom nowait bump@key
pub fn stamp(edit left right:mutslice<word>, edit key:word)
  tick(key)?
""")["slices"]["stamp"]
    for effect in forms.values():
        assert effect["readOnly"] == [2]
        assert effect["effects"][0]["resource"]["input"]["slot"] == 2

    # A scalar in a named module and a structured field can share a dotted path.
    (work / "scalar.vive").write_text("pub table count u8\n  9\n")
    req = json.loads(request.read_text())
    req["logicalModules"] = [dict(name="Price", sources=["scalar.vive"])]
    request.write_text(json.dumps(req))
    tables = capture("pub table Price\n  columns count:u16\n  3\n")["tables"]
    assert tables["Price.count"]["cells"]["words"] == ["9"]
    assert tables["Price::count"]["cells"]["words"] == ["3"]


if __name__ == "__main__":
    run(integer_bounds, imported_result, dependency_language, reexport_scope, private_call_defaults, interface_reexports,
        frame_promises, forwarded_role, forwarded_scalar, dormant_binding, exclusive_defaults,
        shared_numeric_predicate, physical_import_qualifiers, qualifier_and_local_value, dotted_modules,
        policy_diamond, open_receiver, private_fault, owner_promises, callback_reads, plain_owners, positional_loans,
        dispatch_promises, export_promises, exposed_frame, review_shapes, nominal_promises, sealed_disposal, opaque_type_permissions, referenced_promises, applied_workers,
        receiver_promises, table_promises, catalog_promises,
        callback_layout_promises, selected_domain_bound, template_promises, saved_template_dependencies)
