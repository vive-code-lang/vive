"""Recheck aliases, inherited policies and promises on procedure exits."""
from itertools import permutations
import json
import subprocess
import tomllib
import zipfile

from check import HERE, ROOT, run
from scoped_imports import invoke, package

METHODS = HERE.parents[2] / "bench/static-methods"


def nominal_promises(work):
    source = """pub type Coins = u16
pub type Credit = u16
signature Defaults(fee:word=7)
pub signature Quantity(..Defaults)
pub record Price amount:word=35 derive copy forget
record Tag<I> value:word derive copy forget
type Small = Tag<u8>
type Narrow = Small
pub signature Tagged(key:Narrow)
pub fn extent<I>(key:Tag<I>):word => sizeof<I>()
pub type Ticket8 = word
pub type Ticket16 = word
pub host Ticket code:Ticket8
type Id<I> = I
pub variant Choice = Empty | Item row:Price derive copy forget
pub opaque record Receipt secret:word=1 derive copy forget
pub fn price():Price => Price(35)
"""
    dep = package(work, "tariff", source)
    lib = package(work, "billing", "pub import tariff (Price as Row, Choice, Receipt, Coins, Quantity as Units, Tagged, extent, Ticket, price)\n", "tariff")
    client = package(work, "bill", """import billing (Row, price, Coins, Units, Tagged, extent)
pub fn width(..Tagged):word => extent(key)
fn cap():Coins => 512
fn charge(amount:word, ..Units):word => amount + fee
pub fn main():word
  row := price()
  return charge(..row)
""", "billing")
    promises = invoke(lib, "contract")
    spec = lib / "api.json"
    spec.write_text(json.dumps(promises))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    assert invoke(client, "run", "--entry", "main")["result"] == 42
    body = dep / "lib.vive"
    body.write_text(source.replace("Narrow = Small", "Narrow = Tag<u8>"))
    assert invoke(client, "run", "--entry", "width", "--inputs", '{"value":0}')["result"] == 1
    body.write_text(source.replace("Small = Tag<u8>", "Small = Tag<u64>"))
    invoke(client, error="Tagged.signature changed")
    body.write_text(source.replace("Coins = u16", "Coins = Id<u16>"))
    assert invoke(client, "run", "--entry", "main")["result"] == 42
    relay = lib / "lib.vive"
    imports = relay.read_text()
    relay.write_text(imports.replace("Coins,", "Credit as Coins,"))
    invoke(client, error="Coins.type changed")
    relay.write_text(imports)
    body.write_text(source.replace("fee:word=7", "fee:word=5"))
    invoke(client, error="Units.signature changed")
    for before, after, key in [("Coins = u16", "Coins = u8", "Coins"),
                               ("amount:word=35", "amount:word=34", "Row"),
                               ("code:Ticket8", "code:Ticket16", "Ticket"),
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
    for entry in ["Row", "Units", "Ticket", "Coins"]:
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


def supplied_disposers(work):
    package(work, "allocations", """pub family Ticket name disposer
  pub opaque record name dispose via disposer value:word
pub family Handle name disposer
  pub opaque record name dispose c disposer value:word
""")
    source = """import allocations (Ticket, Handle)
extern c fn mark(x:word) = observe
pub fn first(x:word)
  mark(x)
pub fn second(x:word)
  mark(x +% 1)
instantiate Ticket Local first
instantiate Handle Native close_a
pub fn finish()
  using a := Local(7)
  using b := Native(9)
"""
    buyer = package(work, "cleanup", source, "allocations")
    (buyer / "api.json").write_text(json.dumps(invoke(buyer, "contract", "--entry", "finish")))
    config = buyer / "vive.toml"
    config.write_text(config.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    for old, new in (("Local first", "Local second"), ("close_a", "close_b")):
        (buyer / "lib.vive").write_text(source.replace(old, new))
        invoke(buyer, error="finish.providers changed")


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
    name = offers["Row"]["type"]["resolved"]["name"]
    assert name == "costs@1::Price" and name in offers["price"]["referencedTypes"]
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
    # A default-only edit leaves the worker frame and its storage unchanged.
    (lib / "lib.vive").write_text("pub import costs (price)\n")
    body.write_text(source)
    invoke(lib)
    body.write_text(source.replace("word=35", "word=17"))
    invoke(lib, error="price.referencedTypes changed")
    # Publishing the previously hidden name must keep the worker's existing promise.
    body.write_text(source)
    (lib / "lib.vive").write_text("pub import costs (Price, Row, price)\n")
    invoke(lib)
    body.write_text(source.replace("amount", "cost"))
    invoke(lib, error="price.referencedTypes changed")

    shared = """type Width = u16
record Limit amount cost extent:word derive copy forget
pub family Estimate name amount cost near far fee=amount size=far
  pub proc name(first second:Limit result?:word) ok = result err =
    add result fee size
    return ok
  end
instantiate Estimate(charge,first.amount,first.cost,first.extent,second.extent)
pub family North name x y value=x
  pub fn name(x y:Width):word => word(value -% 1)
pub family South name x y value=x
  pub fn name(x y:Width):word => word(value +% 1)
instantiate North one_less x y
instantiate South(one_more,x,y,x)
record Pair a:word b:word derive copy forget
host Item amount:word
pub family Select name x y left right a=x b=y item=left
  pub fn name(take x y:word, left right:Item) -> result:word
    let row:Pair
    pack row .. b
    field(result,item,Item.amount)
    result +%= row.a
instantiate Select selected x y left right
fn bump(edit n:word, delta:word) -> answer:word
  n +%= delta
  return n
pub family Edit name original neighbor other delta=original
  pub fn name(edit cells:word[2], first second:Pair) -> answer:word
    edit.call(bump,cells,0,..)?
instantiate Edit(increased,first.a,second.a,first.b)
bytefields Header 2 price:u8@1
pub family Store name x y payload=x
  pub fn name(edit dst:mutbytes, x y:word)
    bytes.write(dst,Header.price,payload)?
instantiate Store write_price x y
"""
    lib = package(work, "neighbors", shared)
    offers = invoke(lib, "contract")
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))

    def pin(*names):
        (lib / "api.json").write_text(json.dumps({name: offers[name] for name in names}))

    pin("charge", "Estimate")
    for old, new in [("fee=amount", "fee=cost"), ("size=far", "size=near")]:
        (lib / "lib.vive").write_text(shared.replace(old, new))
        invoke(lib, error="Estimate.template changed")

    for name in ("one_less", "one_more"):
        (lib / "lib.vive").write_text(shared)
        if name == "one_less":
            pin(name, "North")
        else:
            pin(name)
        invoke(lib)
        (lib / "lib.vive").write_text(shared.replace("value=x", "value=y"))
        invoke(lib, error="North.template changed" if name == "one_less" else None)
        (lib / "lib.vive").write_text(shared.replace("u16", "u8"))
        invoke(lib, error=f"{name}.frame changed")

    pin("selected", "Select")
    (lib / "lib.vive").write_text(shared.replace("pack row .. b", "pack row a b"))
    invoke(lib)
    for old, new in [("a=x b=y", "a=y b=x"), ("item=left", "item=right")]:
        (lib / "lib.vive").write_text(shared.replace(old, new))
        invoke(lib, error="Select.template changed")

    pin("increased", "Edit")
    (lib / "lib.vive").write_text(shared.replace("cells,0,..", "cells,0,delta,answer"))
    invoke(lib)
    for source in ("neighbor", "other"):
        (lib / "lib.vive").write_text(shared.replace("delta=original", "delta=" + source))
        invoke(lib, error="Edit.template changed")

    pin("write_price", "Store")
    (lib / "lib.vive").write_text(shared.replace("price,payload", "price,(payload)"))
    invoke(lib)
    (lib / "lib.vive").write_text(shared.replace("payload=x", "payload=y"))
    invoke(lib, error="Store.template changed")


def template_promises(work):
    source = """pub codes Tax = Local=7 Other=9
pub fragment Taxed(place dst, static rate, n:word=rate)
  dst = n
table Charges
  columns extra:u8
  0
pub fragment SetFee(place dst, syntax field, syntax local, syntax other, syntax tag=local)
  fee := Charges::{field}[0]
  expand Taxed(dst, Tax::{tag})
  dst = dst +% fee
pub codes Shipping = LocalFee=0
fn Handling(handling:word=0):word => handling
pub fn Rate<T>(units:word=0):word => units *% sizeof<T>()
fragment Local(place dst, charge:word=word(Shipping::LocalFee))
  dst = charge
fragment Relay(place dst, syntax deliver, syntax quote, syntax price)
  expand deliver(dst,quote,Handling,price)
pub fragment Send(place dst, syntax deliver, syntax price)
  expand Relay(dst,deliver,Local,price)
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
pub type Little = bytes<u16le>
pub type Big = bytes<u16be>
pub fragment Read(place dst, place src)
  dst = src.Little[0] ^ src.Big[0]
host H_A item:word
host H_B item:word
type Lane_A = u8
type Lane_B = u16
type Hint = word
pub family Inspect(Name,tag)
  static for (T,U,unused) in [(H_{tag},Lane_{tag}[2],Hint)]
    pub fn Name(h:T, lanes:U):word => h.item +% word(lanes[0])
"""
    provider = package(work, "fees", source)
    lib = package(work, "invoice", """pub import fees (SetFee as Set, Make, Bind, Layout, Work, Send, Inspect, Read)
pub import fees (Tax, Shipping, Taxed, Rate, Little, Big)
""", "fees")
    app = package(work, "client_fees", """import invoice (Set, Make, Layout, Send, Inspect, Read, Rate)
instantiate Inspect(read,B)
pub fn decode(data:bytes):word
  x := 0
  expand Read(x, data)
  return x
fragment Local(place dst)
  dst = 99
fragment Deliver(place dst, syntax choose, syntax charge, syntax rate)
  expand choose(dst)
  dst = dst +% charge() +% rate()
instantiate Make base
instantiate Layout lease
pub fn main() -> value:word
  x := base(0)
  expand Set(value,extra,Local,Other)
  shipping := 1
  expand Send(shipping,Deliver,Rate<u16>)
  return x +% value +% shipping
""", "invoice")
    promise = invoke(lib, "contract")
    (lib / "api.json").write_text(json.dumps(promise))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    assert invoke(app, "run", "--entry", "read", "--inputs", '[{"item":17},[3,4]]')["result"] == 20
    assert invoke(app, "run", "--entry", "main")["result"] == 42
    assert invoke(app, "run", "--entry", "decode", "--inputs", "hex:0102")["result"] == 0x0303
    receipt = invoke(app, "contract")
    (app / "api.json").write_text(json.dumps(receipt))
    config = app / "vive.toml"
    config.write_text(config.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = provider / "lib.vive"
    body.write_text(source.replace("expand Relay(dst,deliver,Local,price)",
                                   "expand deliver(dst,Local,Handling,price)"))
    assert invoke(app, "run", "--entry", "main")["result"] == 42
    body.write_text(source.replace("=> handling", "=> handling +% 1"))
    assert invoke(app, "run", "--entry", "main")["result"] == 43
    body.write_text(source.replace("limit:word=3", "limit:word=5"))
    invoke(app, error="Bind.signature changed")
    for old, new, error in [
        ("Local=7", "Local=8", "Tax.codes changed"),
        ("tag=local", "tag=other", "Set.template changed"),
        ("extra:u8", "adjustment:u8", "unknown column 'Charges::extra'"),
        ("LocalFee=0", "LocalFee=1", "Shipping.codes changed"),
        ("handling:word=0", "handling:word", "Handling expects 1 input"),
        ("units:word=0", "units:word=1", "Rate.frame changed"),
        ("dst = n", "dst = n\n  if n == 0 return n", "Taxed.template changed"),
        ("Amount=35", "Amount=36", "Make.template changed"),
        ("Width = u16", "Width = u8", "base.frame changed"),
        ("H_B item:word", "H_B item:word flag:bool", "read.referencedTypes changed"),
        ("Lane_B = u16", "Lane_B = u32", "read.frame changed"),
        ("u16le", "u16be", "Little.type changed"),
        ("u16be", "u16le", "Big.type changed"),
        ("Wire n:word", "Wire n:word m:word", "Wire.type changed"),
        ("ready n data", "ready n", "lease.ownerReads no longer preserves input 0"),
        ("edit worker:Self", "edit state:Self", "Work_apply.frame changed"),
    ]:
        body.write_text(source.replace(old, new))
        invoke(app, error=error)
    body.write_text("type Spare = u8\n" + source.replace("Hint = word", "Hint = u8"))
    archive = work / "invoice.vpkg"
    invoke(lib, "pack", "-o", archive)
    for name in ("Set", "Send", "Inspect", "Read"):
        assert invoke(archive, "contract", "--entry", name) == {name: promise[name]}

    # The caller can supply a private worker instead of the published Rate.
    caller = app / "lib.vive"
    caller.write_text("fn flat():word => 99\n" + caller.read_text().replace(
        "Send(shipping,Deliver,Rate<u16>)", "Send(shipping,Deliver,flat)"))
    assert invoke(app, "run", "--entry", "main")["result"] == 141
    # The invoice's published rate still promises its original default.
    body.write_text(body.read_text().replace("units:word=0", "units:word=3"))
    invoke(app, error="Rate.frame changed")


def catalog_issuers(work):
    source = """family Words(name,value)
  static codes name columns text:bytes
    Label value
instantiate Words(Left,"red")
instantiate Words(Right,"sky")
pub static codes Item columns text:bytes
  Title (..Left.text Right::Label.text)
  Spare "gray"
pub codes Priority columns bits:u8<Level.mask>=Normal
  Title
family Levels(rank)
  codes Level = Normal=rank
instantiate Levels(2)
"""
    lib = package(work, "labels", source)
    app = package(work, "reader", """pub import labels (Item,Priority)
pub fn title(i:word):word
  guard Item::Title.text == "redsky"
  return Item::Title.text.len + Priority::bits[i]
""", lib.name)
    manifest = app / "vive.toml"
    saved = invoke(app, "contract", "--entry", "Item")
    saved.update(invoke(app, "contract", "--entry", "Priority"))
    (app / "api.json").write_text(json.dumps(saved))
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    for label in ("red", "sky", "gray"):
        (lib / "lib.vive").write_text(source.replace(f'"{label}"', '"new"'))
        invoke(app, error="Item.codes changed")
    (lib / "lib.vive").write_text(source.replace("Levels(2)", "Levels(3)"))
    invoke(app, error="Priority.codes changed")
    (lib / "lib.vive").write_text("""pub codes Item columns text:bytes
  Title "redsky"
  Spare "gray"
pub codes Priority columns bits:u8
  Title 4
""")
    assert invoke(app, "run", "--entry", "title", "--inputs", "0")["result"] == 10


def projected_guard_issuer(work):
    chooser = """codes Fee columns rank:u8
  Item 3
"""
    offer = "pub " + chooser + """pub family Make(name,which)
  pub static codes Choices columns cost:u8
    static if which::Item.rank == 5
      Pick 7
    static else
      Pick 8
  pub fn {name}(i:word):word
    return Choices::cost[i]
"""
    client = "pub import fees as seller (Make)\n" + chooser.replace("Item 3", "Item 5")
    lib = package(work, "fees", offer)
    source = client + "instantiate Make(probe,seller.Fee)\n"
    app = package(work, "review", source, "fees")
    manifest, approval = app / "vive.toml", app / "api.json"
    check = ("run", "--entry", "probe", "--inputs", "0")
    original = invoke(app, "contract", "--entry", "Choices")
    config = manifest.read_text().replace("[package]", '[package]\ncontract="api.json"')
    for packed in (False, True):
        def publish(body):
            (lib / "lib.vive").write_text(body)
            if packed:
                invoke(lib, "pack", "-o", work / "fees.vpkg")

        publish(offer)
        if packed:
            config = config.replace('fees="../fees"', 'fees={artifact="../fees.vpkg"}')
        manifest.write_text(config)
        approval.write_text(json.dumps(original))
        assert invoke(app, *check)["result"] == 8
        (app / "lib.vive").write_text(client + "instantiate Make(probe,Fee)\n")
        invoke(app, *check, error="Choices.codes changed")
        approval.write_text(json.dumps(invoke(app, "contract", "--entry", "Choices")))
        assert invoke(app, *check)["result"] == 7
        publish(offer.replace("Item 3", "Item 5"))
        assert invoke(app, *check)["result"] == 7
        # Both suppliers now produce the same public choice.
        (app / "lib.vive").write_text(source)
        assert invoke(app, *check)["result"] == 7
        publish(offer)
        invoke(app, *check, error="Choices.codes changed")


def callback_layout_promises(work):
    source = """pub bytefields Three_Book 7 tag:u8@0
bytefields Other 2 tag:u8@0
pub fragment Give(place dst,syntax writer)
  expand writer(dst,Three)
"""
    consumer = """pub import shelf (Give, Three_Book as Index)
bytefields Three_Book 9 tag:u8@0
fragment Write(place dst,syntax name)
  dst.u8[{name}_Book.extent] = 71
pub fragment Store(place dst)
  expand Give(dst,Write)
pub fn run(edit data:mutbytes)
  expand Store(data)
"""
    whole = source.replace("dst,Three)", "dst,Three_Book)")
    explicit = source.replace("syntax writer)", "syntax writer,syntax item)").replace(
        "dst,Three)", "dst,item)")
    receive = consumer.replace("{name}_Book", "{name}")
    known = source.replace(",syntax writer", "").replace("expand writer", "expand Write")
    known += """fragment Write(place dst,syntax name)
  dst.u8[{name}_Book.extent] = 71
"""
    cases = {"known": (known, consumer.replace("Give(dst,Write)", "Give(dst)")),
             "prefix": (source, consumer), "whole": (whole, receive),
             "explicit": (explicit, receive.replace("dst,Write)", "dst,Write,Index)"))}
    for case, (provider, client) in cases.items():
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
                pins[approval] = json.dumps(invoke(shop, "contract", "--entry", "Index"))
            (shop / "api.json").write_text(pins[approval])
            output = [0] * 10
            output[size] = 71
            refusal = "Index.type changed" if size != approval else None
            for route, manifest in enumerate((direct, packed)):
                config.write_text(manifest)
                for cache in ("warm", f"cold-{stage}-{route}"):
                    result = invoke(shop, "run", "--entry", "run", "--inputs", "hex:" + "00" * 10,
                                    cache=cache, error=refusal)
                    if refusal is None:
                        assert result["mutableBytes"] == [output]


def private_fragment_inputs(work):
    work = work / "private-fragments"
    work.mkdir()
    source = """pub codes Price = Unit=1
pub codes Tip = Unit=1
pub fragment Left(place dst)
  dst +%= 1
fragment Relay(place dst,syntax job)
  expand job(dst)
pub fragment Quote(place dst,syntax step,price:word,tip:word,static base=3)
  dst +%= price +% tip +% word(base)
  task := fn() -> cost:word
    cost = 0
    expand Relay(cost,step)
  dst +%= task()
pub fn amount(edit data:mutbytes) -> dst:word
  data.u8[0] = 77
  dst = 0
  expand Quote(dst,Left,Price::Unit,Tip::Unit)
"""
    buyer = "pub import prices (amount, Price)\n"
    verify, pin = loan_clients(work, "prices", "Price", buyer)
    verify(source)
    client = work / "watcher"
    pin(invoke(client, "contract", "--entry", "Price")["Price"], buyer)
    verify(source.replace("expand Relay(cost,step)", "expand Relay(cost,`step`)"))
    helper = """fragment Fee(place slot,x:word,y:word,static n)
  slot +%= x +% y +% word(n)
"""
    factored = helper + source.replace("dst +%= price +% tip +% word(base)",
                                       "expand Fee(dst,price,tip,base)")
    verify(factored.replace("expand Relay(cost,step)", "expand step(cost)"))
    args = ("run", "--entry", "amount", "--inputs", "hex:00")
    assert invoke(client, *args) == {"status": "ok", "result": 6, "mutableBytes": [[77]]}
    verify(source.replace("Price = Unit=1", "Price = Unit=2"), "Price.codes changed")
    invoke(client, *args, error="Price.codes changed")


def issued_fragment_cells(work):
    work = work / "issued-fragments"
    work.mkdir()
    for name, digit in (("left", 1), ("right", 2)):
        package(work, name, f"pub fragment Job(place dst)\n  dst = 10 *% dst +% {digit}\n")
    template = """import right as share
pub family Make item
  static for name fixed actor in [(probe,share.Job,item)]
    pub fn name(edit data:mutbytes) -> dst:word
      data.u8[0] = 77
      dst = 7
      expand fixed(dst)
      expand actor(dst)
"""
    issuer = package(work, "issuer", template, "left", "right")
    verify, pin = loan_clients(work, "buyer", "probe", "pub import buyer (probe)\n",
                               "issuer", "left", "right")
    source = "import issuer (Make)\nimport left as share\ninstantiate Make(share.Job)\n"
    client = work / "watcher"
    verify(source)
    pin(invoke(client, "contract", "--entry", "probe")["probe"])
    verify(source.replace("share", "supplied"))
    args = ("run", "--entry", "probe", "--inputs", "hex:00")
    assert invoke(client, *args) == {"status": "ok", "result": 721, "mutableBytes": [[77]]}
    # The two qualifiers have the same spelling in different lexical scopes.
    (issuer / "lib.vive").write_text(template.replace("right as share", "left as share"))
    verify(source.replace("left as share", "right as share"))
    assert invoke(client, *args) == {"status": "ok", "result": 712, "mutableBytes": [[77]]}


def static_amount_inputs(work):
    # The two prices agree even on the amount. Only one catalog is approved.
    case = work / "member-price"
    case.mkdir()
    for name in ("west", "east"):
        package(case, name, "pub codes Rate columns amount:u8\n  At 2\n")
    source = """pub import west (Rate as Prices)
pub family Build(name,book,k=book::At,static width=k.amount)
  pub type name = u8[width]
"""
    client = "pub import rates (Build,Prices)\ninstantiate Build(Item,Prices)\n"
    verify, pin = loan_clients(case, "rates", "Prices", client, "west", "east")
    verify(source)
    pin(invoke(case / "watcher", "contract", "--entry", "Prices")["Prices"], client)
    verify(source.replace("import west", "import west as Q"))
    verify(source.replace("west", "east"), "Prices.codes changed")

    # Approve the issued price. A private arithmetic change that leaves
    # this default unchanged keeps the same offer.
    for name, term, result in [
        ("direct", "Fee::A", 8),
        ("column", "Rates::Item.cost", 8),
        ("unchanged", "Fee::A % 6", 2),
        ("changed", "Fee::A % 10", 8),
    ]:
        case = work / f"price-{name}"
        case.mkdir()
        verify, pin = loan_clients(case, "prices", "amount", "pub import prices (amount)\n")
        source = f"""codes Fee = A=2
codes Rates columns cost:u8
  Item 2
family Price name static charge
  pub fn {{name}}(price:word=charge):word => price
instantiate Price(amount,({term}))
pub fn bill():word => amount()
"""
        verify(source)
        frame = invoke(case / "watcher", "contract", "--entry", "amount")["amount"]["frame"]
        pin({"frame": frame})
        edited = source.replace("A=2", "A=8").replace("Item 2", "Item 8")
        verify(edited, "amount.frame changed" if result != 2 else None)
        assert invoke(case / "prices", "run", "--entry", "bill")["result"] == result


def selected_domain_bound(work):
    source = """pub domain Charge_1 = 0..=12
pub domain Local = 0..=13
pub fn price(n:Charge_1):Charge_1 => n
pub fragment Store(place dst,syntax value,syntax K=0)
  dst.u8[1] = u8(Local(word(Charge_{(K+1)}(value))))
"""
    work = work / "selected-domain"
    work.mkdir()
    rates = package(work, "rates", source)
    client = package(work, "shop", """pub import rates (Store, Charge_1 as Limit, Local, price)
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

    def bounds():
        offer = invoke(client, "contract")
        return json.dumps({key: offer[key] for key in ("Limit", "Local")})

    pins = {}
    for contents, expected in ((source, out_of_range), (raised, stored)):
        body.write_text(contents)
        assert invoke(client, *arguments) == expected
        pins[contents] = bounds()

    manifest = client / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    grant = client / "api.json"
    grant.write_text(pins[source])
    invoke(client, *arguments, error="Limit.type changed")
    grant.write_text(pins[raised])
    assert invoke(client, *arguments) == stored
    body.write_text(raised.replace("Local = 0..=13", "Local = 0..=12"))
    invoke(client, *arguments, error="Local.type changed")
    grant.write_text(bounds())
    assert invoke(client, *arguments) == out_of_range
    body.write_text(source)
    invoke(client, *arguments, error=".type changed")
    grant.write_text(pins[source])
    assert invoke(client, *arguments) == out_of_range

    grant.write_text(json.dumps(invoke(client, "contract", "--entry", "price")))
    assert invoke(client, "run", "--entry", "price", "--inputs", "12")["result"] == 12


def saved_template_dependencies(work):
    fixture = HERE.parent / "compatibility/1.0/local_rate"
    source = fixture.with_suffix(".vive").read_text()
    full = fixture.with_suffix(".json").read_text()
    partial = {"standard": json.loads(full)["standard"]}
    local = source + "instantiate LocalRate standard East\npub fn total():word => standard()\n"
    provider = package(work, "rates", local)
    assert invoke(provider, "run", "--entry", "total")["result"] == 9
    client = package(work, "depot", """pub import rates (LocalRate, Fee, Fares)
instantiate LocalRate standard East
pub fn result():word => standard()
""", "rates")
    manifest = client / "vive.toml"
    direct = manifest.read_text().replace("[package]", '[package]\ncontract="api.json"')
    packed = direct.replace('rates="../rates"', 'rates={artifact="../rates.vpkg"}')
    same_total = source.replace("Base=2", "Base=3").replace("East=7", "East=6")
    for body, narrowed, complete in [(source, 9, 9),
                                     (same_total, 9, None),
                                     (source.replace("East=7", "East=8"), None, None)]:
        (provider / "lib.vive").write_text(body)
        invoke(provider, "pack", "-o", work / "rates.vpkg")
        for config in (direct, packed):
            manifest.write_text(config)
            for pin, expected in [(json.dumps(partial), narrowed), (full, complete)]:
                (client / "api.json").write_text(pin)
                if expected is None:
                    error = "standard.frame changed" if narrowed is None else ".codes changed"
                    invoke(client, error=error)
                else:
                    assert invoke(client, "run", "--entry", "result")["result"] == expected

    base = """family Prices name
  pub table {name} u8 offsets Ends u8
    2 3
instantiate Prices Price_A
pub fragment Rate(place out, syntax quote, syntax book)
  expand quote(out,book)
"""
    prices = package(work, "prices", base)
    payer = package(work, "payer", """pub import prices (Rate, Price_A)
fragment Sum(place out, syntax t)
  sum := 0
  for v in t.rows[0]
    sum +%= v
  out = sum
pub fn fee() -> n:word
  expand Rate(n,Sum,Price_A)
""", "prices")
    selected = invoke(payer, "contract")
    (payer / "api.json").write_text(json.dumps(selected))
    config = payer / "vive.toml"
    config.write_text(config.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = prices / "lib.vive"
    body.write_text(base + "table Price_B u8 offsets Stops u8\n  7 8\n")
    assert invoke(payer, "run", "--entry", "fee")["result"] == 5
    body.write_text(base.replace("offsets Ends u8", "offsets Ends u16"))
    invoke(payer, error="Price_A.table changed")


def integer_bounds(work):
    source = """pub fn step<T:integer>(x:T):T => x + 1
pub fn select<T:integer>(flag:bool):T => if flag then 3 else 9
fn test<T:integer>(n:T):word => if n == 1 then 1 else 0
fn dispatch<T>(n:T):word => test(n)
fn real(n:f64):word => 0
bind dispatch<f64> real
fn wrapped<T>(n:T):word => dispatch(n)
fn special(n:word):word => 0
bind wrapped<word> special
pub fn inspect<T>(n:T):word => wrapped(n)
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
                    .replace("== 1", "== 2").replace("=> 2", "=> pair(n,n) +% pair(f,f)"))
    invoke(lib)
    body.write_text(source.replace("(n:K):word => 0", "(n:K):word => ranked(n)")
                    .replace("=> 2", "=> keyed(n) +% 2"))
    invoke(lib)
    for before, after, entry in (("+ 1", "+ 128", "step"), ("+ 1", "+% 1", "step"),
                                 ("3 else 9", "2 else 9", "select"), ("== 1", "== 128", "inspect"),
                                 ("=> 2", "=> pair(x,x)", "tally"), ("O:ord", "O:key", "ranked")):
        body.write_text(source.replace(before, after))
        invoke(lib, error=f"{entry}.requires now needs")

    # Bypassing the inner selection excludes f64. Restoring it adds a valid caller.
    body.write_text(source.replace("=> dispatch(n)", "=> test(n)"))
    invoke(lib, error="inspect.requires now needs")
    (lib / "api.json").write_text(json.dumps(invoke(lib, "contract")))
    assert invoke(lib, "interface")["contracts"][inspect] != interface["contracts"][inspect]
    body.write_text(source)
    invoke(lib)


def imported_result(work):
    caller = package(work, "wrong_result", """import std.words as Search
import std.words (Option as Slot)
pub variant Other = Some item:word | None derive copy forget
pub fn bad(data:span, key:word):Other => Search.find(data, key)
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
    version = tomllib.loads((ROOT / "core/lakefile.toml").read_text())["version"]
    prefix, patch = version.rsplit(".", 1)
    future = f"{prefix}.{int(patch) + 1}"
    manifest.write_text(source)
    assert "codec@7" in invoke(client)["packages"]
    # A warm build must still check each dependency's requirements.
    for changed, error in (
        (source.replace('language="1"', ''), "missing package.language"),
        (source.replace('language="1"', 'language="2"'), "unsupported package.language"),
        (source.replace("1.0.0", future), f"requires Vive {future}"),
        (source.replace("1.0.0", "1.0"), "min_compiler must name a 1.x release"),
        (source.replace("1.0.0", "2.0.0"), "min_compiler must name a 1.x release"),
    ):
        manifest.write_text(changed)
        assert str(manifest) in invoke(client, error=error)


def reexport_scope(work):
    """A definition pin follows the public alias to its declaring worker."""
    package(work, "one", "pub fn read():word => 7\n", module="m")
    other = package(work, "two", "", module="m")
    bridge = package(work, "bridge", "pub import one.m (read as get)\n", "one", "two")
    root = package(work, "client", "import bridge (get)\npub fn test():word => get()\n", "bridge")
    saved = invoke(bridge, "contract", "--entry", "get")["get"]
    approval = bridge / "api.json"
    approval.write_text(json.dumps({"get": saved}))
    manifest = bridge / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    args = ("run", "--entry", "test")
    assert invoke(root, *args)["result"] == 7
    (other / "lib.vive").write_text("pub fn read():word => 19\n")
    assert invoke(root, *args)["result"] == 7
    (bridge / "lib.vive").write_text("pub import two.m (read as get)\n")
    invoke(root, error="get.definition changed")
    approval.write_text(json.dumps({"get": {"frame": saved["frame"]}}))
    for cache in ("cache", "cold"):
        assert invoke(root, *args, cache=cache)["result"] == 19


def private_call_defaults(work):
    source = """fn amount(n:word=7):word => n
pub fragment Give(place dst)
  dst = amount()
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
  return Fetch.get(edit action)
""")
    api = package(work, "step_api", "pub import steps (Box as Item, Next as Step)\n", "steps")
    caller = package(work, "step_user", """import step_api (Item, Step)
interface Fetch
  fn unrelated(edit self:Self)
pub fn advance(n:word):word
  box := Item(n)
  expand Step(box.read())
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
                     "pub fn pick(x:word, y:word):word\n  return m.select(..)\n", "labels", module="main")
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
        invoke(lib, "pack", "-o", str(work / "scalars.vpkg"))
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
    invoke(packed, "pack", "-o", work / "reader.vpkg")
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

    # A later binding can edit the forwarded scalar and record.
    inputs = "(cash:Wallet,paid:word,read amount:word,out?:word) ok = out err ="
    relay = "(cash:Wallet,paid amount tax:word,out?:word) ok = out err ="
    (lib / "lib.vive").write_text(f"""pub record Wallet count:word derive copy forget
pub policy proc fee<R>{inputs}
  set out amount
  return ok
end
pub proc invoice<T>{relay}
  call fee<T> cash paid amount out ?
  add out out tax
  return ok
end
""")
    invoke(lib, "pack", "-o", work / "scalars.vpkg")
    client = f"""pub import scalars (Wallet,invoice as total,fee)
pub opaque record Local
pub proc current{relay}
  call total<Local> cash paid amount tax out ?
  return ok
end
"""
    override = f"""proc charge{inputs}
  set paid amount
  set cash.count amount
  set out amount
  return ok
end
bind fee<Local> charge
"""
    for buyer in (app, packed):
        for binding in ("", override):
            (buyer / "lib.vive").write_text(client + binding)
            offers = invoke(buyer, "contract")
            assert offers["fee"]["readOnly"] == [2] and not offers["fee"]["ownerReads"]
            assert offers["total"]["readOnly"] == [2, 3] and not offers["total"]["ownerReads"]
            assert offers["current"]["readOnly"] == ([2, 3] if binding else [1, 2, 3])
            assert offers["current"]["ownerReads"] == ([] if binding else [{"position": 0, "withoutDestinations": []}])


def exclusive_authorities(work):
    hosts = """extern c threadsafe fn east() -> n:word = pay_east effect pure
extern c threadsafe fn west() -> n:word = pay_west effect pure
"""
    source = hosts + """pub fn debit<T>(edit child:mutslice<word>):word => {first}()
fn premium(edit child:mutslice<word>):word => {second}()
bind debit<u16> premium
"""
    client = """fn premiumPrice(edit child:mutslice<word>):word => debit<u16>(edit child)
pub fn price():word
  using data:buffer<word> := ..0
  first := debit<u8>(edit data[..])
  second := premiumPrice(edit data[..])
  return first *% 100 +% second
"""
    original = source.format(first="east", second="west")
    supplier = package(work, "rates", original)
    version = supplier / "vive.toml"
    version.write_text(version.read_text().replace('version="1"', 'version="1<2"'))
    app = package(work, "payer", "import rates (debit)\n" + client, "rates")
    offer = invoke(app, "contract", "--entry", "price")
    sample = work / "inline.vive"
    sample.write_text(original + client)
    api = json.loads(subprocess.check_output([ROOT / "vive", "api", sample, "--entry", "price"]))
    for facts in (offer["price"], api["functions"][0]):
        roles = {}
        for row in facts["providers"]:
            op, = row["operations"]
            assert op["declaration"].endswith("debit")
            roles[row["leaf"]["external"]["symbol"]] = op["types"][0]["kind"]
        assert roles == {"pay_east": "u8", "pay_west": "u16"}
    (app / "api.json").write_text(json.dumps(offer))
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    invoke(app)
    (supplier / "lib.vive").write_text(source.format(first="west", second="east"))
    invoke(app, error="price.providers changed")

    # The tariff declares the operation. Its clients own the registrations.
    package(work, "tariff", """pub record Meter n:word derive copy forget
pub method Meter_debit<T>(read meter:&Meter out?:word) ok = out err =
""")
    nominal = hosts + """import tariff (Meter, Meter_debit)
record Basic
record Plus
fn basic(meter:&Meter):word => {first}()
fn plus(meter:&Meter):word => {second}()
bind Meter_debit<Basic> basic
bind Meter_debit<Plus> plus
pub fn price():word
  meter := Meter(0)
  return Meter_debit<Basic>(&meter) *% 100 +% Meter_debit<Plus>(&meter)
"""
    package(work, "rates", nominal.format(first="east", second="west"), "tariff")
    listing = "pub import tariff (Meter)\n"
    shelf = package(work, "shelf", listing, "tariff")
    manifest.write_text(manifest.read_text() + 'shelf="../shelf"\n')
    (app / "lib.vive").write_text("pub import rates (price)\n")

    def approve():
        offer = invoke(app, "contract")
        (app / "api.json").write_text(json.dumps(offer))
        invoke(app)
        return {row["leaf"]["external"]["symbol"]: op["types"][0]["name"]
                for row in offer["price"]["providers"] for op in row["operations"] if op["types"]}

    assert approve() == {"pay_east": "", "pay_west": ""}
    # The same listing now publishes the two registrations under Meter.debit.
    package(work, "shelf", listing, "tariff", "rates")
    invoke(app, error="price.providers changed")
    debit = invoke(shelf, "contract", "--entry", "Meter")["Meter"]["methods"]["debit"]
    basic, plus = sorted(debit["bindings"]["referencedTypes"])
    assert approve() == {"pay_east": basic, "pay_west": plus}
    (supplier / "lib.vive").write_text(nominal.format(first="west", second="east"))
    invoke(app, error="price.providers changed")


def imported_exclusive_binding(work):
    package(work, "market", """pub method fee<R>(child:mutslice<word> out?:word) ok = out err =
pub fn cost(edit child:mutslice<word>):word
  return 7
fn debit(edit child:mutslice<word>):word
  return 17
pub family Special name
  pub opaque record name
  bind fee<name> debit
""")
    source = """pub import market (fee as bid)
import market (cost, Special)
pub opaque record Coin
bind bid<Coin> cost
instantiate Special Token
"""
    client = """pub import teller (bid, Coin, Token)
pub fn buy():word
  using data:buffer<word> := ..0
  first := bid<Coin>(edit data[..])
  return first *% 100 +% bid<Token>(edit data[..])
"""
    verify, pin = loan_clients(work, "teller", "bid", client, "market")
    verify(source)
    app = work / "watcher"
    assert invoke(app, "run", "--entry", "buy")["result"] == 717
    pin(invoke(app, "contract", "--entry", "bid")["bid"], client)
    verify(source)
    teller = work / "teller"
    (teller / "lib.vive").write_text(source + "bind bid<u8> cost\n")
    invoke(teller, error="'market@1/fee' may bind a primitive receiver")


def exclusive_bindings(work):
    source = """pub fn levy<T>(edit child:mutslice<word>):word
  return 3
pub fn premium(edit child:mutslice<word>):word
  return 7
fn local(edit child:mutslice<word>):word
  return 11
bind levy<u16> premium
"""
    override = "bind levy<u8> local\n"
    client = """pub import rates (levy as bid, premium)
fn charge(edit child:mutslice<word>):word => bid<u8>(edit child)
pub fn buy():word
  using data:buffer<word> := ..0
  return charge(edit data[..])
"""
    verify, pin = loan_clients(work, "rates", "bid", client)
    app = work / "watcher"
    verify(source + override)
    offer = invoke(app, "contract")
    targets = offer["bid"]["bindings"]["targets"]
    assert {row.get("definition") for _, row in targets} == {None, offer["premium"]["definition"]}
    interface = invoke(app, "interface")
    names = next(iter(interface["modules"].values()))["core"]
    bindings = dict(interface["contracts"]["bindings"])[names["bid"]]
    assert {target for _, target in bindings["targets"]} == {None, names["premium"]}
    assert invoke(app, "run", "--entry", "buy")["result"] == 11
    verify(source.replace("levy<u16> premium", "levy<u16> local") + "bind levy<u8> premium\n")
    assert invoke(app, "run", "--entry", "buy")["result"] == 7
    pin(offer["bid"], client)
    verify(source + override)
    verify(source, "bid.bindings changed")


def exclusive_defaults(work):
    source = """pub fn quantity(edit child:mutslice<word>, n:word=7):word
  return n
pub fn sample():word
  using data:buffer<word> := ..0
  return quantity(edit data[..])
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
  n := m.quantity(edit left)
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
  return m.quantity(edit data[..])
pub fn pair():word
  using data:buffer<word> := ..0
  return m.paired(edit data[..], edit data[..])
""", "quantity", module="main")
    args = ("run", "--entry", "main.test")
    assert invoke(caller, *args)["result"] == invoke(window, *args)["result"] == 7
    assert invoke(window, "run", "--entry", "main.pair")["result"] == 7
    (provider / "lib.vive").write_text(source.replace("word=7", "word=8"))
    assert invoke(caller, *args)["result"] == 8
    archive = work / "quantity.vpkg"
    invoke(provider, "pack", "--body", "api.quantity", "-o", archive)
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
pub fn below(a:Digit, b:Digit):bool => less(a, b)
""", module="order")
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('[[module]]\nname="range"\nsources=["range.vive"]\n')
    (pkg / "range.vive").write_text("""import order as o
pub fn inside(x:o.Digit):bool => o.less(2, x) && o.below(x, 7)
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
    body = "pub fn get():word => p.value()\n"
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
                      'pub fn get():word\n  cell := `my-data`.Cell(value())\n  return cell.n\n')
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 17
    caller.write_text('import "disk.vive" as d\npub fn get():word => pick(1) +% d.pick(1)\n')
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 54


def qualifier_and_local_value(work):
    package(work, "pairs", """pub record Pair a b:word derive copy forget
pub fn next(n:word):word => n
""")
    client = package(work, "pair_client", """import pairs as p
pub fn read(n:word):word
  p := p.Pair(n, 2)
  return p.next(p.a)
""", "pairs")
    assert invoke(client, "run", "--entry", "read", "--inputs", "5")["result"] == 5


def dotted_modules(work):
    package(work, "alpha", "pub fn read():word => 17\n", module="x")
    package(work, "beta", "pub fn read():word => 3\n", module="alpha.x")
    nested = package(work, "beta.alpha", "pub fn read():word => 50\n", module="z")
    client = package(work, "qualified", """import alpha.x
import beta.alpha.x as other
pub fn both():word => x.read() + other.read()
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


def issued_protocol_member(work):
    issued = """family Make Name
  interface Name
    fn apply(edit self:Self):word
instantiate Make Step
"""
    authored = """family Make Name
  type Name = word
instantiate Make Fee
interface Step
  fn apply(edit self:Self):Fee
"""
    body = """pub record Cell n:word derive copy forget
fn get(edit self:Cell):word => self.n
impl Step for Cell
  apply = get
pub proc amount in cell:Cell out?:word ok = out err =
  call Step.apply cell out else refused
  return ok
refused:
  return err
end
"""
    for role, header in (("issued", issued), ("authored", authored)):
        root = work / role
        root.mkdir()
        verify, pin = loan_clients(root, "quotes", "amount", "pub import quotes (amount)\n")
        verify(header + body)
        pin(invoke(root / "watcher", "contract", "--entry", "amount")["amount"])
        verify(header + body)
        verify(header.replace("Make", "Other") + body)


def issued_method_binding(work):
    header = "pub method choose<T>(read seed:T, read item:u8, out?:word) ok = out err =\n"
    generated = "family Make Name\n  " + header.replace("choose", "Name") + "instantiate Make choose\n"
    body = """fn carry(seed:word,item:u8):word => seed +% (word(item +% 1) >> 8)
fn extra(seed:u32,item:u8):word => 4
bind choose<word> carry
bind choose<u32> extra
pub fragment Apply(place value,syntax op)
  value = op<word>(0,255) *% 10 +% op<u32>(0,255)
"""
    buyer = """pub import quotes (choose as Price)
import quotes (Apply)
pub fn amount() -> value:word
  expand Apply(value,Price)
"""
    verify, pin = loan_clients(work, "quotes", "Price", buyer)
    verify(generated + body)
    app = work / "watcher"
    frame = invoke(app, "contract", "--entry", "Price")["Price"]["frame"]
    pin({"frame": frame}, buyer)
    for declaration in (generated, header):
        source = declaration + body.replace("carry", "helper")
        verify(source)
        assert invoke(app, "run", "--entry", "amount")["result"] == 4
        verify(source.replace("u8", "u16"), "Price.frame changed")
        swapped = source.replace("op<word>(0,255) *% 10 +% op<u32>(0,255)",
                                 "op<u32>(0,255) *% 10 +% op<word>(0,255)")
        verify(swapped)
        assert invoke(app, "run", "--entry", "amount")["result"] == 40


def closed_method_choices(work):
    source = """pub method choose<T,Tag>(read x:T, out?:word) ok = out err =
family Make label static n
  pub fn label(x:word):word => n
instantiate Make(alpha,2)
instantiate Make(bravo,3)
bind choose<word,word> alpha
bind choose<word,u8> bravo
fn via<T>(x:T):word => choose<T,word>(x)
pub fn amount():word => via<word>(1)
"""
    client = "pub import quotes (amount,choose)\n"
    verify, pin = loan_clients(work, "quotes", "choose", client)
    verify(source)
    row = invoke(work / "watcher", "contract", "--entry", "choose")["choose"]
    pin({"bindings": row["bindings"]}, client)
    # Renaming the private route keeps the same selected worker.
    source = source.replace("via<", "through<")
    verify(source)
    assert invoke(work / "watcher", "run", "--entry", "amount")["result"] == 2
    direct = package(work, "direct", "import quotes (choose)\npub fn read():word => choose<word,word>(1)\n", "quotes")
    assert invoke(direct, "run", "--entry", "read")["result"] == 2
    # Reassign the keys without changing either worker or the set of available targets.
    swapped = source.replace("word> alpha", "word> bravo").replace("u8> bravo", "u8> alpha")
    verify(swapped, "choose.bindings changed")
    assert invoke(direct, "run", "--entry", "read")["result"] == 3
    assert invoke(work / "quotes", "run", "--entry", "amount")["result"] == 3


def private_storage_call(work):
    source = """record Part secret:u8 derive copy forget
pub opaque record Wallet inner:Part derive copy forget
fn make():Wallet => Wallet(Part(7))
fn openPart(box:&Wallet):Part => box.inner
pub codes Tariff = Charge=3
family Quote name static fee
  pub fn name():word
    box := make()
    part := openPart(&box)
    return word(part.secret) +% fee
instantiate Quote(price,Tariff::Charge)
"""
    client = "pub import sale (price,Tariff)\n"
    verify, pin = loan_clients(work, "sale", "Tariff", client)
    verify(source)
    row = invoke(work / "watcher", "contract")
    assert "secret" not in json.dumps(row)
    pin(row["Tariff"], client)
    verify(source.replace("secret", "balance"))
    assert invoke(work / "watcher", "run", "--entry", "price")["result"] == 10
    verify(source.replace("Charge=3", "Charge=5"), "Tariff.codes changed")


def shared_generation(work):
    source = """family Issue
  pub codes Shared = Charge=2
  pub fn Shared(x:word):word => x +% 7
instantiate Issue
fn choose<T>(x:T):word => 3
bind choose<word> Shared
fn via<T>(x:T):word => choose<T>(x)
pub fn rate():word => via<word>(0)
"""
    issuer = package(work, "issuer", source)
    relay = package(work, "quoted", "pub import issuer (Shared,rate)\npub fn price():word => rate()\n", "issuer")
    buyer = package(work, "market", """pub import quoted (Shared,price)
import issuer (Shared as Direct)
pub fn total():word => Direct(0) +% Shared::Charge
""", "quoted", "issuer")
    offer = invoke(buyer, "contract", "--entry", "Shared")
    invoke(relay, "pack", "-o", work / "quoted.vpkg")
    manifest = buyer / "vive.toml"
    manifest.write_text(manifest.read_text().replace('"../quoted"', '{artifact="../quoted.vpkg"}'))
    # Both imports carry the same two outputs of one application.
    assert invoke(buyer, "contract", "--entry", "Shared") == offer

    # The packed price calls an opaque rate. A source body with other direct
    # calls or a different concrete selection cannot supply that same worker.
    for call in ("Shared(0)", "via<u8>(0)"):
        (issuer / "lib.vive").write_text(source.replace("via<word>(0)", call))
        invoke(buyer, error="conflicting checked calls")


def shared_dispatch(work):
    original = """pub fn price<T>(x:word):word => x +% 2
pub fn via<T,U>(x:word):word => price<T>(x)
extern c threadsafe fn fee() -> n:word = read_fee effect pure
fn billed(x:word):word => x +% fee()
bind price<u16> billed
"""
    supplier = package(work, "supplier", original)
    body = "import supplier (via)\npub fn quote(x:word):word => via<word,u8>(x)\n"
    reader = package(work, "reader", body, "supplier")
    package(work, "sibling", "import supplier (via)\npub fn quote<U>(x:word):word => via<word,U>(x)\n", "supplier")
    buyer = package(work, "buyer", "pub import reader (quote)\npub import sibling (quote as live)\n",
                    "reader", "sibling")
    with (reader / "vive.toml").open("a") as f:
        f.write('[native]\ntrust=["supplier@1/lib.vive"]\n')
    archive = work / "reader.vpkg"
    invoke(reader, "pack", "--body", "quote", "-o", archive)
    manifest = buyer / "vive.toml"
    manifest.write_text(manifest.read_text().replace('"../reader"', '{artifact="../reader.vpkg"}'))

    source = supplier / "lib.vive"
    source.write_text(original + "bind price<u8> billed\n")
    invoke(buyer, error="conflicting registrations")
    invoke(reader, "pack", "--body", "quote", "-o", archive)
    assert not invoke(buyer, "contract", "--entry", "quote")["quote"]["providers"]
    source.write_text(original + "bind price<word> billed\n")
    invoke(buyer, error="conflicting compiled application")
    invoke(reader, "pack", "-o", archive)
    assert invoke(buyer, "contract", "--entry", "quote")["quote"]["providers"]
    # Now the archive would redirect the sibling's freshly checked default.
    source.write_text(original)
    invoke(buyer, error="conflicting compiled application")


def shared_partial_dispatch(work):
    source = """pub record Local
pub policy fn levy<R,A,B>(edit n:word):word => 7
arithmetic trap
pub fn ask<A,B>(edit n:word):word => levy<Local,A,B>(edit n)
fn charge(edit n:word):word
  n += 5
  return 7
bind levy<Local,u16,u8> charge
"""
    supplier = package(work, "supplier", source)
    reader = package(work, "reader", """import supplier (ask)
pub fn quote<T>(edit n:word):word => ask<T,T>(edit n)
""", "supplier")
    buyer = package(work, "buyer", "import supplier (Local)\npub import reader (quote)\n", "supplier")
    manifest = buyer / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"')
                        + 'reader={artifact="../reader.vpkg"}\n')
    (buyer / "api.json").write_text('{"quote":{"ensures":["faultFree"]}}')
    archive = work / "reader.vpkg"
    invoke(reader, "pack", "-o", archive)
    invoke(buyer)
    # Both the ordinary call and the policy call share two type arguments.
    body = supplier / "lib.vive"
    body.write_text(source + "bind levy<Local,u8,u16> charge\nbind ask<u8,u16> charge\n")
    invoke(buyer, error="conflicting registrations")
    invoke(reader, "pack", "-o", archive)
    invoke(buyer)
    for target in ("ask<u16,u16>", "levy<Local,u16,u16>"):
        body.write_text(source + f"bind {target} charge\n")
        invoke(buyer, error="conflicting compiled application")
    invoke(reader, "pack", "-o", archive)
    invoke(buyer, error="quote.ensures")


def nested_worker_overrides(work):
    source = """pub record Coin
pub method levy<R,U>(out?:word) ok = out err =
fn low<U>():word => 3
fn high<U>():word => 5
fn inner<U>():word => low<U>()
fn forward<U>():word => inner<U>()
fn plain<U>():word => forward<U>()
bind levy<Coin,_> plain
pub fn ask<R,U>():word => levy<R,U>()
fn premium():word => 7
bind ask<Coin,u16> premium
"""
    supplier = package(work, "supplier", source)
    reader = package(work, "reader", """import supplier (Coin,ask)
pub fn quote<T>():word => ask<Coin,T>()
""", "supplier")
    override = "bind levy<Coin,u8> premium\n"

    def issue(text, cache):
        (supplier / "lib.vive").write_text(text)
        archive = work / "reader.vpkg"
        invoke(reader, "pack", "-o", archive, cache=cache)
        with zipfile.ZipFile(archive) as packed:
            return json.loads(packed.read("interface.json")).get("choices", [])

    fixed = issue(source, "add")
    buyer = package(work, "nested", "import reader (quote)\npub fn price():word => quote<word>()\n")
    manifest = buyer / "vive.toml"
    manifest.write_text(manifest.read_text() + 'reader={artifact="../reader.vpkg"}\n')
    grant = invoke(buyer, "contract")
    (buyer / "api.json").write_text(json.dumps(grant))
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    assert invoke(buyer, "run", "--entry", "price")["result"] == 3
    opened = issue(source + override, "withdraw")
    assert fixed != opened
    assert issue(source, "withdraw") == fixed
    assert issue(source + override, "add") == opened
    changed = source.replace("=> low<U>()", "=> high<U>()")
    updated = issue(changed, "fresh")
    assert fixed != updated
    assert issue(changed, "withdraw") == updated
    issue(source, "retire")
    assert issue(changed + "bind low<word> premium\n", "retire") == updated
    assert invoke(buyer, "run", "--entry", "price")["result"] == 5


def receiver_worker_overrides(work):
    source = """pub record Local
pub method levy<R,K,A,B>(n:word out?:word) ok = out err =
pub policy fn keep<K,A,B>(edit n:word):word => 7
fn charge(edit n:word):word
  n = n +% 5
  return 7
fn discount(edit n:word):word
  n = n +% 2
  return 7
bind levy<Local,_,_,_> keep
"""
    supplier = package(work, "supplier", source)
    reader = package(work, "reader", """import supplier (levy,Local)
pub fn quote<T>(stamp:T,edit n:word):word => levy<Local,u8,T,T>(edit n)
""", "supplier")
    buyer = package(work, "buyer", """import supplier (Local,levy,keep)
import reader (quote)
pub fn direct<T>(edit n:word):word => keep<u8,T,T>(edit n)
pub fn routed<T>(edit n:word):word => levy<Local,u8,T,T>(edit n)
pub fn price(n:word):word
  x := n
  fee := quote<u16>(u16(1),edit x)
  return x +% fee
""", "supplier")
    with (buyer / "vive.toml").open("a") as f:
        f.write('reader={artifact="../reader.vpkg"}\n')
    archive = work / "reader.vpkg"
    body = supplier / "lib.vive"
    assert invoke(reader, "contract")["quote"]["readOnly"] == [1]

    # A fixed receiver and its worker have independent choices. Keep the
    # receiver even when an earlier worker override leaves its body open.
    for initial, changed in (("", "keep<u8,u16,u16>"),
                             ("bind keep<u8,u8,u8> charge\n", "levy<Local,u8,u16,u16>")):
        body.write_text(source + initial)
        invoke(reader, "pack", "-o", archive)
        assert invoke(buyer, "run", "--entry", "price", "--inputs", "32")["result"] == 39
        body.write_text(source + initial + f"bind {changed} charge\n")
        invoke(buyer, error="conflicting compiled application")
        after = invoke(reader, "contract")
        assert after == invoke(reader, "contract", cache="fresh")
        assert after["quote"]["readOnly"] == []
        invoke(reader, "pack", "-o", archive)
        local = invoke(buyer, "contract")
        assert local["routed"]["readOnly"] == local["direct"]["readOnly"] == []
        assert invoke(buyer, "run", "--entry", "price", "--inputs", "32")["result"] == 44

        body.write_text(source + initial + f"bind {changed} discount\n")
        operation = changed.partition("<")[0]
        invoke(buyer, error=f"conflicting registrations from 'supplier@1/lib.vive' for 'supplier@1::{operation}'. Repack")

    body.write_text(source)
    invoke(buyer, error="conflicting registrations from 'supplier@1/lib.vive'")

    # A different issuer can still extend the policy for its own receiver.
    (reader / "lib.vive").write_text("""import supplier (keep)
pub record Coin
fn tax(edit n:word):word
  n = n +% 5
  return 7
bind keep<Coin,u8,u8> tax
""")
    invoke(reader, "pack", "-o", archive)
    (buyer / "lib.vive").write_text("""pub import supplier (keep as bid)
import reader (Coin)
pub fn price(edit n:word):word => bid<Coin,u8,u8>(edit n)
""")
    grant = invoke(buyer, "contract", "--entry", "bid")
    assert grant["bid"] == invoke(buyer, "contract")["bid"]
    (buyer / "bid.json").write_text(json.dumps(grant))
    manifest = buyer / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="bid.json"'))
    assert invoke(buyer, "run", "--entry", "price", "--inputs", "32")["edits"] == {"n": 37}
    (_, binding), = invoke(buyer, "interface")["contracts"]["bindings"]
    (types, target), = binding["targets"]
    assert target is None and types[1:] == ["octet", "octet"]


def callback_storage(work):
    body = """opaque record Grain align 64 allocator c {grain} pool_free n:word
opaque record Flour align 64 allocator c {flour} pool_free n:word
fn reserve<T>(row:&word):word
  let cells:slots<T>
  slots.init cells 1 ?
  drop cells
  return 19
extern c noescape fn first(row:&word) -> n:word = visit_first via reserve<Grain>
extern c noescape fn last(row:&word) -> n:word = visit_last via reserve<Flour>
pub fn price(row:&word,flag:word):word
  if flag == 0 return first(row)
  return last(row)
"""
    verify, pin = loan_clients(work, "pools", "price", "pub import pools (price)\n", native=True)
    with (work / "pools" / "vive.toml").open("a") as f:
        f.write('[native]\ntrust=["pools@1/lib.vive"]\n')
    original = body.format(grain="alloc_one", flour="alloc_two")
    verify(original)
    row = invoke(work / "watcher", "contract", "--entry", "price")["price"]
    pin({"providers": row["providers"]})
    verify(original.replace("Grain", "Crop"))
    # Both hooks remain reachable but the drivers exchange authority.
    verify(body.format(grain="alloc_two", flour="alloc_one"), "price.providers changed")


def generic_storage_authorities(work):
    body = """opaque record Grain {hook} item:word
extern c fn note(x:word) = grain_release
fn close(x:word)
  note(x)
fn reserve<S,T>():word
  let fixed:slots<S>
  slots.init fixed 1 ?
  drop fixed
  let other:slots<T>
  slots.init other 1 ?
  drop other
  return {result}
pub fn forward<T>():word => reserve<Grain,T>()
"""
    verify, pin = loan_clients(work, "grain", "forward", "pub import grain (forward)\n", native=True)
    lib = work / "grain"
    with (lib / "vive.toml").open("a") as f:
        f.write('[native]\ntrust=["grain@1/lib.vive"]\n')
    # The default calls C. This fixed selection uses the ordinary override.
    pure = body.format(hook="", result="pick<S>()") + """fn pick<A>():word
  note(7)
  return 3
fn ordinary():word => 19
bind pick<Grain> ordinary
"""
    verify(pure)
    row = invoke(lib, "contract", "--entry", "forward")["forward"]
    assert not row["trust"] and not row["providers"]

    # The fixed resident delegates to a public worker while T stays open.
    named = body.format(hook="dispose via close", result="19").replace("fn close", "pub fn close")
    verify(named)
    providers = invoke(lib, "contract", "--entry", "forward")["forward"]["providers"]
    pin({"providers": providers})
    verify(named.replace("close", "retire"), "forward.providers changed")

    pin({"trust": row["trust"]})
    pool, dispose = "align 64 allocator c allocate release", "dispose via close"
    for hook in (pool, dispose):
        verify(body.format(hook=hook, result="19"), "forward.trust now needs")
        row = invoke(lib, "contract", "--entry", "forward")["forward"]
        assert row["trust"] == ["grain@1/lib.vive"] and len(row["providers"]) == 1

    # Keep the disposer-only grant when a loan exposes Grain with both hooks.
    pin({"providers": row["providers"]}, "pub import grain (view as forward)\n")
    verify(body.format(hook=pool + " " + dispose, result="19") + "pub fn view<T>(row:&Grain):word => 19\n")

    # Keep every public operation on a cycle, not just the first path
    # to the disposer. An unrelated recursive call has no provider.
    roles = package(work, "roles", body.format(hook=dispose, result="19") + """
pub fn idle<T>(n:word):word
  if n == 0 return 0
  return idle<T>(n - 1)
pub policy fn fee<R,A,B,C,D>():word => reserve<Grain,A>()
pub fn rotate<A,B,C,D>(n:word):word
  if n == 0
    return fee<word,A,B,C,D>() +% idle<A>(n)
  if n == 1
    return rotate<B,C,D,A>(0)
  return rotate<B,A,C,D>(n - 1)
""")
    with (roles / "vive.toml").open("a") as f:
        f.write('[native]\ntrust=["roles@1/lib.vive"]\n')
    report = invoke(roles, "contract")
    assert not report["idle"]["providers"]
    provider, = report["rotate"]["providers"]
    assert provider["leaf"]["external"]["symbol"] == "grain_release"
    expected = []
    for order in permutations("0123"):
        types = [{"kind": "parameter", "name": i} for i in order]
        expected.append({"declaration": "roles@1::rotate", "types": types})
        expected.append({"declaration": "roles@1::fee", "types": [{"kind": "word"}, *types]})
    assert provider["operations"] == sorted(expected, key=lambda op: json.dumps(op, sort_keys=True))


def callback_bindings(work):
    body = """extern c threadsafe fn red() -> n:word = cap_red effect pure
extern c threadsafe fn blue() -> n:word = cap_blue effect pure
fn a(row:&word):word => red()
fn b(row:&word):word => blue()
pub method pick<T>(read row:&word out?:word) ok = out err =
bind pick<u8> {left}
bind pick<u16> {right}
"""
    client = """extern c noescape fn first(row:&word) -> n:word = visit_first via pick<u8>
extern c noescape fn last(row:&word) -> n:word = visit_last via pick<u16>
pub fn price(row:&word,flag:word):word
  if flag == 0 return first(row)
  return last(row)
"""
    original = body.format(left="a", right="b")
    seller = package(work, "picker", original)
    app = package(work, "caller", "import picker (pick)\n" + client, "picker")
    offer = invoke(app, "contract", "--entry", "price")
    sample = work / "callbacks.vive"
    sample.write_text(original + client)
    api = json.loads(subprocess.check_output([ROOT / "vive", "api", sample, "--entry", "price"]))

    def operands(rows):
        return {r["leaf"]["external"]["symbol"]: r["callback"]["types"] for r in rows if "callback" in r}

    assert operands(api["functions"][0]["providers"]) == operands(offer["price"]["providers"])
    (seller / "lib.vive").write_text(body.format(left="b", right="a"))
    swapped = invoke(app, "contract", "--entry", "price")
    assert swapped["price"]["providers"] != offer["price"]["providers"]
    (app / "api.json").write_text(json.dumps(swapped))
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    invoke(app)
    (seller / "lib.vive").write_text(original)
    invoke(app, error="price.providers changed")


def routed_callback_disposal(work):
    body = """record Choice derive copy forget
opaque record Item dispose via finish n:word
extern c threadsafe noescape fn finish(n:word) = close_item
method choose<S,T>(read row:&S out?:word) ok = out err =
fn reserve<T>(row:&Choice):word
  let cells:slots<T>
  slots.init cells 1 ?
  drop cells
  return 19
bind choose<Choice,_> reserve
extern c noescape fn visit<T>(row:&Choice) -> n:word = call_visit via choose<Choice,T>
pub fn price(row:&Choice):word => visit<Item>(row)
"""
    verify, pin = loan_clients(work, "cleanup", "price", "pub import cleanup (price)\n", native=True)
    with (work / "cleanup" / "vive.toml").open("a") as manifest:
        manifest.write('[native]\ntrust=["cleanup@1/lib.vive"]\n')
    verify(body)
    row = invoke(work / "watcher", "contract", "--entry", "price")["price"]
    pin({"providers": row["providers"]})
    verify(body.replace("finish", "retire"))
    verify(body.replace("close_item", "other_close"), "price.providers changed")


def callback_authorities(work):
    body = """extern c threadsafe fn red() -> n:word = cap_red effect pure
extern c threadsafe fn blue() -> n:word = cap_blue effect pure
fn pick<T>():word => {left}()
fn alternate():word => {right}()
bind pick<u16> alternate
fn visit<T>(row:&word):word => pick<T>()
extern c noescape fn left(row:&word) -> n:word = visit_left via visit<u8>
extern c noescape fn right(row:&word) -> n:word = visit_right via visit<u16>
pub fn price(row:&word,flag:word):word
  if flag == 0 return left(row)
  return right(row)
"""
    original = body.format(left="red", right="blue")
    app = package(work, "visits", original)
    (app / "api.json").write_text(json.dumps(invoke(app, "contract")))
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"') +
                        '[exports]\nprice="vive_price"\n[native]\ntrust=["visits@1/lib.vive"]\n')
    source = app / "lib.vive"
    source.write_text(original.replace("visit<", "bridge<"))
    invoke(app)
    # The u16 override reaches blue. Swapping the two capabilities keeps
    # the total set of symbols but changes which host can invoke each one.
    target = work / "visits-c"
    for edit in (original.replace("cap_blue", "cap_other"), body.format(left="blue", right="red")):
        source.write_text(edit)
        invoke(app, "emit", "-o", target, error="price.providers changed")
        assert not target.exists()


def generated_host_bindings(work):
    package(work, "driver_family", """pub family Bind name T host cb
  extern c noescape fn name(q:&T, n:word) -> value:word = host via cb
pub family Lend name T field
  extern region fn name(row:&T) -> item:&word@row = field
""")
    source = """import driver_family (Bind, Lend)
record Rate base:word derive copy forget
pub fn basic(q:&Rate, n:word):word => q.base +% n
pub fn double(q:&Rate, n:word):word => q.base +% (2 *% n)
instantiate Bind fetch Rate visit_rate basic
pub fn price():word
  q := Rate(14)
  return fetch(&q, 5)

pub opaque record Pair read location other:word derive forget
instantiate Lend resident Pair location
pub fn read(row:&Pair):word
  item := resident(row)
  return item
"""
    buyer = package(work, "rate_client", source, "driver_family")
    offer = invoke(buyer, "contract")
    (buyer / "api.json").write_text(json.dumps(offer))
    manifest = buyer / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    invoke(buyer)
    for selected in ("other_host basic", "visit_rate double"):
        (buyer / "lib.vive").write_text(source.replace("visit_rate basic", selected))
        invoke(buyer, error="price.providers changed")
    (buyer / "lib.vive").write_text(source.replace("Pair location", "Pair other"))
    invoke(buyer, error="read.providers changed")


def generated_calls(work):
    source = """family Make A B
  pub fn A():word => 2
  pub fn B():word => 3
instantiate Make spare unused
instantiate Make alpha bravo
pub static table Order
  alpha, bravo, alpha
"""
    provider = package(work, "prices", source)
    relay = package(work, "quote", """pub import prices (Order)
import prices (alpha,bravo)
pub fn rate():word
  n := 0
  static for op in Order
    n = n *% 10 +% op()
  return n
""", "prices")
    buyer = package(work, "receipt", "pub import quote (rate,Order)\n", "quote")
    offer = invoke(buyer, "contract")
    archive = work / "quote.vpkg"
    invoke(relay, "pack", "-o", archive)
    assert invoke(archive, "contract") == offer

    manifest = buyer / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    (buyer / "api.json").write_text(json.dumps(offer))
    assert invoke(buyer, "run", "--entry", "rate")["result"] == 232
    body = provider / "lib.vive"
    # Renumber the instance and extract one ordinary call through a private helper.
    source = source.replace("instantiate Make spare unused\n", "")
    source = source.replace("A():word => 2", "A():word => via()") + "fn via():word => 2\n"
    body.write_text(source)
    assert invoke(buyer, "run", "--entry", "rate")["result"] == 232

    # Reordering the same three calls changes the result.
    body.write_text(source.replace("alpha, bravo, alpha", "alpha, alpha, bravo"))
    invoke(buyer, error="Order.table changed")
    assert invoke(relay, "run", "--entry", "rate")["result"] == 223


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


def selected_policy_promises(work):
    source = """arithmetic trap
pub record Local
pub policy fn step<R>(n:word):word => n +% 1
fn pick(n:word):word => n +% 1
"""
    rates = package(work, "rates", source)
    offers = """import rates (Local, step)
pub fn price<R,T:integer>(x:T n:word):word => step<R>(n) +% T.bit_width
fn relay<A:integer,B>(x:A n:word):word => price<B,A>(x,n)
pub fn localPrice<T:integer>(x:T n:word):word => relay<T,Local>(x,n)
"""
    verify, pin = loan_clients(work, "offers", "localPrice", "pub import offers (price, localPrice)\n", "rates")
    verify(offers)
    receipt = invoke(work / "offers", "contract")
    assert receipt["price"]["ensures"] == [] and "effects" not in receipt["price"]
    pin({"ensures": ["faultFree", "workerSafe", "isolated"], "effects": []})
    verify(offers)
    direct = offers.replace("relay<T,Local>(x,n)", "step<Local>(n)")
    verify(direct + "fn parked():word => step<Local>(0)\n")
    selected = source + "bind step<Local> pick\n"
    (rates / "lib.vive").write_text(selected)
    verify(offers)
    (rates / "lib.vive").write_text(selected.replace("pick(n:word):word => n +%", "pick(n:word):word => n +"))
    verify(offers, 'localPrice.ensures no longer provides "faultFree"')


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


def recursive_binding_promises(work):
    source = """pub record Plain derive copy forget
pub method pick<R,A,B>(out?:word) ok = out err =
fn exact():word => 7
bind pick<Plain,word,u8> exact
pub fn rotate<R,A,B>(n:word):word
  if n == 0 return pick<R,A,B>()
  return rotate<R,A,B>(n - 1)
"""
    provider = package(work, "rotation", source)
    facade = package(work, "facade", "pub import rotation (rotate as turn)\n", "rotation")
    packed = package(work, "packed", "pub import rotation (rotate as turn)\n")
    with (packed / "vive.toml").open("a") as manifest:
        manifest.write('rotation={artifact="../rotation.vpkg"}\n')
    client = package(work, "client", """import rotation (Plain, rotate)
pub fn main():word => rotate<Plain,word,u8>(1)
""", "rotation")
    projects = [(provider, "rotate"), (facade, "turn"), (packed, "turn")]
    manifests = {p: (p / "vive.toml").read_text() for p, _ in projects}
    body = provider / "lib.vive"

    def install(text):
        body.write_text(text)
        invoke(provider, "pack", "-o", work / "rotation.vpkg")

    indirect = source.replace("return rotate<R,A,B>(n - 1)",
                              "return helper<R,A,B>(n - 1)\nfn helper<R,A,B>(k:word):word => rotate<R,A,B>(k)")
    first = "helper<R,A,B>(n - 1)"
    equal = "helper<R,A,A>(n - 1)"
    both = indirect.replace(first, f"{first} +% {equal}") + "bind pick<Plain,word,word> exact\n"
    nested = source.replace("  if n == 0", "  return helper<R,A,B>(n)\nfn helper<R,A,B>(n:word):word\n  if n == 0")
    narrowed = source.split("  if n == 0")[0] + """  return walk<R,A,A,B>(n +% 1)
fn walk<R,X,Y,Z>(k:word):word
  if k == 0 return pick<R,Y,Z>()
  return walk<R,Z,Y,X>(k - 1)
bind pick<Plain,word,word> exact
"""
    forwarded = nested.replace("return pick<R,A,B>()", "return relay<R,A,B>(1)") + """fn relay<R,A,B>(k:word):word => inner<R,A,B>(k)
fn inner<R,A,B>(k:word):word
  if k == 0 return pick<R,A,B>()
  return inner<R,A,B>(k - 1)
"""
    ground = nested.replace("if n == 0", "if n == 1").replace(
        "return rotate<R,A,B>(n - 1)", "return rotate<Plain,word,word>(1)") + "bind pick<Plain,word,word> exact\n"
    direct = nested.replace("return helper<R,A,B>(n)", "return pick<R,A,B>() +% helper<R,A,B>(n)")
    acyclic = source.replace("  if n == 0", "  if n == 1 return leaf<R,A,B>()\n  if n == 0")
    acyclic += "fn leaf<R,A,B>():word => 7\n"
    receiver = nested.replace("return rotate<R,A,B>(n - 1)", "return levy<Plain,R,A,B>()") + """method levy<P,R,A,B>(out?:word) ok = out err =
bind levy<Plain,_,_,_> via
fn via<R,A,B>():word => rotate<R,A,B>(0)
"""
    # The relay does not know its receiver. At entry it supplies X=B,
    # while the direct call supplies X=A. Both can reach the same worker.
    routes = source.replace("  return rotate<R,A,B>(n - 1)", """  if n == 1 return relay<Plain,R,A,B,B>()
  return helper<R,A,B,A>()
fn relay<P,R,A,B,X>():word => levy<P,R,A,B,X>()
method levy<P,R,A,B,X>(out?:word) ok = out err =
bind levy<Plain,_,_,_,_> helper
fn helper<R,A,B,X>():word => leaf<R,X,B>() +% rotate<R,A,B>(0)
fn leaf<R,A,B>():word => 7
bind leaf<Plain,word,u8> exact""")
    only_relay = routes.replace("return helper<R,A,B,A>()", "return relay<Plain,R,A,B,B>()")
    open_relay = routes.replace("relay<Plain,R,A,B,B>", "relay<R,R,A,B,B>")
    shared = routes.replace("relay<Plain,R,A,B,B>", "relay<Plain,R,A,B,A>").replace(
        "bind leaf<Plain,word,u8> exact\n", "")
    leaf = "leaf<R,A,B>():word => 7"
    requires_pick = "leaf<R,A,B>():word => pick<R,A,B>()"
    # No default guard or recursive self-duty tells the facade that
    # the selected helper changed. Its original selector is unchanged.
    unguarded = only_relay.replace("bind leaf<Plain,word,u8> exact\n", "").replace(
        leaf, requires_pick).replace("leaf<R,X,B>()", "leaf<R,A,B>()")
    # Matching Plain fixes both occurrences of R. An override at either
    # step of dispatch rules out a second visit to the helper default.
    repeated = shared.replace("relay<Plain,R,A,B,A>", "relay<R,R,word,u8,u8>")
    outer_exact = repeated + "bind levy<Plain,Plain,word,u8,u8> exact\n"
    worker_exact = repeated + "bind helper<Plain,word,u8,u8> exact\n"
    guarded = shared.replace("relay<Plain,R,A,B,A>", "relay<Plain,R,A,B>").replace(
        "fn relay<P,R,A,B,X>():word => levy<P,R,A,B,X>()", """fn relay<P,R,A,B>():word => inner<P>() +% pick<R,A,B>()
fn inner<P>():word => levy<P,P,word,u8,u8>()
bind inner<Plain> exact""")
    discharged = only_relay.replace("relay<Plain,R,A,B,B>", "relay<Plain,Plain,A,u8,word>").replace(
        "bind leaf<Plain,word,u8> exact\n", "")
    # Matching R against Plain informs dispatch, but the expression in
    # the public caller's tuple is still R, including on a second path.
    refined = shared.replace("relay<Plain,R,A,B,A>", "relay<R,R,A,B,A>")
    refined_only = unguarded.replace("relay<Plain,R,A,B,B>", "relay<R,R,A,B,A>")
    refined_exact = discharged.replace("relay<Plain,Plain,A,u8,word>", "relay<R,R,A,u8,word>")
    covered = [(shared, 14), (outer_exact, 7), (worker_exact, 7), (guarded, 14), (discharged, 14),
               (refined, 14), (refined_exact, 14)]
    cases = [
        (source, "return rotate<R,A,B>", "return rotate<R,B,A>", 7),
        (receiver, "return pick<R,A,B>", "return pick<R,B,A>", 7),
        (routes, leaf, requires_pick, 14),
        (only_relay, leaf, requires_pick, 14),
        (unguarded, "=> leaf<R,A,B>()", "=> leaf<R,X,B>()", 14),
        (refined_only, "=> leaf<R,A,B>()", "=> leaf<R,B,A>()", 14),
        (open_relay, leaf, requires_pick, 14),
        *((text, leaf, "leaf<R,A,B>():word => pick<R,B,A>()", value) for text, value in covered),
        (direct, "if n == 0 return pick<R,A,B>", "if n == 0 return pick<R,B,A>", 21),
        (acyclic, "return rotate<R,A,B>", "return rotate<R,B,A>", 7),
        (ground, "return pick<R,A,B>", "return pick<R,B,A>", 7),
        (indirect, "=> rotate<R,A,B>", "=> rotate<R,B,A>", 7),
        (both, "=> rotate<R,A,B>", "=> rotate<R,B,A>", 14),
        (nested, "return pick<R,A,B>", "return pick<R,B,A>", 7),
        (narrowed, "walk<R,Z,Y,X>", "walk<R,Z,X,Y>", 7),
        (forwarded, "return inner<R,A,B>", "return inner<R,B,A>", 7),
    ]
    for index, (initial, edge, replacement_edge, answer) in enumerate(cases):
        install(initial)
        assert invoke(client, "run", "--entry", "main")["result"] == answer
        pins = {}
        for p, name in projects:
            pins[p] = invoke(p, "contract", "--entry", name)[name]["requires"]
        assert pins[facade] == pins[packed]

        def pin(p, name):
            (p / "api.json").write_text(json.dumps({name: {"requires": pins[p]}}))
            (p / "vive.toml").write_text(manifests[p].replace("[package]", '[package]\ncontract="api.json"'))

        # Leave the reexports and their approvals untouched on supplier edits.
        for p, name in projects[1:]:
            pin(p, name)
            invoke(p)
        equivalent = initial.replace(f"{first} +% {equal}", f"{equal} +% {first}").replace("=> 7", "=> 9")
        if initial == indirect:
            # Inlining the base case asks for the same binding, but only
            # when the helper is selected. The original pin already covers it.
            equivalent = equivalent.replace(" => rotate<R,A,B>(k)",
                                             "\n  if k == 0 return pick<R,A,B>()\n  return rotate<R,A,B>(k)")
        swapped = initial.replace(edge, replacement_edge)
        replacements = [(equivalent, answer // 7 * 9)]
        if initial == indirect:
            # Moving the base case into the helper (not just copying
            # it) leaves a single call in the same entry coordinates.
            replacements.append((nested, 7))
        if initial == refined_only:
            replacements.append((refined_only.replace("=> leaf<R,A,B>()", "=> leaf<R,X,B>()"), 14))
        if (initial, answer) in covered:
            replacements.append((initial.replace(leaf, requires_pick), answer))
        if initial == receiver:
            # Reordering only the forwarded arguments changes the second
            # visit to the base case, not the first helper application.
            replacements.append((receiver.replace("levy<Plain,R,A,B>", "levy<Plain,R,B,A>"), None))
        if initial == direct:
            replacements.append((nested, 7))
        if initial == source:
            extracted = source.replace("return pick<R,A,B>()", "return base<R,A,B>()")
            replacements.append((extracted + "fn base<R,A,B>():word => pick<R,A,B>()\n", 7))
        if initial == acyclic:
            with_call = acyclic.replace(leaf, requires_pick)
            replacements += [(with_call, 7), (with_call + "bind leaf<Plain,word,u8> exact\n", 7)]
        if initial == both:
            # Removing a route must not change the names of the formals
            # on the remaining edge. Keep the two calls, then drop one.
            replacements += [(both.replace(equal, first), 14), (both.replace(f" +% {equal}", ""), 7)]
        replacements.append((swapped, None))
        for trial, (replacement, expected) in enumerate(replacements):
            install(replacement)
            if expected is None:
                invoke(client, error="no implementation for")
            else:
                assert invoke(client, "run", "--entry", "main")["result"] == expected
            for p, name in projects:
                if p == provider:
                    pin(p, name)
                error = f"{name}.requires now needs" if expected is None else None
                invoke(p, error=error)
                invoke(p, cache=f"cold-{index}-{p.name}-{trial}", error=error)
                if p == provider:
                    (p / "vive.toml").write_text(manifests[p])
        for p, _ in projects[1:]:
            (p / "vive.toml").write_text(manifests[p])

    # Shared diamonds have exponentially many paths but only two calls
    # per worker. The contract describes transitions rather than paths.
    layers = 10
    groups = source.replace("return rotate<R,A,B>(n - 1)", "return left0<R,A,B>(n - 1) +% right0<R,A,B>(n - 1)")
    for level in range(layers):
        tail = ("rotate<R,A,B>(n)" if level + 1 == layers else
                f"left{level+1}<R,A,B>(n) +% right{level+1}<R,A,B>(n)")
        for side in ("left", "right"):
            groups += f"fn {side}{level}<R,A,B>(n:word):word => {tail}\n"
    install(groups)
    assert invoke(client, "run", "--entry", "main")["result"] == 7 * 2**layers
    for p, name in projects:
        contract = invoke(p, "contract", "--entry", name)[name]
        assert len(contract["requires"]) <= 4 * layers + 3, contract["requires"][:5]


def family_binding_promises(work):
    source = """pub record Cell<T> payload:T derive copy forget
interface Version<Rows,Tag>
  fn item(self:&Self):word
fn plain(p:&word):word => 7
impl Version<word,u8> for word
  item = plain
method pick<U>(out?:word) ok = out err =
fn version<U>(p:&Cell<U>):word => 7
impl<T> Version<word[2],u8> for Cell<T>
  item = version
pub fn quote<R>(p:&R):word => Version.item<R,word,u8>(p)
"""
    verify, pin = loan_clients(work, "versions", "quote", "pub import versions (quote)\n")
    provider = work / "versions"
    client = package(work, "client", """import versions (Cell, quote)
pub fn main():word
  n:word := 1
  return quote(&n)
""", "versions")
    original = (client / "lib.vive").read_text()
    cell = original.replace("return quote(&n)", "using x := Cell(n)\n  return quote(&x)")
    for associated, reachable in [("word[2],u8", False), ("T,T", False), ("T,u8", True)]:
        # Both the shape of the associated types and equalities shared
        # between them restrict which receivers can serve the wrapper.
        before = source.replace("word[2],u8", associated)
        after = before.replace("p:&Cell<U>):word => 7", "p:&Cell<U>):word => pick<U>()")
        (provider / "lib.vive").write_text(before)
        (client / "lib.vive").write_text(cell if reachable else original)
        assert invoke(client, "run", "--entry", "main")["result"] == 7
        needs = invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]
        pin({"requires": needs})
        verify(before)
        verify(after, "quote.requires now needs" if reachable else None)
        if reachable:
            invoke(client, error="no implementation for")
            # The associated argument fixes U even with an open receiver.
            verify(after + "fn fixed():word => 9\nbind pick<word> fixed\n")
            assert invoke(client, "run", "--entry", "main")["result"] == 9
        else:
            assert invoke(client, "run", "--entry", "main")["result"] == 7

    # The associated row still fixes T=word when the tag K of Cell<T,K>
    # is unknown. Check both a direct binding and a displaced default.
    pair = source.replace("Cell<T> payload:T", "Cell<T,K> payload:T tag:K").replace(
        "version<U>(p:&Cell<U>)", "version<U,K>(p:&Cell<U,K>)").replace(
        "impl<T> Version<word[2],u8> for Cell<T>", "impl<T,K> Version<T,u8> for Cell<T,K>")
    pair += "fn fixed():word => 9\nfn leaf<T>():word => pick<T>()\n"
    (client / "lib.vive").write_text(cell.replace("Cell(n)", "Cell(n,true)"))
    for target in ("pick", "leaf"):
        before = pair + f"bind {target}<word> fixed\n"
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 7
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        for param in ("U", "K"):
            after = before.replace("p:&Cell<U,K>):word => 7", f"p:&Cell<U,K>):word => {target}<{param}>()")
            if param == "U":
                verify(after)
                assert invoke(client, "run", "--entry", "main")["result"] == 9
            else:
                verify(after, "quote.requires now needs")
                invoke(client, error="no implementation for")

    # Both entrances select exact implementations, but not for the
    # same key. Joining U before dispatch invents a call to the default.
    left, right = "Version.item<R,word,u8>(p)", "Version.item<S,u8,u8>(q)"
    for target in ("pick", "leaf"):
        keys = [f"bind {target}<{t}> fixed\n" for t in ("word", "u8")]
        for tags in (False, True):
            value = ",true" if tags else ""
            template = pair if tags else source.replace("Version<word[2],u8>", "Version<T,u8>") + (
                "fn fixed():word => 9\nfn leaf<T>():word => pick<T>()\n")
            (client / "lib.vive").write_text(original.replace(
                "return quote(&n)", f"b:u8 := 1\n  using x := Cell(n{value})\n"
                                    f"  using y := Cell(b{value})\n  return quote(&x,&y)"))
            for a, b in ((left, right), (right, left)):
                before = template.replace("quote<R>(p:&R)", "quote<R,S>(p:&R,q:&S)").replace(
                    left, f"{a} +% {b}") + "".join(keys)
                (provider / "lib.vive").write_text(before)
                assert invoke(client, "run", "--entry", "main")["result"] == 14
                pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
                verify(before)
                for callee in (target, "relay"):
                    body = before + (f"fn relay<X>():word => {target}<X>()\n" if callee == "relay" else "")
                    after = body.replace(">):word => 7", f">):word => {callee}<U>()")
                    verify(after)
                    assert invoke(client, "run", "--entry", "main")["result"] == 18
                    for key in keys:
                        verify(after.replace(key, ""), "quote.requires now needs")
                        invoke(client, error="no implementation for")
                if tags:
                    verify(after.replace("relay<U>()", "relay<K>()"), "quote.requires now needs")
                    invoke(client, error="no implementation for")

    # A single entry forks and reconverges before the last deferred
    # receiver. Both variants must survive the shared relay.
    chain = """pub record Gate derive copy forget
method start<R,P,K>(out?:word) ok = out err =
method levy<P,K,U>(out?:word) ok = out err =
method route<K,U>(out?:word) ok = out err =
method pick<U>(out?:word) ok = out err =
fn fixed():word => 9
fn leaf<X>():word => pick<X>()
bind start<Gate,_,_> launch
bind levy<Gate,_,_> middle
bind route<Gate,_> via
fn launch<P,K>():word => levy<P,K,word>() +% levy<P,K,u8>()
fn middle<K,U>():word => route<K,U>()
fn via<U>():word => 7
pub fn quote<R,P,K>():word => start<R,P,K>()
"""
    for repeated in (False, True):
        prefix = chain.replace("quote<R,P,K>():word => start<R,P,K>", "quote<R>():word => start<R,R,R>") if repeated else chain
        actual = "Gate" if repeated else "Gate,Gate,Gate"
        (client / "lib.vive").write_text(f"import versions (Gate, quote)\npub fn main():word => quote<{actual}>()\n")
        for target in ("pick", "leaf"):
            keys = [f"bind {target}<{t}> fixed\n" for t in ("word", "u8")]
            before = prefix + "".join(keys)
            (provider / "lib.vive").write_text(before)
            assert invoke(client, "run", "--entry", "main")["result"] == 14
            pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
            verify(before)
            body = before.replace("=> 7", f"=> {target}<U>()")
            for after in (body, body.replace("levy<P,K,word>() +% levy<P,K,u8>()",
                                              "levy<P,K,u8>() +% levy<P,K,word>()")):
                verify(after)
                assert invoke(client, "run", "--entry", "main")["result"] == 18
                for key in keys:
                    verify(after.replace(key, ""), "quote.requires now needs")
                    invoke(client, error="no implementation for")

    # A backedge reaches a second exact application before the open
    # receiver is selected. Neither visit runs the generic default.
    cycle = chain.split("fn launch")[0].replace("bind levy<Gate,_,_> middle\n", "").replace(
        "method levy<P,K,U>(out?:word) ok = out err =\n", "") + """fn launch<K,U>():word => walk<K,U>(0) +% walk<K,U>(1)
fn walk<K,U>(n:word):word
  if n == 0 return route<K,U>()
  return walk<K,u8>(n - 1)
fn via<U>():word => 7
pub fn quote<R,K>():word => start<R,K,word>()
"""
    (client / "lib.vive").write_text("import versions (Gate, quote)\npub fn main():word => quote<Gate,Gate>()\n")
    for target in ("pick", "leaf"):
        keys = [f"bind {target}<{t}> fixed\n" for t in ("word", "u8")]
        before = cycle + "".join(keys)
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 14
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        after = before.replace("=> 7", f"=> {target}<U>()")
        verify(after)
        assert invoke(client, "run", "--entry", "main")["result"] == 18
        for key in keys:
            verify(after.replace(key, ""), "quote.requires now needs")
            invoke(client, error="no implementation for")

    # Rotation and swap reach 12! distinct tuples. A new array
    # obligation must not be covered by an approval for the cycle.
    params = "A,B,C,D,E,F,G,H,I,J,K,L"
    orbit = f"""method pick<U>(out?:word) ok = out err =
pub fn quote<{params}>(n:word):word
  if n == 0 return pick<A>()
  return quote<B,C,D,E,F,G,H,I,J,K,L,A>(n - 1) +% quote<B,A,C,D,E,F,G,H,I,J,K,L>(n - 1)
"""
    (provider / "lib.vive").write_text(orbit)
    pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
    verify(orbit)
    verify(orbit.replace("pick<A>()", "pick<A>() +% pick<B[2]>()"), "quote.requires now needs")

    # Two independent rotations first bring both u8s to the front
    # on visit 272. The first 256 visits all have exact choices. A
    # truncated traversal would publish no binding for pick at all.
    short = [f"A{i}" for i in range(16)]
    long = [f"B{i}" for i in range(17)]
    columns = ",".join(short + long)
    shifted = ",".join(short[1:] + short[:1] + long[1:] + long[:1])
    initial = ",".join(["word"] * 15 + ["u8"] + ["word"] * 16 + ["u8"])
    open_slots = ",".join(["_"] * 33)
    delayed = f"""pub record Gate derive copy forget
method start<R,{columns}>(out?:word) ok = out err =
method pick<X,Y>(out?:word) ok = out err =
fn fixed():word => 7
bind pick<word,word> fixed
bind pick<word,u8> fixed
bind pick<u8,word> fixed
fn walk<{columns}>(n:word):word
  if n == 0 return pick<A0,B0>()
  return walk<{shifted}>(n - 1)
fn launch<{columns}>():word => walk<{columns}>(271)
bind start<Gate,{open_slots}> launch
pub fn quote<R>():word => start<R,{initial}>()
"""
    (provider / "lib.vive").write_text(delayed)
    late = invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]
    assert any(row.get("goal", row).get("binding", {}).get("method", "").startswith("pick@")
               for row in late if isinstance(row, dict)), late
    (client / "lib.vive").write_text("import versions (Gate, quote)\npub fn main():word => quote<Gate>()\n")
    invoke(client, error="no implementation for")

    # The concrete policy peels its child, while the open call can
    # grow the associated type eightfold on every further selection.
    growing = """pub record Oct<A,B,C,D,E,F,G,H> code:word derive copy forget
pub record Policy<X,Y> first:X child:Y derive copy forget
interface Store<First>
  fn prepare(self:&Self):word
fn allocate<X,Y>(p:&Policy<X,Y>):word => Store.prepare<Y,Oct<X,X,X,X,X,X,X,X>>(&p.child)
impl<A,B> Store<A> for Policy<A,B>
  prepare = allocate
fn stop(p:&word):word => 7
impl Store<Oct<word,word,word,word,word,word,word,word>> for word
  prepare = stop
pub fn quote<P>(p:&P):word => Store.prepare<P,word>(p)
"""
    (provider / "lib.vive").write_text(growing)
    (client / "lib.vive").write_text(cell.replace("Cell", "Policy").replace("Policy(n)", "Policy(n,n)"))
    assert invoke(client, "run", "--entry", "main")["result"] == 7
    pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
    verify(growing)
    verify(growing.replace("=> 7", "=> 9"))
    assert invoke(client, "run", "--entry", "main")["result"] == 9

    # Changing the implementation makes its U come from the caller's
    # A instead of word. The unconditional pick<A> still covers that
    # selection, not a call on the unrelated, unknown K.
    covered = pair.replace("quote<R>", "quote<R,A>").replace(
        "Version.item<R,word,u8>", "pick<A>() +% Version.item<R,A,word>")
    covered += "bind pick<word> fixed\n"
    (client / "lib.vive").write_text(cell.replace("Cell(n)", "Cell(n,true)").replace(
        "quote(&x)", "quote<Cell<word,bool>,word>(&x)"))
    for call in ("pick<U>()", "leaf<U>()"):
        body = covered.replace("p:&Cell<U,K>):word => 7", f"p:&Cell<U,K>):word => {call}")
        before = body.replace("Version<T,u8>", "Version<word,T>")
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 18
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        after = body.replace("Version<T,u8>", "Version<T,word>")
        verify(after)
        assert invoke(client, "run", "--entry", "main")["result"] == 18
        verify(after.replace(call, call.replace("<U>", "<K>")), "quote.requires now needs")
        invoke(client, error="no implementation for")

    # Naming a second parameter in a new default condition does not
    # change the first parameter of the existing requirement.
    conditional = pair.replace("Version<T,u8>", "Version<T,K>").replace(
        "quote<R>", "quote<R,A,B>").replace("item<R,word,u8>", "item<R,A,B>").replace(
        "p:&Cell<U,K>):word => 7", "p:&Cell<U,K>):word => pick<U>()").replace(
        "leaf<T>()", "leaf<T,V>()")
    conditional += "bind pick<word> fixed\nbind leaf<word,u8> fixed\n"
    (client / "lib.vive").write_text(cell.replace("Cell(n)", "Cell(n,true)").replace(
        "quote(&x)", "quote<Cell<word,bool>,word,bool>(&x)"))
    (provider / "lib.vive").write_text(conditional)
    assert invoke(client, "run", "--entry", "main")["result"] == 9
    pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
    verify(conditional)
    verify(conditional.replace("pick<U>()", "leaf<U,K>()"))
    assert invoke(client, "run", "--entry", "main")["result"] == 9
    verify(conditional.replace("pick<U>()", "leaf<K,U>()"), "quote.requires now needs")
    invoke(client, error="no implementation for")

    # Moving a default call into the implementation preserves its guard
    # in entry coordinates. A different second operand can select the
    # default instead of the bound leaf even if pick still uses U.
    moved = conditional.replace("pick<U>()", "leaf<U,K>()")
    exact = moved.replace("bind pick<word> fixed\n", "").replace("leaf<word,u8>", "leaf<word,bool>")
    for after, different in ((moved, "K,U"), (exact, "U,U")):
        before = after.replace("leaf<U,K>()", "7").replace(
            "=> Version.item<R,A,B>(p)", "=> leaf<A,B>() +% Version.item<R,A,B>(p)")
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 16
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        verify(after)
        assert invoke(client, "run", "--entry", "main")["result"] == 9
        verify(after.replace("leaf<U,K>()", f"leaf<{different}>()"), "quote.requires now needs")
        invoke(client, error="no implementation for")

    # A=B follows only from selecting this family. Either caller spelling
    # already establishes pick<T>, but neither establishes pick<K>.
    for name, roles in (("A", "T,word"), ("B", "word,T")):
        aliases = covered.replace("quote<R,A>", "quote<R,A,B>").replace(
            "pick<A>() +% Version.item<R,A,word>", f"pick<{name}>() +% Version.item<R,A,B>").replace(
            "p:&Cell<U,K>):word => 7", "p:&Cell<U,K>):word => pick<U>()")
        (client / "lib.vive").write_text(cell.replace("Cell(n)", "Cell(n,true)").replace(
            "quote(&x)", "quote<Cell<word,bool>,word,word>(&x)"))
        before = aliases.replace("Version<T,u8>", f"Version<{roles}>")
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 18
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        after = aliases.replace("Version<T,u8>", "Version<T,T>")
        verify(after)
        assert invoke(client, "run", "--entry", "main")["result"] == 18
        verify(after.replace("pick<U>()", "pick<K>()"), "quote.requires now needs")
        invoke(client, error="no implementation for")
        # The approval, not the continued presence of the direct call,
        # must retain the equality. Pin before adding the inner call.
        initial = after.replace("p:&Cell<U,K>):word => pick<U>()", "p:&Cell<U,K>):word => 7")
        (provider / "lib.vive").write_text(initial)
        assert invoke(client, "run", "--entry", "main")["result"] == 16
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(initial)
        moved = after.replace(f"pick<{name}>() +% ", "")
        verify(moved)
        assert invoke(client, "run", "--entry", "main")["result"] == 9
        verify(moved.replace("pick<U>()", "pick<K>()"), "quote.requires now needs")
        invoke(client, error="no implementation for")

    # A mixed duty cannot be omitted: K is open. The known first
    # argument has two equivalent names under both implementations.
    mixed = pair.replace("pick<U>", "pick<X,Y>").replace("pick<T>()", "pick<T,bool>()").replace(
        "p:&Cell<U,K>):word => 7", "p:&Cell<U,K>):word => pick<U,K>()").replace(
        "quote<R>", "quote<R,A>").replace("item<R,word,u8>", "item<R,word,A>")
    mixed += "bind pick<word,bool> fixed\n"
    (client / "lib.vive").write_text(cell.replace("Cell(n)", "Cell(n,true)").replace(
        "quote(&x)", "quote<Cell<word,bool>,word>(&x)"))
    for old, new in (("T,word", "T,T"), ("T,T", "T,word")):
        before = mixed.replace("Version<T,u8>", f"Version<{old}>")
        after = mixed.replace("Version<T,u8>", f"Version<{new}>")
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 9
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        verify(after)
        assert invoke(client, "run", "--entry", "main")["result"] == 9
        verify(after.replace("pick<U,K>()", "pick<K,U>()"), "quote.requires now needs")
        invoke(client, error="no implementation for")

    # A and B agree through two occurrences of C and the family-only K.
    mediated = """pub record Cell<T,K> payload:T tag:K derive copy forget
interface Version<Rows,Tag,Key,Last>
  fn item(self:&Self):word
method pick<X>(out?:word) ok = out err =
fn fixed():word => 9
bind pick<word> fixed
fn version<U,K>(p:&Cell<U,K>):word => 7
impl<T,K> Version<T,K[2],T[2],K> for Cell<T,K>
  item = version
pub fn quote<R,A,B,C>(p:&R):word => pick<B>() +% Version.item<R,A,C,C,B>(p)
"""
    (client / "lib.vive").write_text(cell.replace("Cell(n)", "Cell(n,n)").replace(
        "quote(&x)", "quote<Cell<word,word>,word,word,word[2]>(&x)"))
    (provider / "lib.vive").write_text(mediated)
    assert invoke(client, "run", "--entry", "main")["result"] == 16
    pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
    verify(mediated)
    verify(mediated.replace("=> 7", "=> pick<U>()"))
    assert invoke(client, "run", "--entry", "main")["result"] == 18
    verify(mediated.replace("=> 7", "=> pick<U[2]>()"), "quote.requires now needs")
    invoke(client, error="no implementation for")

    # Fixing A while leaving B variable cannot rename the caller's
    # original pair. A different argument in the second slot still fails.
    tri = """pub record Cell<T,V,K> payload:T other:V tag:K derive copy forget
interface Version<Rows,Tag,Key>
  fn item(self:&Self):word
method pick<X,Y>(out?:word) ok = out err =
fn fixed():word => 9
bind pick<word,bool> fixed
fn version<U,V,K>(p:&Cell<U,V,K>):word => pick<U,V>()
impl<T,V,K> Version<T,V,T> for Cell<T,V,K>
  item = version
pub fn quote<R,A,B>(p:&R):word => pick<A,B>() +% Version.item<R,A,B,A>(p)
"""
    tri_client = cell.replace("Cell(n)", "Cell(n,true,n)").replace(
        "quote(&x)", "quote<Cell<word,bool,word>,word,bool>(&x)")
    (client / "lib.vive").write_text(tri_client)
    (provider / "lib.vive").write_text(tri)
    assert invoke(client, "run", "--entry", "main")["result"] == 18
    pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
    verify(tri)
    fixed = tri.replace("Version<T,V,T>", "Version<T,V,word>")
    verify(fixed)
    assert invoke(client, "run", "--entry", "main")["result"] == 18
    verify(fixed.replace("pick<U,V>()", "pick<U,K>()"), "quote.requires now needs")
    invoke(client, error="no implementation for")

    # No argument names T directly: matching the repeated A establishes
    # T=V[2] through the family, and only the last argument supplies V=B.
    for constructor, receiver, value in (
            ("Box<X>", "Cell<word[2],word,bool>", "Cell([n,n],n,true)"),
            ("Cell<X,bool>", "Cell<word[2],word>", "Cell([n,n],n)")):
        base = tri.replace("pick<X,Y>", "pick<X>").replace("pick<word,bool>", "pick<word[2]>").replace(
            "pick<U,V>()", "7").replace("pick<A,B>() +% Version.item<R,A,B,A>",
                                       "pick<B[2]>() +% Version.item<R,A,A,B>")
        client_source = cell
        if constructor == "Box<X>":
            base = "pub record Box<X> content:X derive copy forget\n" + base
            client_source = cell.replace("(Cell, quote)", "(Box, Cell, quote)")
        else:
            base = base.replace(",K>", ">").replace(" tag:K", "")
        arg = constructor.replace("X", "word[2]")
        (client / "lib.vive").write_text(client_source.replace("Cell(n)", value).replace(
            "quote(&x)", f"quote<{receiver},{arg},word>(&x)"))
        for x, y in (("T", "V[2]"), ("V[2]", "T")):
            first, second = (constructor.replace("X", t) for t in (x, y))
            before = base.replace("Version<T,V,T>", f"Version<{first},{second},V>")
            (provider / "lib.vive").write_text(before)
            assert invoke(client, "run", "--entry", "main")["result"] == 16
            pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
            verify(before)
            after = before.replace("=> 7", "=> pick<U>()")
            verify(after)
            assert invoke(client, "run", "--entry", "main")["result"] == 18
            moved = after.replace("pick<B[2]>() +% ", "")
            verify(moved)
            assert invoke(client, "run", "--entry", "main")["result"] == 9
            verify(moved.replace("pick<U>()", "pick<V>()"), "quote.requires now needs")
            invoke(client, error="no implementation for")

    # The receiver is a private parameter of version. Entering via
    # fixes every occurrence to Gate, including a nested operand.
    nominal = """pub record Gate value:word derive copy forget
pub record Cell<T,K> value:T tag:K derive copy forget
interface Version<Rows>
  fn item(self:&Self):word
method route<P,T,U>(out?:word) ok = out err =
method pick<X,Y>(out?:word) ok = out err =
fn fixed():word => 9
bind pick<Gate,word> fixed
fn via<X,Y>():word => 7
bind route<Gate,_,_> via
fn version<U,K>(p:&Cell<U,K>):word => route<K,K,U>()
impl<T,K> Version<T> for Cell<T,K>
  item = version
pub fn quote<R,A>(p:&R):word => pick<Gate,A>() +% Version.item<R,A>(p)
"""
    (client / "lib.vive").write_text(cell.replace("(Cell, quote)", "(Gate, Cell, quote)").replace(
        "Cell(n)", "Cell(n,Gate(n))").replace("quote(&x)", "quote<Cell<word,Gate>,word>(&x)"))
    for suffix in ("", "[2]"):
        before = nominal.replace("pick<Gate,", f"pick<Gate{suffix},").replace(
            "route<K,K,U>", f"route<K,K{suffix},U>")
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 16
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        after = before.replace("=> 7", "=> pick<X,Y>()")
        verify(after)
        assert invoke(client, "run", "--entry", "main")["result"] == 18
        moved = after.replace(f"pick<Gate{suffix},A>() +% ", "")
        verify(moved)
        assert invoke(client, "run", "--entry", "main")["result"] == 9
        verify(moved.replace("pick<X,Y>()", "pick<Y,X>()"), "quote.requires now needs")
        invoke(client, error="no implementation for")

    # B names the entire K[2], not K. Only the subsequent nominal
    # registration establishes K=Gate, including when B is no longer
    # written in the second call.
    before = nominal.replace("Version<Rows>", "Version<Rows,Tag>").replace(
        "Version<T> for", "Version<T,K[2]> for").replace("route<K,K,U>", "route<K,K[2],U>").replace(
        "pick<Gate,word>", "pick<Gate[2],word>").replace("quote<R,A>", "quote<R,A,B>").replace(
        "pick<Gate,A>() +% Version.item<R,A>", "pick<B,A>() +% Version.item<R,A,B>")
    (client / "lib.vive").write_text((client / "lib.vive").read_text().replace(
        "quote<Cell<word,Gate>,word>", "quote<Cell<word,Gate>,word,Gate[2]>"))
    (provider / "lib.vive").write_text(before)
    assert invoke(client, "run", "--entry", "main")["result"] == 16
    pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
    verify(before)
    moved = before.replace("pick<B,A>() +% ", "").replace("=> 7", "=> pick<X,Y>()")
    verify(moved)
    assert invoke(client, "run", "--entry", "main")["result"] == 9
    verify(moved.replace("pick<X,Y>()", "pick<Y,X>()"), "quote.requires now needs")
    invoke(client, error="no implementation for")

    # A names U[2] even when the current worker makes the pick
    # directly. A default condition must see that same equation.
    terminal = """pub record Cell<T> payload:T derive copy forget
interface Version<Rows,Tag>
  fn item(self:&Self):word
method pick<X>(out?:word) ok = out err =
fn fixed():word => 9
bind pick<word[2]> fixed
fn leaf<X>():word => pick<X>()
bind leaf<bool> fixed
fn version<U>(p:&Cell<U>):word => 7
impl<T> Version<T[2],T[2]> for Cell<T>
  item = version
pub fn quote<R,A,B>(p:&R):word => pick<A>() +% Version.item<R,A,B>(p)
"""
    (client / "lib.vive").write_text(cell.replace("quote(&x)", "quote<Cell<word>,word[2],word[2]>(&x)"))
    for target, name in (("pick", "A"), ("leaf", "B")):
        original_call = f"{target}<{name}>() +% "
        before = terminal.replace("pick<A>() +% ", original_call)
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 16
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        moved = before.replace(original_call, "").replace("=> 7", f"=> {target}<U[2]>()")
        verify(moved)
        assert invoke(client, "run", "--entry", "main")["result"] == 9
        for wrong in ("U", "U[2][2]"):
            verify(moved.replace(f"{target}<U[2]>", f"{target}<{wrong}>"), "quote.requires now needs")
            invoke(client, error="no implementation for")

    # A non-method helper receives U[2] as its entire parameter.
    # fee already requires the recursive walk in the original pin.
    before = terminal.replace("fn version<U>(p:&Cell<U>):word => 7", """method fee<X>(out?:word) ok = out err =
fn seven():word => 7
bind fee<word[2]> seven
fn walk<X>(n:word):word
  if n == 0 return fee<X>()
  return walk<X>(n - 1)
fn version<U>(p:&Cell<U>):word => walk<U[2]>(1)""")
    (provider / "lib.vive").write_text(before)
    assert invoke(client, "run", "--entry", "main")["result"] == 16
    pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
    verify(before)
    added = before.replace("return fee<X>()", "return fee<X>() +% pick<X>()")
    verify(added)
    assert invoke(client, "run", "--entry", "main")["result"] == 25
    moved = added.replace("pick<A>() +% ", "")
    verify(moved)
    assert invoke(client, "run", "--entry", "main")["result"] == 16
    verify(moved.replace("pick<X>()", "pick<X[2]>()"), "quote.requires now needs")
    invoke(client, error="no implementation for")

    # One call sees a hidden U, the other supplies its caller name.
    # Both agree on the whole operand, regardless of visit order.
    (client / "lib.vive").write_text(cell.replace("quote(&x)", "quote<Cell<word>,word[2],word[2],word>(&x)"))
    shared = terminal.replace("quote<R,A,B>", "quote<R,A,B,C>")
    first, second = "Version.item<R,A,B>(p)", "Version.item<R,A,C[2]>(p)"
    for calls in (f"{first} +% {second}", f"{second} +% {first}"):
        before = shared.replace(first, calls)
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 23
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        moved = before.replace("pick<A>() +% ", "").replace("=> 7", "=> pick<U[2]>()")
        verify(moved)
        assert invoke(client, "run", "--entry", "main")["result"] == 18
        verify(moved.replace("pick<U[2]>()", "pick<U>()"), "quote.requires now needs")
        invoke(client, error="no implementation for")

    # K is hidden on the first visit but fixed on the second. The
    # private number assigned to U changes; the equation U[2]=A does not.
    before = terminal.split("pub fn quote")[0].replace("Cell<T> payload:T", "Cell<K,T> tag:K payload:T").replace(
        "version<U>(p:&Cell<U>)", "version<K,U>(p:&Cell<K,U>)").replace(
        "impl<T> Version<T[2],T[2]> for Cell<T>", "impl<K,T> Version<K[2],T[2]> for Cell<K,T>") + (
        "pub fn quote<R,S,A,B>(p:&R,q:&S):word => leaf<A>() +% Version.item<R,B,A>(p) +% Version.item<S,word[2],A>(q)\n")
    (client / "lib.vive").write_text(original.replace("return quote(&n)", """using x := Cell(true,n)
  using y := Cell(n,n)
  return quote<Cell<bool,word>,Cell<word,word>,word[2],bool[2]>(&x,&y)"""))
    (provider / "lib.vive").write_text(before)
    assert invoke(client, "run", "--entry", "main")["result"] == 23
    pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
    verify(before)
    moved = before.replace("leaf<A>() +% ", "").replace("=> 7", "=> leaf<U[2]>()")
    verify(moved)
    assert invoke(client, "run", "--entry", "main")["result"] == 18
    verify(moved.replace("leaf<U[2]>()", "leaf<K[2]>()"), "quote.requires now needs")
    invoke(client, error="no implementation for")

    # A second family first sees one private slot and then the public
    # operand. The repeated X of Detail fixes both to A, in either order.
    nested = """pub record Box<X> value:X derive copy forget
pub record Cell<T,K,P> value:T tag:K other:P derive copy forget
interface Version<Rows>
  fn item(self:&Self):word
interface Detail<Rows,Tag>
  fn item(self:&Self):word
method pick<X>(out?:word) ok = out err =
fn fixed():word => 9
bind pick<word> fixed
fn detail<X>(p:&Box<X>):word => 7
impl<X> Detail<X,X> for Box<X>
  item = detail
fn version<U,K,P>(p:&Cell<U,K,P>):word => Detail.item<P,K,U>(&p.other)
impl<T,K,P> Version<T> for Cell<T,K,P>
  item = version
pub fn quote<R,A>(p:&R):word => pick<A>() +% Version.item<R,A>(p)
"""
    (client / "lib.vive").write_text(cell.replace("(Cell, quote)", "(Box, Cell, quote)").replace(
        "Cell(n)", "Cell(n,n,Box(n))").replace("quote(&x)", "quote<Cell<word,word,Box<word>>,word>(&x)"))
    for before in (nested, nested.replace("item<P,K,U>", "item<P,U,K>")):
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 16
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        after = before.replace("=> 7", "=> pick<X>()")
        verify(after)
        assert invoke(client, "run", "--entry", "main")["result"] == 18
        moved = after.replace("pick<A>() +% ", "")
        verify(moved)
        assert invoke(client, "run", "--entry", "main")["result"] == 9
        verify(moved.replace("pick<X>()", "pick<X[2]>()"), "quote.requires now needs")
        invoke(client, error="no implementation for")

    # B is the entire Box. A and C remain public operands when B,
    # rather than Box<A,C>, appears first in the written application.
    fields = """pub record Box<X,Y> value:X tag:Y derive copy forget
pub record Cell<K> other:K derive copy forget
interface Version<First,Second>
  fn item(self:&Self):word
interface Detail<Rows>
  fn item(self:&Self):word
method pick<X,Y>(out?:word) ok = out err =
fn fixed():word => 9
bind pick<word,bool> fixed
fn detail<X,Y>(p:&Box<X,Y>):word => 7
impl<X,Y> Detail<X> for Box<X,Y>
  item = detail
fn version<K>(p:&Cell<K>):word => Detail.item<K,word>(&p.other)
impl<K> Version<K,K> for Cell<K>
  item = version
pub fn quote<R,A,B,C>(p:&R):word => pick<A,C>() +% Version.item<R,B,Box<A,C>>(p)
"""
    (client / "lib.vive").write_text(cell.replace("(Cell, quote)", "(Box, Cell, quote)").replace(
        "Cell(n)", "Cell(Box(n,true))").replace("quote(&x)",
        "quote<Cell<Box<word,bool>>,word,Box<word,bool>,bool>(&x)"))
    for before in (fields, fields.replace("item<R,B,Box<A,C>>", "item<R,Box<A,C>,B>")):
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 16
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        moved = before.replace("pick<A,C>() +% ", "").replace("=> 7", "=> pick<X,Y>()")
        verify(moved)
        assert invoke(client, "run", "--entry", "main")["result"] == 9
        verify(moved.replace("pick<X,Y>()", "pick<Y,X>()"), "quote.requires now needs")
        invoke(client, error="no implementation for")

    # No selection ever fixes U here. The entire X=U[2] nevertheless
    # has a caller spelling A. A second array layer is a different key.
    before = nested.replace("Version<T> for", "Version<T[2]> for").replace(
        "Detail<X,X>", "Detail<X,word>").replace("item<P,K,U>", "item<P,U[2],K>").replace(
        "bind pick<word> fixed", "bind pick<word[2]> fixed")
    (client / "lib.vive").write_text(cell.replace("(Cell, quote)", "(Box, Cell, quote)").replace(
        "Cell(n)", "Cell(n,n,Box([n,n]))").replace("quote(&x)", "quote<Cell<word,word,Box<word[2]>>,word[2]>(&x)"))
    (provider / "lib.vive").write_text(before)
    assert invoke(client, "run", "--entry", "main")["result"] == 16
    pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
    verify(before)
    moved = before.replace("pick<A>() +% ", "").replace("=> 7", "=> pick<X>()")
    verify(moved)
    assert invoke(client, "run", "--entry", "main")["result"] == 9
    verify(moved.replace("pick<X>()", "pick<X[2]>()"), "quote.requires now needs")
    invoke(client, error="no implementation for")

    # Neither hidden field has a caller name. Repeated A makes T=K
    # (or T=K[2]); the second selection then fixes K=word. Independent
    # arguments must not acquire that equation just by sharing a shape.
    for suffix, value, other in (("", "n", "b"), ("[2]", "[n,n]", "[b,b]")):
        hidden = nested.replace("interface Version<Rows>", "interface Version<Rows,Tag>").replace(
            "Detail<X,X>", "Detail<X,word>").replace("item<P,K,U>", "item<P,U,K>").replace(
            "Version<T> for", f"Version<Box<T>,Box<K{suffix}>> for").replace(
            "bind pick<word>", f"bind pick<word{suffix}>").replace(
            "pick<A>() +% Version.item<R,A>", "Version.item<R,A,A>")
        for equal in (True, False):
            first, item = ("word", value) if equal else ("u8", other)
            ty = first + suffix
            args = f"Cell<{ty},word,Box<{ty}>>,Box<{ty}>"
            before = hidden
            if not equal:
                before = hidden.replace("quote<R,A>", "quote<R,A,B>").replace("item<R,A,A>", "item<R,A,B>")
                args += f",Box<word{suffix}>"
            concrete = cell.replace("(Cell, quote)", "(Box, Cell, quote)").replace(
                "Cell(n)", f"Cell({item},n,Box({item}))").replace("quote(&x)", f"quote<{args}>(&x)")
            if not equal:
                concrete = concrete.replace("using x", "b:u8 := 1\n  using x")
            (client / "lib.vive").write_text(concrete)
            (provider / "lib.vive").write_text(before)
            assert invoke(client, "run", "--entry", "main")["result"] == 7
            pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
            verify(before)
            after = before.replace("=> 7", "=> pick<X>()")
            verify(after, None if equal else "quote.requires now needs")
            if equal:
                assert invoke(client, "run", "--entry", "main")["result"] == 9
                verify(after.replace(f"bind pick<word{suffix}> fixed\n", ""), "quote.requires now needs")
            invoke(client, error="no implementation for")

    # The fixed operand is written only on the implementation. It is
    # still the first operand of every call that selects version.
    (client / "lib.vive").write_text(tri_client)
    literal = fixed.replace("pick<A,B>()", "pick<word,B>()")
    initial = literal.replace("pick<U,V>()", "7")
    (provider / "lib.vive").write_text(initial)
    assert invoke(client, "run", "--entry", "main")["result"] == 16
    pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
    verify(initial)
    verify(literal)
    assert invoke(client, "run", "--entry", "main")["result"] == 18
    verify(literal.replace("pick<U,V>()", "pick<U,K>()"), "quote.requires now needs")
    invoke(client, error="no implementation for")

    # Opposite introductions of A=B on two paths are the same evidence.
    two = mediated.replace("pick<X>", "pick<X,Y>").replace(
        "pick<word>", "pick<word,bool>").replace("Version<T,K[2],T[2],K>", "Version<word,word,T,K>")
    two = two.split("pub fn quote")[0] + "pub fn quote<R,A,B,C>(p:&R):word => pick<B,C>() +% "
    (client / "lib.vive").write_text(cell.replace("Cell(n)", "Cell(n,true)").replace(
        "quote(&x)", "quote<Cell<word,bool>,word,word,bool>(&x)"))
    for left, right in (("A,B", "B,A"), ("B,A", "A,B")):
        initial = two + f"Version.item<R,{left},A,C>(p) +% Version.item<R,{right},A,C>(p)\n"
        (provider / "lib.vive").write_text(initial)
        assert invoke(client, "run", "--entry", "main")["result"] == 23
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(initial)
        verify(initial.replace("=> 7", "=> pick<U,K>()"))
        assert invoke(client, "run", "--entry", "main")["result"] == 27
        verify(initial.replace("=> 7", "=> pick<K,U>()"), "quote.requires now needs")
        invoke(client, error="no implementation for")

    # A=B is established below the outer type used as the worker's
    # first operand. The removed caller names the same shape using B.
    for shape, value, other in (("X[2]", "[n,n]", "U[2]"),
                                ("Cell<X,X,bool>", "Cell(n,n,true)", "V")):
        first = shape.replace("X", "A")
        second = shape.replace("X", "B")
        exact = shape.replace("X", "word")
        inside = tri.replace("pick<X,Y>", "pick<X>").replace("pick<word,bool>", f"pick<{exact}>").replace(
            "pick<U,V>()", "7").replace("Version<T,V,T>", "Version<T,V,V>").replace(
            "pick<A,B>() +% Version.item<R,A,B,A>", f"pick<{second}>() +% Version.item<R,{first},A,B>")
        (client / "lib.vive").write_text(cell.replace("Cell(n)", f"Cell({value},n,true)").replace(
            "quote(&x)", f"quote<Cell<{exact},word,bool>,word,word>(&x)"))
        (provider / "lib.vive").write_text(inside)
        assert invoke(client, "run", "--entry", "main")["result"] == 16
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(inside)
        verify(inside.replace("=> 7", "=> pick<U>()"))
        assert invoke(client, "run", "--entry", "main")["result"] == 18
        moved = inside.replace(f"pick<{second}>() +% ", "")
        verify(moved.replace("=> 7", "=> pick<U>()"))
        assert invoke(client, "run", "--entry", "main")["result"] == 9
        verify(moved.replace("=> 7", f"=> pick<{other}>()"), "quote.requires now needs")
        invoke(client, error="no implementation for")

    def removal(arguments, payload, instance):
        base = tri.split("pub fn quote")[0].replace("pick<X,Y>", "pick<X>").replace(
            "pick<word,bool>", f"pick<{instance}>").replace("pick<U,V>()", "pick<U>()").replace(
            "Version<T,V,T>", "Version<T,V,V>")
        base += "pub fn quote<R,A,B,C>(p:&R):word => "
        calls = [f"Version.item<R,{args}>(p)" for args in arguments]
        (client / "lib.vive").write_text(cell.replace("Cell(n)", f"Cell({payload},n,true)").replace(
            "quote(&x)", f"quote<Cell<{instance},word,bool>,word,word,word>(&x)"))
        before = base + " +% ".join(calls) + "\n"
        (provider / "lib.vive").write_text(before)
        assert invoke(client, "run", "--entry", "main")["result"] == 9 * len(calls)
        pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
        verify(before)
        for index in range(len(calls)):
            after = base + " +% ".join(calls[:index] + calls[index+1:]) + "\n"
            verify(after)
            assert invoke(client, "run", "--entry", "main")["result"] == 9 * (len(calls) - 1)
            verify(after.replace("pick<U>()", "pick<K>()"), "quote.requires now needs")
            invoke(client, error="no implementation for")

    # Both positions can be written A or B. Which mixed term is present
    # in the approval must not depend on which route is removed first.
    removal(["Cell<A,B,bool>,A,B", "Cell<B,A,bool>,A,B"], "Cell(n,n,true)",
            "Cell<word,word,bool>")
    removal(["Cell<A,A,B>,A,B", "Cell<B,A,A>,A,B"], "Cell(n,n,n)",
            "Cell<word,word,word>")

    # The first two paths imply A=B, the last merely supplies B.
    # Both the merged worker and every two-path subset still admit B.
    removal(["B,A,B", "A,A,B", "B,A,A"], "n", "word")
    removal(["B,A,A", "A,A,B", "B,A,B"], "n", "word")
    # The common tuple is not spelled by either of the first two
    # routes. Find it by applying A=B and C=B at the matching fields.
    removal(["Cell<A,A,bool>,A,B", "Cell<C,C,bool>,C,B", "Cell<B,B,bool>,B,B"],
            "Cell(n,n,true)", "Cell<word,word,bool>")

    # A substitution can expose another equality inside the inserted
    # constructor. It must survive when the direct spelling disappears.
    def chained(pattern, indirect, direct, bound, receiver, value):
        traits = "Rows,Tag,Key,Last" + (",Final" if pattern.count(",") == 4 else "")
        base = tri.split("pub fn quote")[0].replace("interface Version<Rows,Tag,Key>",
            f"interface Version<{traits}>").replace("pick<X,Y>", "pick<X>").replace(
            "pick<word,bool>", f"pick<{bound}>").replace("pick<U,V>()", "pick<U>()").replace(
            "Version<T,V,T>", f"Version<{pattern}>")
        base = "pub record Box<X> content:X derive copy forget\n" + base
        base += "pub fn quote<R,A,B,C>(p:&R):word => "
        (client / "lib.vive").write_text(cell.replace("(Cell, quote)", "(Box, Cell, quote)").replace(
            "Cell(n)", value).replace("quote(&x)", f"quote<{receiver},word[2],word,word>(&x)"))
        first = f"Version.item<R,{indirect}>(p)"
        second = f"Version.item<R,{direct}>(p)"
        for left, right in ((first, second), (second, first)):
            before = base + left + " +% " + right + "\n"
            (provider / "lib.vive").write_text(before)
            assert invoke(client, "run", "--entry", "main")["result"] == 18
            pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
            verify(before)
            for retained in (first, second):
                after = base + retained + "\n"
                verify(after)
                assert invoke(client, "run", "--entry", "main")["result"] == 9
                verify(after.replace("pick<U>()", "pick<K>()"), "quote.requires now needs")
                invoke(client, error="no implementation for")

    chained("T,V[2],V,V", "Cell<A,bool,bool>,A,B,C", "Cell<C[2],bool,bool>,C[2],C,C",
            "Cell<word[2],bool,bool>", "Cell<Cell<word[2],bool,bool>,word,bool>",
            "Cell(Cell([n,n],true,true),n,true)")
    chained("T,V,V,K,K", "Box<A>,A,C[2],C,B", "Box<B[2]>,A,A,C,C",
            "Box<word[2]>", "Cell<Box<word[2]>,word[2],word>", "Cell(Box([n,n]),[n,n],n)")

    # Two different names both resolve to C[2], which neither route
    # spells as a single term. A saved pick<C[2]> covers either path.
    for shape, value in (("X[2]", "[n,n]"), ("Cell<X,X,bool>", "Cell(n,n,true)")):
        bound = shape.replace("X", "word")
        definitions = tri.split("pub fn quote")[0].replace("interface Version<Rows,Tag,Key>",
            "interface Version<Rows,Tag,Key,Last>").replace("pick<X,Y>", "pick<X>").replace(
            "pick<word,bool>", f"pick<{bound}>").replace(
            "Version<T,V,T>", f"Version<T,{shape.replace('X', 'V')},V,V>")
        base = definitions.replace("pick<U,V>()", "7")
        base += f"pub fn quote<R,A,B,C,D,E>(p:&R):word => pick<{shape.replace('X', 'C')}>() +% "
        (client / "lib.vive").write_text(cell.replace("Cell(n)", f"Cell({value},n,true)").replace(
            "quote(&x)", f"quote<Cell<{bound},word,bool>,{bound},word,word,{bound},word>(&x)"))
        for x, y in (("A,A,B,C", "D,D,E,C"), ("D,D,E,C", "A,A,B,C")):
            before = base + f"Version.item<R,{x}>(p) +% Version.item<R,{y}>(p)\n"
            (provider / "lib.vive").write_text(before)
            assert invoke(client, "run", "--entry", "main")["result"] == 23
            pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
            verify(before)
            verify(before.replace("=> 7", "=> pick<U>()"))
            assert invoke(client, "run", "--entry", "main")["result"] == 27
            verify(before.replace("=> 7", "=> pick<V>()"), "quote.requires now needs")
            invoke(client, error="no implementation for")

        # Keep only the A routes. Both still imply the common shape
        # through different equalities (B=C on one and F=C on the other).
        body = definitions.replace("pick<U,V>()", "pick<U>()") + "pub fn quote<R,A,B,C,D,E,F>(p:&R):word => "
        (client / "lib.vive").write_text(cell.replace("Cell(n)", f"Cell({value},n,true)").replace(
            "quote(&x)", f"quote<Cell<{bound},word,bool>,{bound},word,word,{bound},word,word>(&x)"))
        a, d, f = (f"Version.item<R,{args}>(p)" for args in ("A,A,B,C", "D,D,E,C", "A,A,F,C"))
        for calls in ((a, d, f), (f, d, a), (d, a, f)):
            before = body + " +% ".join(calls) + "\n"
            (provider / "lib.vive").write_text(before)
            assert invoke(client, "run", "--entry", "main")["result"] == 27
            pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
            verify(before)
            after = body + f"{a} +% {f}\n"
            verify(after)
            assert invoke(client, "run", "--entry", "main")["result"] == 18
            verify(after.replace("pick<U>()", "pick<V>()"), "quote.requires now needs")
            invoke(client, error="no implementation for")

    # T is a constructor containing P. Either associated position can
    # fix P later. Neither position fixes the unrelated receiver tag.
    for shape, value, argument, target in [
            ("P[2]", "[n,n]", "word", "pick"),
            ("Box<P>", "Box(n)", "word", "leaf"),
            ("Cell<P,bool>", "Cell(b,true)", "u8", "leaf")]:
        exact = shape.replace("P", argument)
        body = ("pub record Box<T> payload:T derive copy forget\n" + pair).replace(
            "quote<R>", "quote<R,P>").replace("p:&Cell<U,K>):word => 7", f"p:&Cell<U,K>):word => {target}<U>()")
        body += f"bind {target}<{exact}> fixed\n"
        concrete = original.replace("(Cell, quote)", "(Box, Cell, quote)").replace(
            "return quote(&n)", f"b:u8 := 1\n  using x := Cell({value},true)\n"
                                f"  return quote<Cell<{exact},bool>,{argument}>(&x)")
        (client / "lib.vive").write_text(concrete)
        for first, second in ((shape, exact), (exact, shape)):
            variant = body.replace("item<R,word,u8>", f"item<R,{first},{second}>")
            before = variant.replace("Version<T,u8>", f"Version<{exact},T>" if first == shape else f"Version<T,{exact}>")
            (provider / "lib.vive").write_text(before)
            assert invoke(client, "run", "--entry", "main")["result"] == 9
            pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
            verify(before)
            after = variant.replace("Version<T,u8>", "Version<T,T>")
            verify(after)
            assert invoke(client, "run", "--entry", "main")["result"] == 9
            verify(after.replace(f"{target}<U>()", f"{target}<K>()"), "quote.requires now needs")
            invoke(client, error="no implementation for")

            # An existing open K duty must not inherit a guard for U.
            # Neither the duty nor its own default conditions use U.
            def sibling(text):
                return text.replace(f"{target}<U>()", f"{target}<K>()").replace(
                    f"bind {target}<{exact}> fixed", f"bind {target}<bool> fixed")

            (provider / "lib.vive").write_text(sibling(before))
            assert invoke(client, "run", "--entry", "main")["result"] == 9
            pin({"requires": invoke(provider, "contract", "--entry", "quote")["quote"]["requires"]})
            verify(sibling(before))
            verify(sibling(after))
            assert invoke(client, "run", "--entry", "main")["result"] == 9
            verify(sibling(after).replace(f"{target}<K>()", f"{target}<U>()"), "quote.requires now needs")
            invoke(client, error="no implementation for")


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


def loan_clients(work, name, member, client, *dependencies, native=False):
    lib = package(work, name, "", *dependencies)
    app = package(work, "watcher", client, name)
    packed = package(work, "reader", client)
    with (packed / "vive.toml").open("a") as f:
        f.write(f'{name}={{artifact="../{name}.vpkg"}}\n')
        if native:
            f.write(f'[native]\ntrust=["{name}@1/lib.vive"]\n')

    def verify(body, error=None):
        (lib / "lib.vive").write_text(body)
        invoke(app, error=error)
        invoke(lib, "pack", "-o", work / f"{name}.vpkg")
        invoke(packed, cache="packed-cache", error=error)

    # Apply the same promise to the source and packed re-exports.
    manifests = {pkg: (pkg / "vive.toml").read_text() for pkg in (app, packed)}

    def pin(promise, source=f"pub import {name} ({member})\n"):
        for pkg, manifest in manifests.items():
            (pkg / "lib.vive").write_text(source)
            (pkg / "vive.toml").write_text(manifest.replace("[package]", '[package]\ncontract="api.json"'))
            (pkg / "api.json").write_text(json.dumps({member: promise}))

    return verify, pin


def private_provider_layout(work):
    source = """record Charge repr C tax:u8 derive copy forget
record Hidden repr C amount:word fee:Charge derive copy forget
record Scale derive copy forget
method weigh<S,T>(read q:&S read item:T out?:word) ok = out err =
fn fixed<U>(q:&Scale, item:U):word => 42
bind weigh<Scale,_> fixed
extern c noescape fn fetch<U>(q:&Scale) -> value:word = read_quote via weigh<Scale,U>
pub fn price():word
  q := Scale()
  return fetch<Hidden>(&q)
"""
    verify, pin = loan_clients(work, "rates", "price", "pub import rates (price)\n", native=True)
    with (work / "rates" / "vive.toml").open("a") as manifest:
        manifest.write('[native]\ntrust=["rates@1/lib.vive"]\n')
    verify(source)
    providers = invoke(work / "watcher", "contract", "--entry", "price")["price"]["providers"]
    pin({"providers": providers})
    verify(source.replace("Hidden", "Internal").replace("tax", "cost"))
    verify(source.replace("tax:u8", "tax:u32"), error="price.providers ")

    # A public result exposes the callback operand even when the query
    # selects only price. The same grant must work through both re-exports.
    visible = source + "pub fn sample():Hidden => Hidden(1,Charge(2))\n"
    rates = work / "rates"
    (rates / "lib.vive").write_text(visible)
    full = invoke(rates, "contract")["price"]
    assert invoke(rates, "contract", "--entry", "price")["price"] == full
    pin(invoke(work / "watcher", "contract", "--entry", "price")["price"])
    verify(visible)

    # The caller sees Hidden as a type argument even though the record stores only a word.
    phantom = source + "record Label<T> value:word derive copy forget\npub fn sample(n:Label<Hidden>):word => n.value\n"
    (rates / "lib.vive").write_text(phantom)
    assert invoke(rates, "contract", "--entry", "price")["price"] == full
    verify(phantom)
    verify(phantom.replace("Hidden", "Internal"), error="price.providers ")


def catalog_promises(work):
    source = """pub record Kind fee:word=17 derive copy forget
pub codes Kind columns weight:word
  First 3
  Second 5
pub table Kind
  columns limit:u16
  11
pub bytefields Header 4 tag:u8@0
pub bytefields Payload 4 stamp:u16be@1
pub fragment Send(place dst, syntax next)
  expand next(dst,Payload.stamp)
packed P key:u16le
pub type Words = bytes<P>
"""
    data = package(work, "book", source)
    bridge = package(work, "labels", "pub import book (Kind as Code, Header as Packet, Payload, Words, Send)\n", "book")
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
    body.write_text(source.replace("First 3", "First 9"))
    invoke(client, error="Code.codes changed")
    body.write_text(source.replace("pub table Kind", "table Kind"))
    assert invoke(client, "run", "--entry", "caller")["result"] == 24
    body.write_text(source.replace("fee:word=17", "fee:word=27"))
    invoke(client, error="Code.type changed")
    body.write_text(source.replace("First 3\n  Second 5", "Second 5\n  First 3"))
    invoke(client, error="Code.codes changed")
    body.write_text(source)
    assert invoke(client, "run", "--entry", "put", "--inputs", "hex:ffffff")["mutableBytes"] == [[255, 2, 1]]
    body.write_text(source.replace("u16be@1", "u16le@2"))
    invoke(client, error="Payload.type changed")
    body.write_text(source.replace("u8@0", "u8@1"))
    invoke(client, error="Packet.type changed")
    body.write_text(source.replace("u16le", "u16be"))
    invoke(client, error="Words.type changed")


def computed_columns(work):
    work = work / "computed-columns"
    work.mkdir()
    source = """pub codes Book columns low high:u8
  Rate 3 5
  Boost 5 3
  Spare 7 9
codes Hidden columns low high:u8
  Boost 3 5
pub codes Price = Fee3=31 Fee5=41 Spare=11
fragment Choose(place dst,syntax options)
  static for (enabled,rate,field) in options
    static if enabled != 0
      dst = word(Price::Fee{({rate}.{field} % 10)}) +% word(Price::Spare)
fragment Add(place dst,syntax rate,syntax label,syntax field,bonus:word=word(Price::Fee{({rate}::{label}.{field})}))
  dst = dst +% bonus
fragment Bonus(place dst,syntax options)
  static for (book,row,key,enabled) in options
    static if enabled != 0
      expand Add(dst,book,row,key)
pub fragment Quote(place dst,syntax boost,syntax pick)
  expand Choose(dst,[(0,Book::Spare,pick),(1,Book::Rate,pick)])
  expand Bonus(dst,[(Hidden,Boost,pick,0),(boost,Boost,pick,1)])
"""
    app = """pub import rates (Quote, Book, Price)
pub fn run() -> dst:word
  expand Quote(dst,Book,low)
"""
    body = package(work, "rates", source) / "lib.vive"
    client = package(work, "shop", app, "rates")
    call = ("run", "--entry", "run")
    assert invoke(client, *call)["result"] == 83
    grant = invoke(client, "contract")
    edits = [(source.replace("Rate 3 5", "Rate 5 3"), 93),
             (source.replace("Boost 5 3", "Boost 3 3"), 73),
             (source.replace("Rate 3 5", "Rate 13 5"), 83),
             (source.replace("Spare 7 9", "Spare 9 7"), 83)]
    for change, expected in edits:
        body.write_text(change)
        assert invoke(client, *call)["result"] == expected
    manifest = client / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    (client / "api.json").write_text(json.dumps(grant))
    for change, _ in edits:
        body.write_text(change)
        invoke(client, *call, error="Book.codes changed")
    body.write_text(source.replace("Boost 3 5", "Boost 5 3"))
    assert invoke(client, *call)["result"] == 83
    body.write_text(source.replace("Spare=11", "Spare=13"))
    invoke(client, *call, error="Price.codes changed")
    (client / "api.json").write_text(json.dumps(invoke(client, "contract")))
    assert invoke(client, *call)["result"] == 85


def folded_price_inputs(work):
    work = work / "folded-prices"
    work.mkdir()
    source = """pub fragment Quote(place dst,syntax book,syntax left,syntax right)
  expand Charge(dst,book,left,right)
fragment Charge(place dst,syntax book,syntax left,syntax right)
  dst = {(10 * book::Ticket.{left} + book::Ticket.{right})}
pub family Issue name book left right
  static charge := 10 * book::Ticket.{left} + book::Ticket.{right}
  pub fn {name}():word => word(charge)
"""
    provider = package(work, "rates", source)
    client = package(work, "shop", """pub import rates (Quote, Issue)
pub codes Price columns low:u8 high:u8
  Ticket 4 4
instantiate Issue ask Price low high
pub fn offered():word => ask()
pub fn total() -> amount:word
  expand Quote(amount,Price,low,high)
""", "rates")
    grant = invoke(client, "contract")
    manifest = client / "vive.toml"
    direct = manifest.read_text().replace("[package]", '[package]\ncontract="api.json"')
    packed = direct.replace('rates="../rates"', 'rates={artifact="../rates.vpkg"}')
    commute = source.replace("10 * book::Ticket.{left} + book::Ticket.{right}",
                             "book::Ticket.{right} + 10 * book::Ticket.{left}")
    switched = commute.replace("syntax left,syntax right", "syntax right,syntax left", 1).replace(
        "book left right", "book right left")
    for body in (commute, switched):
        (provider / "lib.vive").write_text(body)
        invoke(provider, "pack", "-o", work / "rates.vpkg")
        for config in (direct, packed):
            manifest.write_text(config)
            for entry, header in (("total", "Quote"), ("offered", "Issue")):
                (client / "api.json").write_text(json.dumps({header: grant[header]}))
                if body == switched:
                    invoke(client, "run", "--entry", entry, error=f"{header}.template changed")
                else:
                    assert invoke(client, "run", "--entry", entry)["result"] == 44


def table_promises(work):
    source = """pub static table Fields
  left 2, right 3
pub table Amounts
  columns rate:u16
  7
pub table Rows u8 offsets starts u16
  "AB"
  "C"
"""
    lib = package(work, "prices", source)
    facade = package(work, "stats", "pub import prices (Amounts as Totals, Rows, Fields as Weights)\n", "prices")
    offers = invoke(facade, "contract")
    archive = work / "stats.vpkg"
    invoke(facade, "pack", "-o", archive)
    for key in ["Totals::rate", "Rows", "Weights"]:
        assert invoke(archive, "contract", "--entry", key) == {key: offers[key]}
    (facade / "api.json").write_text(json.dumps(offers))
    manifest = facade / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = lib / "lib.vive"
    body.write_text(source.replace("rate:u16\n  7", "rate:u16 rebate:u8\n  0x7 1"))
    invoke(facade)
    for before, after, error in [("rate:u16", "rate:u32", "Totals::rate.table changed"),
                                 ("left 2, right 3", "left 2", "Weights.table changed"),
                                 ("left 2, right 3", "left 2 0, right 3 0", "Weights.table changed"),
                                 ("rate:u16\n  7", "rate:u16\n  9", "Totals::rate.table changed"),
                                 ('"AB"\n  "C"', '"A"\n  "BC"', "Rows.table changed"),
                                 ("starts u16", "starts u32", "Rows.table changed"),
                                 ("rate", "fee", "no public contract for Totals::rate")]:
        body.write_text(source.replace(before, after))
        invoke(facade, error=error)


def receiver_promises(work):
    source = """pub record Key<I> value:word derive copy forget
pub codes Fee = Active=1
fragment One place out
  out = Fee::Active
pub record Box n:word derive copy forget
pub fn Box_read(self:Box):Key<u8> => .(self.n + 1)
"""
    verify, pin = loan_clients(work, "sizes", "Box", "pub import sizes (Box)\n")
    verify(source)
    offer = invoke(work / "watcher", "contract", "--entry", "Box")["Box"]
    pin(offer)
    changed = source.replace("Key<u8>", "Key<u16>")
    verify(changed, "Box.methods.read.frame changed")
    verify(source.replace("pub fn", "fn"), "Box.methods.read is unknown")
    verify(source.replace("+ 1", "+% 1") + "pub fn Box_extra(self:Box):word => self.n\n")
    first = source.replace(" => .(self.n + 1)", "\n  let fee:word\n  expand One fee\n  return .(self.n + fee)")
    verify(first)
    pin({"type": offer["type"]})
    verify(changed)


def applied_workers(work):
    header = "pub record Key<I> value:word derive copy forget\ntype Small = Key<u8>\n"
    client = """import sizes as m
fn extent<I>(x:m.Key<I>,n:I):word => sizeof<I>()
pub fn main():word => extent(m.pick(),0)
"""
    verify, pin = loan_clients(work, "sizes", "pick", client)
    lib = work / "sizes"
    for result in ("Key<u8>", "Small", "word"):
        value = "1" if result == "word" else ".(1)"
        source = header + f"pub fn pick():{result} => {value}\n"
        (lib / "lib.vive").write_text(source)
        if result == "Key<u8>":
            assert invoke(work / "watcher", "run", "--entry", "main")["result"] == 1
        offer = invoke(lib, "contract", "--entry", "pick")["pick"]
        pin({"frame": offer["frame"]})
        if result == "Small":
            verify(source.replace("():Small", "():Key<u8>"))
        verify(source)
        changed = source.replace("():word => 1", "():Key<u8> => .(1)").replace("u8", "u16")
        verify(changed, "pick.frame changed")

    # Equal storage can still assign a public alias to different slots.
    pick = "pub type Row = u8[5]\npub fn pick(left:&Row, right:&u8[5]):word => 9\n"
    (lib / "lib.vive").write_text(pick)
    pin(invoke(lib, "contract", "--entry", "pick")["pick"])
    verify(pick.replace("pub fn", "type Relay = Row\npub fn").replace("&Row", "&Relay"))
    verify(pick.replace("left:&Row, right:&u8[5]", "left:&u8[5], right:&Row"), "pick.frame changed")

    # A shared declaration can get the applied alias from a different package.
    keys = package(work, "keys", "pub record Key<I> value:word derive copy forget\n")
    lib = package(work, "sizes", "implements pick() => .(1)\n", keys.name, module="api")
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

    # A dormant closed call still requires a read-only implementation.
    roles = """pub method keep<T>(x:word) ok = err =
proc pass(x:word) ok = err =
  return ok
end
proc put(x:word) ok = err =
  set x 23
  return ok
end
bind keep<word> pass
bind keep<u8> put
"""
    lib = package(work, "roles", roles)
    direct = package(work, "observer", """import roles (keep)
pub proc watch(read x:word) ok = err =
  return ok
unused:
  call keep<word> x ?
  return ok
end
""", "roles")
    invoke(direct)
    (lib / "lib.vive").write_text(roles.replace("word> pass", "word> put").replace("u8> put", "u8> pass"))
    invoke(direct, error="requires edit")


def partially_applied_binding(work):
    # The call to hold supplies a concrete receiver and forwards T to keep.
    source = """pub record Row
record Other
method keep<R,T>(x:word) ok = err =
proc pass<T>(x:word) ok = err =
  return ok
end
proc put(x:word) ok = err =
  set x 23
  return ok
end
bind keep<Row,_> pass
pub proc hold<R,T>(x:word) ok = err =
  call keep<R,T> x ?
  return ok
end
"""
    provider = package(work, "source", source)
    buyer = package(work, "reader", """import source (hold, Row)
pub proc watch<T>(read x:word) ok = err =
  call hold<Row,T> x ?
  return ok
end
""", "source")
    invoke(buyer)
    path = provider / "lib.vive"
    path.write_text(source + "bind keep<Other,word> put\n")
    assert "reader@1" not in invoke(buyer)["admitted_packages"]
    invoke(buyer, cache="before")
    path.write_text(source + "bind keep<Row,word> put\n")
    invoke(buyer, error="input 'x' requires edit")
    invoke(buyer, cache="fresh", error="input 'x' requires edit")
    path.write_text(source)
    invoke(buyer)
    invoke(buyer, cache="restored")


def owner_promises(work):
    helper = """pub policy fn fee<K>():word => 7
pub record Pair<A,B> left:A right:B
proc lend<K,A,B>(row:Pair<A,B>) ok = err =
  locals key:ref<A> cost:word
  call fee<K> cost ?
  ref.local key row.left
  drop key
  return ok
end
"""
    fixed = """pub proc hold(row:Pair<word,destinations<word>>) ok = err =
  call lend<u8,word,destinations<word>> row ?
  return ok
end
"""
    generic = """pub proc via<U,V>(row:Pair<V,U>) ok = err =
  call lend<u8,V,U> row ?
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
    for caller in (via_edit, via_edit.replace("V,U>", "V,destinations<U>>")):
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
pub fn hold<T>(n:word):word => request<T>(&n)
"""


def callback_reads(work):
    # The callback keeps its C signature when its private scratch type changes.
    source = CALLBACK_DRIVER
    lib = package(work, "driver", source)
    app = package(work, "observer", """import driver as p
pub fn watch(n:word):word => p.hold<destinations<word>>(n)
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
fn extract(n:word):N => N(n)
impl Inspect<N> for word
  one = extract
"""
    detail.write_text(source)
    app = package(work, "next", """import decode (first)
pub fn main():word
  n:word := 255
  x := first(n)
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

    # This record occurs only in the dispatch key, never in a worker slot.
    source = """pub method pick<T> in x:word out?:word ok = out err =
pub record Price amount:word=31 derive copy forget
fn choose(x:word):word => x
bind pick<Price> choose
"""
    verify, pin = loan_clients(work, "rates", "pick", "pub import rates (pick)\n")
    verify(source)
    offer = invoke(work / "watcher", "contract", "--entry", "pick")["pick"]
    pin({"bindings": offer["bindings"]})
    verify(source)
    verify(source.replace("amount:word=31", "amount:word=17"), "pick.bindings changed")

    # A policy owner or a function's own module can write a forwarded bank.
    relay = """fn mark<R>(b:bytes)
  return
pub fn relay<T,K:integer>(spare data:bytes):word
  invoke mark<T>(data)?
  return K.bit_width
"""
    binding = """pub opaque record Added
fn push(b:bytes)
  save b 19
bind mark<Added> push
"""
    probe = """pub fn fixed<X:integer>(a b:bytes):word => see<Added,X>(a,b)
pub fn probe():word
  a := "a"
  b := "b"
  save b 7
  width := fixed<u16>(a,b)
  let result:word
  restore result b ?
  return result + width
"""
    for supplier, client in (
        ("pub policy " + relay, "pub import banks (mark, relay as see)\n" + binding),
        ("pub " + relay + binding, "pub import banks (Added, relay as see)\n"),
    ):
        package(work, "banks", supplier)
        borrower = package(work, "borrower", client + probe, "banks")
        assert invoke(borrower, "run", "--entry", "probe")["result"] == 35
        terms = invoke(borrower, "contract")
        assert terms["see"]["bankWrites"] == terms["fixed"]["bankWrites"] == [1]


def export_promises(work):
    # An unused generic can acquire stronger obligations with the same result slots.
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
    invoke(lib, "pack", "-o", str(artifact))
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
    invoke(buyer, error="expected an identifier")

    client = "pub import layout (Cell as Box)\npub fn id(x:word):word => x\n"
    (buyer / "lib.vive").write_text(client + "pub signature Read(%Box) -> %Box\n")
    read = invoke(buyer, "contract", "--entry", "Read")
    (buyer / "lib.vive").write_text(client + """pub family Through name Input Output=Input
  pub signature {name}(%{Input}) -> %{Output}
instantiate Through Read Box
""")
    assert invoke(buyer, "contract", "--entry", "Read") == read
    cell = invoke(buyer, "contract", "--entry", "Box")["Box"]["type"]
    (buyer / "api.json").write_text(json.dumps({"Box": {"type": cell}}))
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    invoke(buyer)
    (provider / "other.vive").write_text((provider / "lib.vive").read_text())
    (provider / "lib.vive").write_text("pub import other (Cell, spare)\n")
    invoke(provider, "pack", "--body", "*", "-o", work / "layout.vpkg")
    invoke(buyer, error="Box.type changed")

    # The new entry keeps the public name layout@1::Cell. Read alone pins its issuer.
    entries = provider / "vive.toml"
    entries.write_text(entries.read_text().replace("[package]", '[package]\nsources=["other.vive"]'))
    invoke(provider, "pack", "--body", "*", "-o", work / "layout.vpkg")
    (buyer / "api.json").write_text(json.dumps(read))
    invoke(buyer, error="Read.signature changed")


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

    def field_prices(text):
        facts = capture(text)
        return facts["types"]["Cell"], facts["codes"]

    books = "pub codes Rates = A=1 B=4\npub codes Twin = A=1 B=4\n"
    ty = "u8[Rates::A+Rates::B]"
    direct = f"type Held = {ty}\npub record Cell data:{ty} derive copy forget\n"
    issued = f"""pub family Make name T
  type Held = T
  pub record name data:T derive copy forget
instantiate Make Cell {ty}
"""
    counted = """pub family Make name N
  type Held = u8[N]
  pub record name data:u8[N] derive copy forget
instantiate Make Cell (Rates::A+Rates::B)
"""
    for product, slot_type in ((direct, ty), (issued, "T"), (counted, "u8[N]")):
        alias = product.replace("data:" + slot_type, "data:Held")
        original = field_prices(books + product)
        assert original == field_prices(books + alias)
        assert original == field_prices(books + alias.replace("Rates::", "Twin::"))
        assert original != field_prices(books.replace("A=1 B=4", "A=2 B=3") + alias)
        private = books.replace("pub codes", "codes") + product
        original = field_prices(private)
        assert original == field_prices(private.replace("A=1 B=4", "A=2 B=3"))
        assert original != field_prices(private.replace("A=1 B=4", "A=2 B=4"))

    loan = """pub opaque record Page read count:word address:word derive forget
pub extern region fn contents(edit page:Page) -> data:mutbytes@page = address count
"""
    assert capture(loan) == capture(loan.replace("address", "page_base"))

    asm = """asm fn lengths left:bytes right:bytes -> value:word
  target x86_64
  operand scratch left_len
  instructions
    leaq (%[left_len],%[right_len]), %[value]
end
pub fn total(l r:bytes):word => lengths(l, r)
"""
    lengths = capture(asm)["procedures"]["total"]["providers"]
    assert lengths != capture(asm.replace("scratch left_len", "scratch right_len"))["procedures"]["total"]["providers"]

    def hosts(first, second):
        return capture(f"""pub extern c fn fee() -> n:word = {first}
pub extern c fn tax() -> n:word = {second}
pub fn bill():word
  return 10 *% fee() +% tax()
""")["procedures"]["bill"]["providers"]

    assert hosts("price_a", "price_b") != hosts("price_b", "price_a")

    # The typed field fixes the worker before the other arm defaults to word.
    def billed(width):
        return capture(f"""record Box<I,T> value:I units:T derive copy forget
extern c fn pay() -> n:word = charge
fn bill<I,T>(p:Box<I,T>):word => pay()
fn free(p:Box<u8,word>):word => 7
bind bill<u8,word> free
pub fn total(x:{width}, flag:bool):word
  return bill(if flag then Box(255 +% 1,1) else Box(x,2))
""")["procedures"]["total"].get("providers", [])

    assert not billed("u8")
    provider, = billed("u16")
    assert provider["leaf"]["external"]["symbol"] == "charge"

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
  step<T>(local,n)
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
        "brand": {"frame": "Pool", "owner": "review@1/lib.vive"},
        "slots": ["owner", "word", "vacant"], "exposed": {"n": 1}, "states": {"ready": [0, 1]}}
    assert layout == capture(frame.replace("n data", "data n").replace("data", "private_slot"))
    assert layout != capture(frame.replace("ready n data", "ready n"))
    generated = "pub family PoolLayout\n" + "".join("  " + row for row in frame.splitlines(True)[:3])
    generated += "instantiate PoolLayout\n"
    old = capture(generated)
    assert old == capture(generated.replace("n data", "data n"))
    assert old != capture(generated.replace("pub frame", "frame"))
    assert old == capture(generated.replace("data", "private_slot"))
    assert old != capture(generated.replace(" n", " amount"))
    private = frame.replace("pub frame", "frame")
    borrowed = private + "pub signature Borrow(%Pool.ready)\n"
    captured = private + "pub family Use name\n  pub proc name(%Pool.ready)\n    return\ninstantiate Use(pass)\n"
    (work / "pool.vive").write_text(borrowed)
    facade = capture("pub import pool (Borrow)\n")
    assert facade["frames"]["pool.vive::Pool"] == {
        **layout["frames"]["Pool"], "brand": {"frame": "Pool", "owner": "review@1/pool.vive"}}
    for declaration in (frame, generated, borrowed, captured):
        typed = "type Key = u8\n" + declaration.replace("data:owner", "data:Key")
        old = capture(typed)
        assert old == capture(typed.replace("n data", "data n"))
        assert old["referencedTypes"] != capture(typed.replace("u8", "u16"))["referencedTypes"]

    typed = """record Key<I> value:word derive copy forget
type Small = Key<u8>
pub fn size():Small => .(1)
pub record Row key:Small derive copy forget
"""
    old, new = capture(typed), capture(typed.replace("u8", "u16"))
    assert old == capture(typed.replace("Small", "ByteKey"))
    before, after = (r["procedures"]["size"]["frame"] for r in (old, new))
    assert before["slots"] != after["slots"]
    assert old["types"]["Row"]["fields"] != new["types"]["Row"]["fields"]

    labels = """pub family Labels name
  pub table name u8 offsets starts u8
    "a b"
    ""
instantiate Labels(Names)
"""
    rows = capture(labels)["tables"]
    assert rows != capture(labels.replace("starts", "bounds"))["tables"]
    assert rows != capture(labels.replace("a b", "a  b"))["tables"]

    gate = """pub fragment Gate(n:word)
  if n != 0 return n
pub fn cost(n:word):word
  expand Gate(n)
  return 8
"""
    exits = capture(gate)["procedures"]["cost"]["ensures"]
    assert exits == capture(gate.replace("return n", "return 7"))["procedures"]["cost"]["ensures"]
    assert exits != capture(gate.replace("return n", "fail"))["procedures"]["cost"]["ensures"]

    # A block passed to a local worker returns from that worker. The
    # surrounding fragment then visits both static rows.
    provider = """pub interface Work
  fn apply(edit worker:Self)
pub fragment Gate(place dst)
  subject:Work := fn
    ..body
  using subject
  Work.apply(edit subject)
  static for i in [0 1]
    dst +%= 1
"""
    caller = """import workers (Gate,Work)
pub fn run():word
  n := 0
  expand Gate(n)
    return
  return n
"""

    def result(entry):
        data = subprocess.check_output([ROOT / "vive", "run", work / "lib.vive", "--entry", entry])
        return json.loads(data)["result"]

    (work / "workers.vive").write_text(provider)
    capture(caller)
    assert result("run") == 2

    # The re-exported fragment promises a default. Its catalog remains private.
    lookup = """codes Prices columns cost:u8
  One 7
pub fragment Read(place out, static count, static fee=3)
  static if count
    expand Pick(out, Prices::*.len, fee)
  static else
    expand Pick(out, Prices::One.cost, fee)
fragment Pick(place out, static shelf, static tax)
  out = word(shelf +% tax)
"""
    supplier = package(work, "rates", lookup)
    buyer = package(work, "cart", """pub import rates (Read)
codes Buyer columns fee:word
  A 3
pub fn main() -> n:word
  expand Read(n,false)
pub fn size() -> n:word
  expand Read(n,true,Buyer::A.fee)
""", "rates")
    before = invoke(buyer, "contract")
    assert invoke(buyer, "run", "--entry", "main")["result"] == 10
    assert invoke(buyer, "run", "--entry", "size")["result"] == 4
    body = supplier / "lib.vive"
    manifest = buyer / "vive.toml"
    live = manifest.read_text()
    saved = live.replace("[package]", '[package]\ncontract="api.json"')
    for text, selected, value, refused in [
        (lookup.replace("One 7", "One 9"), "main", 12, None),
        (lookup.replace("One 7", "One 7\n  Two 9"), "size", 5, None),
        (lookup.replace("fee=3", "fee=4"), "main", 11, "Read.template changed"),
    ]:
        body.write_text(text)
        manifest.write_text(live)
        assert invoke(buyer, "run", "--entry", selected)["result"] == value
        manifest.write_text(saved)
        (buyer / "api.json").write_text(json.dumps({"Read": before["Read"]}))
        invoke(buyer, error=refused)

    # Pin the emitted extent even when both files contribute to its count.
    member = """codes Tint = Color=4
pub family Make name static extra
  pub record name data:u8[Tint::Color + extra] derive copy forget
"""
    seller = package(work, "palette", member)
    customer = package(work, "canvas", """pub import palette (Make)
codes Spare = X=1
instantiate Make(Size,Spare::*.len)
""", "palette")
    before = invoke(customer, "contract", "--entry", "Size")["Size"]
    (seller / "lib.vive").write_text(member.replace("Color=4", "Color=5"))
    after = invoke(customer, "contract", "--entry", "Size")["Size"]
    assert [row["type"]["fields"][0]["ty"]["count"] for row in (before, after)] == [5, 6]
    pin = customer / "api.json"
    pin.write_text(json.dumps({"Size": {"type": before["type"]}}))
    spec = customer / "vive.toml"
    spec.write_text(spec.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    invoke(customer, error="Size.type changed")
    (seller / "lib.vive").write_text(member.replace("Color=4", "Color=3"))
    source_path = customer / "lib.vive"
    source_path.write_text(source_path.read_text().replace("X=1", "X=1 Y=2"))
    invoke(customer)

    # A file or loop can supply the type through a private helper.
    def size(text):
        (work / "lib.vive").write_text(text)
        return result("size")

    slots = work / "slots.vive"
    inner = """type T = u32
type Y = u8
type Box<U> = U
fragment Assign(place dst,syntax key,n:word=sizeof<key>())
  dst = dst *% 16 +% word(n)
pub fragment Inner(place dst,syntax supplied)
  static for localType in [Y]
    expand Assign(dst,subject)
"""
    outer = """import slots (Inner)
type T = u64
type X = u16
pub fn size() -> out:word
  out = 0
  static for chosen in [X]
    expand Inner(out,actual)
"""
    for subject, actual, layout in [
        ("T", "T", "u32"), ("supplied", "T", "u64"),
        ("localType", "chosen", "u8"), ("supplied", "chosen", "u16"),
    ]:
        provider = inner.replace("subject", subject)
        client = outer.replace("actual", actual)
        slots.write_text(provider)
        old = capture(client)
        assert result("size") == int(layout[1:]) // 8
        assert capture(client + "type Spare = u64\n") == old
        slots.write_text(provider.replace(layout, "array<u8,9>"))
        assert size(client.replace(layout, "array<u8,9>")) == 9

    forwarded = inner.replace("subject", "supplied")
    client = outer.replace("actual", "chosen")
    for params, widened in (("syntax `key`,n:word=sizeof<`key`>()", 4),
                            ("syntax key,syntax kind=Box<key>,n:kind=2", 2),
                            ("syntax key,syntax kind=Box<key>,n:word=sizeof<kind>()", 4)):
        provider = forwarded.replace("syntax key,n:word=sizeof<key>()", params)
        slots.write_text(provider)
        before = capture(client)
        assert result("size") == 2
        assert size(client.replace("u16", "u32")) == widened
        slots.write_text(provider.replace("u8", "u64"))
        assert capture(client) == before

    slots.write_text(forwarded)
    for columns, expected in (("X T", (40, 24, 33)), ("X X", (34, 17, 34))):
        selected = client.replace("[X]", f"[{columns}]")
        assert (size(selected), size(selected.replace("u16", "u8")), size(selected.replace("u64", "u8"))) == expected

    widths = """type dst = array<u8,3>
type Peer = array<u8,7>
type Spare = array<u8,5>
pub fragment Charge(place out,syntax kind)
  out = out *% 10 +% sizeof<kind>()
fragment Decide(place dst)
  dst = 0
  static for k in [dst Peer]
    expand Charge(dst,k)
pub fn size() -> result:word
  expand Decide(result)
"""
    old = capture(widths)
    assert result("size") == 37
    assert capture(widths.replace("u8,5", "u8,6")) == old
    assert size(widths.replace("u8,3", "u8,4")) == 47
    for sequence, expected in (("[Spare Peer Spare]", 575), ("[Spare Spare Peer]", 557), ("[Spare Peer]", 57)):
        assert size(widths.replace("[dst Peer]", sequence)) == expected

    # A caller-owned catalog selects one of two complete type arguments.
    # An identically named supplier catalog and type have different values.
    client = """import slots (Inner)
codes Offset = Next=1
type Right3 = u16
type Right4 = u64
pub fn size() -> out:word
  static if Offset::Next + 2 == 3
    expand Inner(out,Right3)
  static else
    expand Inner(out,Right4)
"""
    for default, widened in (("n:word=sizeof<kind>()", 4), ("n:kind=2", 2)):
        provider = f"""codes Offset = Next=2
type Right3 = u8
fragment Size(place dst,syntax kind,{default})
  dst = word(n)
pub fragment Inner(place dst,syntax key)
  expand Size(dst,key)
"""
        slots.write_text(provider)
        before = capture(client)
        assert result("size") == 2
        assert size(client.replace("u16", "u32")) == widened
        assert capture(client.replace("u64", "u32")) == before
        slots.write_text(provider.replace("u8", "u64"))
        assert capture(client) == before

    provider = """codes First = Width=1
codes Second = Width=1
type FirstFrame = word[First::Width]
pub fragment ReadFirst(place dst,x:FirstFrame)
  dst = x[0]
type SecondFrame = word[Second::Width]
pub fragment ReadSecond(place dst,x:SecondFrame)
  dst = x[0]
pub family Choose name reader
  pub fn name(x:word[1]):word
    dst := 0
    expand reader(dst,x)
    return dst
"""
    for action in ("ReadFirst", "ReadSecond"):
        slots.write_text(provider)
        client = f"import slots (Choose,ReadFirst,ReadSecond)\ninstantiate Choose(Out,{action})\n"
        (work / "lib.vive").write_text(client)
        cmd = [ROOT / "vive", "check", work / "lib.vive"]
        subprocess.check_output(cmd)
        slots.write_text(provider.replace("Second = Width=1", "Second = Width=2"))
        observed = subprocess.run(cmd, capture_output=True)
        if action == "ReadFirst":
            assert observed.returncode == 0, observed.stderr
        else:
            assert observed.returncode == 1 and b"expected array<word,2>" in observed.stderr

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
fn via<P>(val x:word):word => adjust<P>(x)
bind forward<Pass,_> via
pub fn ask<R,P>(n:word):word => forward<R,P>(n)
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
pub fn visit<T>(n:T):word => first(n)
"""
    old = capture(fallback)
    assert capture(fallback.replace("== 1", "== 128"))["referencedBindings"] != old["referencedBindings"]

    # The i8 override of outer skips the range check. A direct call does not.
    guarded = """fn test<T:integer>(n:T):word => if n == 128 then 1 else 0
fn inner<T>(n:T):word => test(n)
fn outer<T>(n:T):word => inner(n)
fn wide(n:word):word => 20
fn small(n:i8):word => 10
bind inner<word> wide
bind outer<i8> small
pub fn visit<T>(n:T):word => outer(n)"""
    old = capture(guarded)
    assert capture(guarded + " +% inner(n)")["procedures"]["visit"] != old["procedures"]["visit"]

    # The same private target cannot serve visit<word,u32> after a tuple swap.
    pairs = """method pair<P,Q> in out?:word ok out err -
fn exact():word => 9
bind pair<word,u32> exact
fn step<A,B>():word => pair<A,B>()
pub fn visit<A,B>():word => step<A,B>()
"""
    old = capture(pairs)
    changed = capture(pairs.replace("pair<A,B>", "pair<B,A>"))
    assert changed["referencedBindings"] == old["referencedBindings"]
    assert changed["procedures"]["visit"] != old["procedures"]["visit"]

    # A private helper can discharge the binding before the generic caller
    # inherits any requirements. Swapping its tuple still changes spawn safety.
    closed = pairs.replace("=> step<A,B>", "=> step<word,u32>") + """extern c fn host() -> out:word = query
fn foreign():word => host()
bind pair<u32,word> foreign
"""
    old = capture(closed)
    changed = capture(closed.replace("pair<A,B>", "pair<B,A>"))
    assert changed["procedures"]["visit"] != old["procedures"]["visit"]

    # An unsafe override can also be reached after a recursive tuple swap.
    pure = """extern c fn host() -> out:word = query
fn unsafe_leaf():word => host()
fn pair<P,Q>():word => 2
bind pair<u32,word> unsafe_leaf
fn step<P,Q>(d:word):word
  if d == 0
    return pair<P,Q>()
  return step<P,Q>(d -% 1)
pub fn visit<A>():word => step<word,A>(1)
"""
    old = capture(pure)
    override = capture(pure + "bind pair<word,word> unsafe_leaf\n")
    switched = capture(pure.replace("return step<P,Q>", "return step<Q,P>"))
    assert override["referencedBindings"] != old["referencedBindings"]
    assert switched["procedures"]["visit"] != old["procedures"]["visit"]

    # Both calls select pair. Only the first has to satisfy isolation.
    calls = pure.split("pub fn visit")[0] + """pub fn visit<A,B>():word
  isolated invoke step<{first},word>(1, x)?
  y := step<{last},word>(1)
  return x +% y
"""
    before = capture(calls.format(first="A", last="B"))
    after = capture(calls.format(first="B", last="A"))
    assert before["procedures"]["visit"] != after["procedures"]["visit"]

    # The unrelated unsafe override already excludes workerSafe from the ABI.
    # Removing threadsafe from the fallback also breaks spawning visit<word>.
    trusted = pure.replace("=> 2", "=> read_safe()") + "extern c threadsafe fn read_safe() -> out:word = reader\n"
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
  First.apply(edit worker)
  Second.apply(edit worker)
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
    return Fetch.get(edit action)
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
        (inactive, live, "pub fn watch(n:word):word => p.hold<destinations<word>>(n)\n"),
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
  tick(key)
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
    run(exclusive_authorities)
    run(imported_exclusive_binding)
    run(exclusive_bindings)
    run(partially_applied_binding)
    run(recursive_binding_promises)
    run(family_binding_promises)
    run(integer_bounds, imported_result, dependency_language, reexport_scope, private_call_defaults, interface_reexports,
        frame_promises, forwarded_role, forwarded_scalar, dormant_binding, exclusive_defaults, private_provider_layout,
        shared_numeric_predicate, computed_columns, folded_price_inputs, physical_import_qualifiers, qualifier_and_local_value, dotted_modules,
        issued_protocol_member, issued_method_binding, closed_method_choices, private_storage_call, generated_calls, shared_generation, shared_dispatch, shared_partial_dispatch, nested_worker_overrides, receiver_worker_overrides, policy_diamond, selected_policy_promises, open_receiver, private_fault, owner_promises, callback_reads, plain_owners, positional_loans,
        dispatch_promises, export_promises, exposed_frame, review_shapes, nominal_promises, sealed_disposal, opaque_type_permissions, referenced_promises, applied_workers,
        static_amount_inputs, private_fragment_inputs, issued_fragment_cells, generated_host_bindings, supplied_disposers,
        callback_authorities, callback_storage, generic_storage_authorities, routed_callback_disposal, callback_bindings,
        receiver_promises, table_promises, catalog_promises, catalog_issuers,
        projected_guard_issuer, callback_layout_promises, selected_domain_bound, template_promises, saved_template_dependencies)
