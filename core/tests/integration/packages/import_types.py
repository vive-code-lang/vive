"""Resolve imported types, family members and constructors after edits."""
import json
import subprocess

from check import run
from scoped_imports import invoke, package


def indexed_frame(work):
    tariff = """pub frame Rate rate:word unit:word
  expose rate unit
pub proc debit(edit charge:word, %Rate)
  charge +%= rate *% 10 +% unit
"""
    purchase = """pub fn total(seed:word):word
  rows:word[2] := ..0
  rate := seed
  unit := 1
  invoke debit(edit rows[1], rate, unit)?
  return rows[1]
"""
    till = package(work, "till", tariff + purchase)
    assert invoke(till, "run", "--entry", "total", "--inputs", "3")["result"] == 31
    buyer = package(work, "buyer", "import till (debit)\n" + purchase, "till")
    invoke(buyer, error="frame mismatch")
    relay = """import till (debit, Rate)
pub proc relay(edit cash:word[2], %Rate)
  invoke debit(edit cash[1], rate, unit)?
"""
    source = buyer / "lib.vive"
    source.write_text(relay)
    invoke(buyer)
    source.write_text(relay.replace("rate, unit", "unit, rate"))
    invoke(buyer, error="frame mismatch")


def implicit_frame_loans(work):
    for storage, formal, charge in [
        ("word", "view x:&word", "return word(x)"),
        ("word[2]", "view x:word[]", "return x[0]"),
        ("word[2]", "edit x:mutview<word>", "x[0] +%= 10\n  return x[0]"),
    ]:
        relay = f"""fn price({formal}):word
  {charge}
pub proc relay in %Secret out?:word ok = out err =
  call price %Secret out ?
  return ok
end
"""
        till = package(work, "till", f"pub frame Secret rate:{storage}\n" + relay)
        invoke(till)
        buyer = package(work, "buyer", "import till (Secret)\n" + relay, "till")
        invoke(buyer, error="frame mismatch")


def declaration_names(work):
    firm = package(work, "firm", """pub type Cell = u8
dynamic Reader(cursor)
  fn peek():Cell
pub bytefields Layout 2 x:u8@0
pub codes word = A B
pub family Measure(Name)
  pub fn Name():word => word(word::*.len) +% sizeof<word>()
""")
    reader = package(work, "reader", "import firm (Cell as owner)\n", "firm")
    invoke(reader, error="reserved type name 'owner'")
    (reader / "lib.vive").write_text("""import firm (Cell as Row, Layout as owner)
bytefields word 3 x:u8@0
instantiate firm.Measure(count)
pub proc extent in out?:word ok out err -
  set out owner.extent
  return ok
end
pub fn lend(x:&owner):word => 7
pub fn size():word => sizeof<Row>() +% extent() +% count()
""")
    assert invoke(reader, "run", "--entry", "size")["result"] == 13
    bridge = package(work, "reader_alias", "pub import firm (Cell as Row, Layout as Wire)\n", "firm")
    offers = invoke(bridge, "contract")
    assert offers["Row"]["type"]["name"] == "firm@1::Cell"
    assert offers["Wire"]["type"]["name"] == "firm@1::Layout"
    manifest = bridge / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\nsources=["lib.vive","use.vive"]'))
    sibling = bridge / "use.vive"
    source = "pub fn size():word => word(Row(7))\n"
    sibling.write_text(source)
    assert invoke(bridge, "run", "--entry", "size")["result"] == 7
    sibling.write_text(source + "fn Row(n:word):word => 91\n")
    invoke(bridge, error="procedure 'Row' conflicts with a type")
    source = firm / "lib.vive"
    variant = "pub variant Event = Data n:word | End n:word\n"
    source.write_text(variant)
    client = reader / "lib.vive"
    make = "pub fn make(x:word) -> value:Event\n  return Event.Data(x)\n"
    client.write_text("import firm as Event (Event)\n" + make)
    invoke(reader, error="qualifier 'Event' names a type or interface")
    client.write_text("import firm as f (Event)\n" + make)
    invoke(reader)
    source.write_text(variant + "pub interface Event\n  fn Data(x:Self) -> result:Event\n")
    invoke(reader, error="lib.vive:3: public interface 'Event' conflicts with a public type")
    for declaration, reason in (("type word = u8", "reserved type name 'word'"),
                                ("packed u16le x:u8", "reserved name 'u16le'"),
                                ("record 2Bad x:u8", "invalid name"),
                                ("codes Bad-Key = Left Right", "expected a code family name")):
        (firm / "lib.vive").write_text("pub " + declaration + "\n")
        invoke(firm, error=reason)


def case_ordinals(work):
    tags = package(work, "tags", "pub variant Event = Idle | Data value:word\n")
    bridge = package(work, "bridge", "pub import tags (Event as Wire)\n", tags.name)
    reader = package(work, "reader", "import bridge (Wire)\npub fn ordinal():word => Wire::Data\n", bridge.name)
    args = ("run", "--entry", "ordinal")
    assert invoke(reader, *args)["result"] == 1
    (tags / "lib.vive").write_text("pub variant Event = Data value:word | Idle\n")
    assert invoke(reader, *args)["result"] == 0


def code_types(work):
    palette = package(work, "palette", "type Color = u8\npub type Cell = Color\npub codes Color = Red Green Blue\n")
    paint = package(work, "paint", """pub import palette (Cell as Shade, Color)
pub type Color = word
pub codes Shade = Light=2 Dark
codes Theme columns tint:u8<Color>
  Sky Blue
pub fn shade(n:Shade):Color => word(n) + Shade::Dark + Theme::Sky.tint
""", palette.name)
    sample = package(work, "sample", """import paint (Color, Shade, shade)
pub fn score():word => shade(u8(Shade::Dark)) + Color::Blue
""", paint.name)
    args = ("run", "--entry", "score")
    assert invoke(sample, *args)["result"] == 10
    invoke(paint, "pack", "--body", "*", "-o", work / "paint.vpkg")
    manifest = sample / "vive.toml"
    manifest.write_text(manifest.read_text().replace('"../paint"', '{artifact="../paint.vpkg"}'))
    assert invoke(sample, *args)["result"] == 10


def case_defaults(work):
    settings = package(work, "settings", "pub variant Rate = Short n:u16=3 | Long n:u16=9\n")
    app = package(work, "rate", """import settings (Rate)
pub fn rate():word
  x := Rate.Long()
  match x
    Short(n) => return word(n)
    Long(n) => return word(n)
""", settings.name)
    args = ("run", "--entry", "rate")
    assert invoke(app, *args)["result"] == 9
    source = settings / "lib.vive"
    source.write_text(source.read_text().replace("=9", "=5"))
    assert invoke(app, *args)["result"] == 5
    invoke(settings, "pack", "-o", work / "settings.vpkg")
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace('"../settings"', '{artifact="../settings.vpkg"}'))
    assert invoke(app, *args)["result"] == 5


def packed_empty(work):
    owner = package(work, "meters", """pub opaque record Meter read n:word derive forget zero(n:
7)
pub fn __vive_empty_Meter():word => 42
""")
    invoke(owner, "pack", "--body", "__vive_empty_Meter", "-o", work / "meters.vpkg")
    client = package(work, "counted", """import meters (Meter, __vive_empty_Meter)
pub fn use():word
  meter:Meter := ..0
  return meter.n + __vive_empty_Meter()
""", owner.name)
    manifest = client / "vive.toml"
    manifest.write_text(manifest.read_text().replace('"../meters"', '{artifact="../meters.vpkg"}'))
    assert invoke(client, "run", "--entry", "use")["result"] == 49


def typed_empty(work):
    body = """pub opaque mobile record Rows<T> cells:slots<T> derive zero
pub opaque mobile record Index<T>
  rows:Rows<T>
  mask:word=8
  derive zero(mask: word.max)
pub fn index_mask<T>(row:&Index<T>):word => row.mask
pub fn ordinary():word
  rows:Rows<word> := ..0
  using a := Index<word>(move rows)
  using b := Index<word>(..0)
  return a.mask + b.mask
"""
    plain = body.replace(" derive zero(mask: word.max)", "").replace(" derive zero", "")
    owner = package(work, "owner", plain)
    prior = package(work, "prior", "import owner (Index)\npub type Old<T> = Index<T>\n", owner.name)
    invoke(prior, "pack", "-o", work / "prior.vpkg")
    bridge = package(work, "bridge", "pub import owner (Index, index_mask, ordinary)\npub type Bucket<T> = Index<slots<T>>\n", owner.name)
    client = """import bridge (Bucket, index_mask, ordinary)
opaque mobile record Cache item:Bucket<word> derive zero
pub fn probe():word
  using cache:Cache := ..0
  return index_mask(&cache.item) ^ ordinary()
"""
    app = package(work, "empty", client, bridge.name)
    archive = work / "bridge.vpkg"
    manifest = app / "vive.toml"
    source = manifest.read_text()
    packed = source.replace('"../bridge"', '{artifact="../bridge.vpkg"}')
    packed += 'prior={artifact="../prior.vpkg"}\n'
    for token, expected in (("word.max", str((2**64 - 1) ^ 8)), ("63", 63 ^ 8)):
        (owner / "lib.vive").write_text(body.replace("word.max", token))
        invoke(bridge, "pack", "-o", archive)
        # Native fault recovery uses the record's empty value. Both archives
        # must agree when it is introduced or its field defaults change.
        manifest.write_text(packed)
        message = invoke(app, error="duplicate visible declaration for type 'owner@1/lib.vive::")
        assert "bridge@1" in message and "prior@1" in message
        invoke(prior, "pack", "-o", work / "prior.vpkg")
        for route in (source, packed):
            manifest.write_text(route)
            assert invoke(app, "run", "--entry", "probe")["result"] == expected

    (app / "lib.vive").write_text(client.replace("index_mask(&cache.item)", "cache.item.mask"))
    invoke(app, error="private to its module")
    (app / "lib.vive").write_text(client)
    (owner / "lib.vive").write_text(plain)
    invoke(bridge, "pack", "-o", archive)
    invoke(prior, "pack", "-o", work / "prior.vpkg")
    invoke(app, error="provide an initial value")

    # This peer can inspect the outer product while its child stays opaque.
    peer = package(work, "partial", """import "records.vive" (Outer, value)
pub fn read():word
  using x:Outer := ..0
  return value(&x)
""")
    (peer / "records.vive").write_text("""opaque mobile record Inner cells:slots<word> code:word
pub opaque mobile record Outer open in lib.vive item:Inner derive zero
pub fn value(x:&Outer):word => x.item.code
""")
    assert invoke(peer, "run", "--entry", "read")["result"] == 0


def inferred_type_edits(work):
    source = """pub record Tag<I> value:word derive copy forget
pub record Envelope<T> item:T derive copy forget
pub record Box item:Tag<u8> derive copy forget
pub fn make():Box => Box(.(1))
pub fn tag():Tag<u8> => .(1)
"""
    lib = package(work, "marks", source)
    app = package(work, "reader", """import marks (Tag, Envelope, make, tag)
fn labeled() => Envelope(tag())
fn amount(e:Envelope<u8>) => e.item
pub fn advance():word => word(amount(Envelope(u8(255))) +% 1)
fn size<I>(x:Tag<I>, n:I):word => sizeof<I>()
pub fn total():word
  box := make()
  mark := labeled().item
  return size(box.item, 0) *% 10 +% size(mark, 0)
""", "marks")
    assert invoke(app, "run", "--entry", "advance")["result"] == 0
    args = "run", "--entry", "total"
    assert invoke(app, *args)["result"] == 11
    provider = lib / "lib.vive"
    provider.write_text(source.replace("tag():Tag<u8>", "tag():Tag<u16>"))
    assert invoke(app, *args)["result"] == 12
    provider.write_text(source.replace("Tag<u8>", "Tag<u16>"))
    assert invoke(app, *args)["result"] == 22


def child_fields(work):
    decl = """pub record Span repr C start limit:word derive copy forget
pub record Page repr C bounds(start limit):Span saved:Span tag:u8 derive copy forget
"""
    lib = package(work, "viewshape", decl)
    app = package(work, "extent", "import viewshape (Page)\npub fn width(page:Page):word => page.limit - page.start\n", lib.name)
    invoke(app)
    # Removing a selection keeps the physical layout but invalidates the shorter read.
    (lib / "lib.vive").write_text(decl.replace("bounds(start limit)", "bounds(start)"))
    invoke(app, error="has no field 'limit'")

    all_fields = decl.replace("bounds(start limit)", "bounds(*)")
    (lib / "lib.vive").write_text(all_fields)
    invoke(app)
    (lib / "lib.vive").write_text(all_fields.replace("start limit:word", "start stop:word"))
    invoke(app, error="has no field 'limit'")

    # Only the fields readable where the parent is declared can collide with its fee.
    price = """pub opaque record Price read cost:word secret:word derive copy forget
pub fn price():Price => Price(3,9)
"""
    total = """pub fn total():word
  p := Box(price(),5)
  return p.cost +% p.fee
"""
    prices = package(work, "linecost", price)
    bill = package(work, "chargeview", """import linecost (Price,price)
record Box child(*):Price fee:word derive copy forget
""" + total, prices.name)
    for name in ("secret", "fee"):
        (prices / "lib.vive").write_text(price.replace("secret", name))
        assert invoke(bill, "run", "--entry", "total")["result"] == 8
    (prices / "lib.vive").write_text(price.replace("secret", "read fee"))
    invoke(bill, error="duplicate record field 'fee'")

    # An imported family cannot use the instantiating file's peer grant.
    peer = package(work, "peerbill", 'import "price.vive" (Price,price,Wrap)\ninstantiate Wrap(Box,Price)\n' + total)
    granted = price.replace("read cost", "open in lib.vive read cost").replace("secret", "fee")
    (peer / "price.vive").write_text(granted + """pub family Wrap(Name,Child)
  pub record {Name} child(*):{Child} fee:word derive copy forget
""")
    assert invoke(peer, "run", "--entry", "total")["result"] == 8

    # Moving a public projection preserves names and layout but redirects page.limit.
    (lib / "lib.vive").write_text(decl)
    promise = invoke(lib, "contract", "--entry", "Page")
    (lib / "api.json").write_text(json.dumps(promise))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    (lib / "lib.vive").write_text(decl.replace("bounds(start limit):Span saved", "bounds(start):Span saved(limit)"))
    invoke(app, error="Page.type changed")


def selected_defaults(work):
    price = """pub opaque record Price read cost:word secret:word derive copy forget
pub record Box child(*):Price derive copy forget
pub fn box():Box => Box(Price(3,9))
"""
    charge = "fn charge(cost:word, fee:word=5):word => cost + fee\n"
    source = price + charge + """pub fn internal():word
  p := box()
  return charge(..p)
"""
    lib = package(work, "prices", source)
    app = package(work, "bill", "import prices (box, internal)\n" + charge + """pub fn total() -> local remote:word
  p := box()
  return charge(..p), internal()
""", "prices")
    for field, expected in [("secret", [8, 8]), ("fee", [8, 12]), ("read fee", [12, 12])]:
        (lib / "lib.vive").write_text(source.replace("secret", field))
        assert invoke(app, "run", "--entry", "total")["result"] == expected


def type_namespaces(work):
    root = work / "type-namespaces"
    root.mkdir()
    for stem, ty, bias in [("Sensor", "word", 2), ("Clock", "u32", 11)]:
        name = stem.lower()
        pkg = package(root, name, f"""pub import "readings.vive" (Input as {stem}Input, Row as {stem}Row, {stem}Field, {name}_make)
static for (label, n) in {stem}Field
  pub fn {name}_bias_{{label}}():word => {{n}}
""")
        (pkg / "readings.vive").write_text(f"""pub type Input = word
pub fn {name}_make(x:Input):Row => row(x)
pub codes {stem}Bias = low={bias} high={bias + 1}
pub codes {stem}Field c columns bias:u8<{stem}Bias>
  first low
  last high
type Sample = {ty}
record Pair repr C ..{stem}Field:Sample derive copy forget
type Values = Pair
pub record Row repr C pair:Values readings:Sample[{stem}Field::*.len] derive copy forget
static for label in {stem}Field
  fn read_{{label}}(x:word):Sample => {ty}(x + {stem}Field::{{label}}.bias)
fn row(x:word):Row
  pair:Pair := ..0
  static for label in Pair(..)
    pair.{{label}} = read_{{label}}(x)
  return Row(pair, .(5 7))
""")
        invoke(pkg, "pack", "--profile", "release", "-o", root / (name + ".vpkg"))

    conflict = package(root, "conflict", "import clock (ClockRow as Row)\nrecord Row x:word\n", "clock")
    invoke(conflict, error="selection 'Row' conflicts with a local declaration")
    unselected = package(root, "unselected", "pub fn read(x:Row):word => 0\n", "sensor", "clock")
    invoke(unselected, error="unknown record 'Row'")

    app = package(root, "app", """pub import sensor (SensorRow)
import sensor (SensorInput, sensor_make, sensor_bias_first)
import clock (ClockInput, clock_make, clock_bias_last)
pub type ClockRow = clock.ClockRow
pub fn first(x:SensorInput):SensorRow => sensor_make(x + sensor_bias_first())
pub fn second(x:ClockInput):ClockRow => clock_make(x + clock_bias_last())
""", "sensor", "clock")
    client = app / "consumer.c"
    client.write_text("""#include "api.h"
#define sensor(n, key, bias) sensor_##n = bias,
#define clock(n, key, bias) clock_##n = bias,
enum { VIVE_CODES_SENSOR_FIELD(sensor) VIVE_CODES_CLOCK_FIELD(clock) };
int main(void) {
    vv_obj_SensorRow a;
    vv_obj_ClockRow b;
    return !(sensor_first == 2 && clock_last == 12 &&
             vive_first(3, &a) && a.field_pair.field_first == 7 && a.field_readings.data[1] == 7 &&
             vive_second(3, &b) && b.field_pair.field_last == 27 && b.field_readings.data[0] == 5);
}
""")
    manifest = app / "vive.toml"
    source = manifest.read_text() + '[exports]\nfirst="vive_first"\nsecond="vive_second"\n'
    packed = source
    for name in ("sensor", "clock"):
        packed = packed.replace(f'"../{name}"', f'{{artifact="../{name}.vpkg"}}')
    lib, exe = app / "lib.so", app / "consumer"
    for providers in (source, packed):
        manifest.write_text(providers)
        invoke(app, "build", "--profile", "release", "--kind", "shared", "-o", lib, "--header", app / "api.h")
        subprocess.run(["cc", "-std=c11", client, lib, f"-Wl,-rpath,{lib.parent}", "-o", exe], check=True)
        subprocess.run([exe], check=True)


def registered_type_annotations(work):
    numbers = package(work, "numbers", """module digits
pub domain N = 0..=9
domain Hidden = 0..=1
pub fn next(n:N):N => n
""", module="digits")
    source = """module reader
import numbers.digits as d (N)
pub signature Items(xs:d.N[])
domain Flag = 0..=1
fn yes(x:Flag):bool => x == 1
pub fn read(n:N):N
  copy:d.N := n
  flag:Flag := 1
  if yes(flag) return d.next(copy)
  return 0
"""
    client = package(work, "type_reader", source, numbers.name, module="reader")
    manifest = client / "vive.toml"
    original = manifest.read_text()
    invoke(numbers, "pack", "--body", "*", "-o", work / "numbers.vpkg")
    for route in (original, original.replace('"../numbers"', '{artifact="../numbers.vpkg"}')):
        manifest.write_text(route)
        assert invoke(client, "run", "--entry", "reader.read", "--inputs", "7")["result"] == 7
    unit = client / "lib.vive"
    unit.write_text(source.replace("d.next(copy)", "next(copy)"))
    invoke(client, error="unknown procedure 'next'")
    unit.write_text(source.replace("copy:d.N", "copy:d.Hidden"))
    invoke(client, error="unexpected qualified name 'd.Hidden'")
    unit.write_text(source.replace("xs:d.N", "xs:d.Hidden"))
    invoke(client, "pack", "-o", work / "items.vpkg", error="unexpected qualified name 'd.Hidden'")


def selected_families(work):
    tags = package(work, "tags", "pub codes LanePhase = Busy=7 Ready=9\n")
    body = """import tags (LanePhase as Phase)
static codes Summary
  static tag := Phase::Ready
  Selected=tag
pub fn phase(k:word) -> n:word
  if k in Phase::[Busy Ready] return Phase::*.len
  return Phase::Ready + Summary::Selected
"""
    app = package(work, "phases", body, tags.name)
    args = ("run", "--entry", "phase", "--inputs", "0")
    assert invoke(app, *args)["result"] == 18
    provider = tags / "lib.vive"
    provider.write_text(provider.read_text() + "pub record SignalPhase id:word\n")
    for cache in ("cache", "cold"):
        assert invoke(app, *args, cache=cache)["result"] == 18
    provider.write_text(provider.read_text().replace("Ready=9", "Ready=6"))
    assert invoke(app, *args)["result"] == 12
    duplicate = body.replace("as Phase)", "as Phase, LanePhase as Other)")
    (app / "lib.vive").write_text(duplicate.replace("return Phase::Ready", "return Other::Ready"))
    assert invoke(app, *args)["result"] == 12


if __name__ == "__main__":
    run(declaration_names, case_ordinals, code_types, case_defaults, packed_empty, typed_empty, inferred_type_edits, child_fields, selected_defaults, type_namespaces, registered_type_annotations, selected_families, indexed_frame, implicit_frame_loans)
