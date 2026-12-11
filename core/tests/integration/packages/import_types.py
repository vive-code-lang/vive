"""Resolve imported types, family members and constructors after edits."""
import subprocess

from check import run
from scoped_imports import invoke, package


def typed_empty(work):
    body = """module owner;
private mobile record Rows<T> derive zero { cells:slots<T>; }
private mobile record Index<T> derive zero(mask: word.max) {
  rows:Rows<T>;
  mask:word=8;
}
pub fn index_mask<T>(row:&Index<T>) -> n:word = row.mask;
pub fn ordinary() -> n:word {
  let rows:Rows<word> = ..0;
  using a := Index<word>(move rows);
  using b := Index<word>(..0);
  return a.mask + b.mask;
}
"""
    plain = body.replace(" derive zero(mask: word.max)", "").replace(" derive zero", "")
    owner = package(work, "owner", plain)
    prior = package(work, "prior", "type Old<T> = Index<T>\n", owner.name)
    invoke(prior, "pack", "-o", work / "prior.vpkg")
    bridge = package(work, "bridge", "type Bucket<T> = Index<slots<T>>\n", owner.name)
    client = """private mobile record Cache item:Bucket<word> derive zero
fn probe() -> n:word
  using cache:Cache = ..0
  return index_mask(&cache.item)? ^ ordinary()?
"""
    app = package(work, "empty", client, bridge.name)
    archive = work / "bridge.vpkg"
    manifest = app / "vive.toml"
    source = manifest.read_text()
    packed = source.replace('"../bridge"', '{artifact="../bridge.vpkg"}')
    packed += 'prior={artifact="../prior.vpkg"}\n'
    for n, token in ((2**64 - 1, "word.max"), (63, "63")):
        (owner / "lib.vive").write_text(body.replace("word.max", token))
        invoke(bridge, "pack", "-o", archive)
        # Native fault recovery uses the record's empty value. Both archives
        # must agree when it is introduced or its field defaults change.
        manifest.write_text(packed)
        invoke(app, error="duplicate visible declaration type/")
        invoke(prior, "pack", "-o", work / "prior.vpkg")
        for route in (source, packed):
            manifest.write_text(route)
            assert invoke(app, "run", "--entry", "probe")["result"] == n ^ 8

    (app / "lib.vive").write_text(client.replace("index_mask(&cache.item)?", "cache.item.mask"))
    invoke(app, error="private to its module")
    (app / "lib.vive").write_text(client)
    (owner / "lib.vive").write_text(plain)
    invoke(bridge, "pack", "-o", archive)
    invoke(prior, "pack", "-o", work / "prior.vpkg")
    invoke(app, error="provide an initial value")

    # This peer can inspect the outer product while its child stays opaque.
    peer = package(work, "partial", """imports records
fn read() -> :word
  using x:Outer = ..0
  return value(&x)?
""")
    (peer / "records.vive").write_text("""private mobile record Inner cells:slots<word> code:word
private mobile record Outer open in lib.vive item:Inner derive zero
fn value(x:&Outer) -> :word = x.item.code
""")
    assert invoke(peer, "run", "--entry", "read")["result"] == 0


def child_fields(work):
    decl = "struct Span start limit:word\nstruct Page bounds(start limit):Span tag:u8\n"
    lib = package(work, "viewshape", decl)
    app = package(work, "extent", "fn width(page:Page) -> length:word = page.limit - page.start\n", lib.name)
    invoke(app)
    # Removing a selection keeps the physical layout but invalidates the shorter read.
    (lib / "lib.vive").write_text(decl.replace("bounds(start limit)", "bounds(start)"))
    invoke(app, error="has no field 'limit'")

    all_fields = decl.replace("bounds(start limit)", "bounds(*)")
    (lib / "lib.vive").write_text(all_fields)
    invoke(app)
    (lib / "lib.vive").write_text(all_fields.replace("start limit:word", "start stop:word"))
    invoke(app, error="has no field 'limit'")


def opened_types(work):
    rows = package(work, "rows", "struct LaneKey first:word\n")
    extra = package(work, "extra", "") / "lib.vive"
    app = package(work, "keys", """types Lane: *
types Signal: *
codes Color = Red Green
fn value(row:Key) -> n:word = row.first
fn flag() -> n:word = maskof(Color, Red)
""", rows.name, extra.parent.name)
    invoke(app)
    extra.write_text("struct Lanerow first:word\n")
    assert "keys@1" not in invoke(app)["admitted_packages"]
    for name, reason in [("Key", "Key"), ("SignalKey", "Key"), ("Lanemaskof", "expects 1 field, found 2")]:
        extra.write_text(f"struct {name} second:word\n")
        for cache in ("cache", "cold"):
            invoke(app, cache=cache, error=reason)

    local = """types Lane: *
types Signal: *
fn key(n:word) -> :word
  let keys:Key[1] = ..0
  keys[0].first = n
  return keys[0].first
"""
    (app / "lib.vive").write_text(local)
    extra.write_text("")
    invoke(app)
    extra.write_text("struct SignalKey second:word\n")
    invoke(app, error="ambiguous short name 'Key'")
    (app / "lib.vive").write_text("types Lane: Key\n" + local)
    assert invoke(app, "run", "--entry", "key", "--inputs", "9")["result"] == 9

    constructor = "types Lane: *\ntypes Signal: *\nfn key(n:word) -> :word = Key(n)?\n"
    (app / "lib.vive").write_text(constructor)
    invoke(app, error="ambiguous short name 'Key'")
    (app / "lib.vive").write_text(constructor + "fn Key(n:word) -> :word = n +% 1\n")
    assert invoke(app, "run", "--entry", "key", "--inputs", "9")["result"] == 10

    variant = """types Lane: *
types Signal: *
variant LaneMaybe<T> = Empty | Some value:T derive copy forget
variant SignalMaybe<T> = Empty | Some value:T derive copy forget
fn key(n:word) -> :word
  item := Maybe.Some(n)
  return item.tag
"""
    (app / "lib.vive").write_text(variant)
    invoke(app, error="ambiguous short name 'Maybe'")


def type_namespaces(work):
    root = work / "type-namespaces"
    root.mkdir()
    for stem, ty, bias in [("Sensor", "word", 2), ("Clock", "u32", 11)]:
        name = stem.lower()
        pkg = package(root, name, f"""pub imports readings
static for (label, n) in {stem}Field
  fn {name}_bias_{{label}}() -> :word = {{n}}
""")
        (pkg / "readings.vive").write_text(f"""namespace {name}
places: word
type {stem}Input = word
fn make x:{stem}Input -> :Row = row(x)?
namespace types {stem}
types {stem}: Pair
codes Bias = low={bias} high={bias + 1}
codes Field c columns bias:u8<Bias>
  first low
  last high
type Sample = {ty}
struct Pair ..Field:Sample
private type Values = Pair
struct Row pair:Values readings:Sample[Field.len]
static for label in {stem}Field
  fn read_{{label}} x -> :Sample = {ty}(x + Field::{{label}}.bias)
fn row x -> :Row
  let pair:Pair = ..0
  static for label in Pair
    pair.label = read_{{label}}(x)?
  Row(pair, .(5 7))
""")
        invoke(pkg, "pack", "--profile", "release", "-o", root / (name + ".vpkg"))

    conflict = package(root, "conflict", "namespace types Sensor\nstruct Row x:word\ntypes Clock: Row\n", "clock")
    invoke(conflict, error="type name 'Row' is already in scope")
    unselected = package(root, "unselected", "fn read(x:Row) -> :word = 0\n", "sensor", "clock")
    invoke(unselected, error="unknown record 'Row'")

    app = package(root, "app", """places: word
fn first x:SensorInput -> :SensorRow = sensor_make(x + sensor_bias_first()?)?
fn second x:ClockInput -> :ClockRow = clock_make(x + clock_bias_last()?)?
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
             vive_first(3, &a) && a.f0.f0 == 7 && a.f1.data[1] == 7 &&
             vive_second(3, &b) && b.f0.f1 == 27 && b.f1.data[0] == 5);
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
        subprocess.run(["cc", "-std=c11", client, lib, "-o", exe], check=True)
        subprocess.run([exe], check=True)


def registered_type_annotations(work):
    package(work, "numbers", """module digits;
pub domain N=0..9;
domain Hidden=0..1;
pub next(n:N)->N { return n; }
""", module="digits")
    source = """module reader;
domain Flag=0..1;
yes(x:reader.Flag)->Bool { return x==1; }
pub read(n:digits.N)->digits.N {
    copy:numbers.digits.N := n;
    flag:reader.Flag := 1;
    if yes(flag) { return copy; }
    return 0;
}
"""
    client = package(work, "type_reader", source, "numbers", module="reader")
    assert invoke(client, "run", "--entry", "reader.read", "--inputs", "7")["result"] == 7
    unit = client / "lib.vive"
    unit.write_text(source.replace("return copy;", "return digits.next(copy);"))
    invoke(client, error="module digits is not imported")
    unit.write_text(source.replace("numbers.digits.N", "digits.Hidden"))
    invoke(client, error="lib.vive:5:10: S_TYPE: unknown or private shared type digits.Hidden")


def opened_families(work):
    tags = package(work, "tags", """codes LanePhase = Busy=7 Ready=9
codes LaneLeaf = X Y
codes LaneUnused = Z
codes Trees = Leaf
codes Canon = X Y
""")
    other = package(work, "other", "") / "lib.vive"
    body = """types Lane: *
types Signal: *
codes: Phase::*
fn phase(k:word) -> n:word
  if k in Phase::[Busy Ready] return Phase.len
  return Ready
fn sum() -> n:word
  total = 0
  static for tree in Trees
    static for member in tree
      total += Canon::{member}
  return total
"""
    app = package(work, "prefixes", body, tags.name, other.parent.name)
    assert invoke(app, "run", "--entry", "phase", "--inputs", "0")["result"] == 9
    other.write_text("struct Unused field:word\n")
    assert "prefixes@1" not in invoke(app)["admitted_packages"]
    # Both a file-level selection and an interpolated static selector
    # disappear before body lowering. Their provider choices still matter.
    for declaration, reason in (("struct SignalPhase id:word", "ambiguous short name 'Phase'"),
                                ("struct Leaf missing:word", "unknown code 'Canon::missing'")):
        other.write_text(declaration + "\n")
        for cache in ("cache", "cold"):
            invoke(app, cache=cache, error=reason)
    other.write_text("codes Phase = Busy=2 Ready=4\n")
    assert invoke(app, "run", "--entry", "phase", "--inputs", "0")["result"] == 4
    other.write_text("codes SignalPhase = Busy=2 Ready=4\n")
    invoke(app, error="ambiguous short name 'Phase'")
    source = app / "lib.vive"
    source.write_text("types Lane: Phase\n" + body)
    assert invoke(app, "run", "--entry", "phase", "--inputs", "0")["result"] == 9
    source.write_text(source.read_text().replace("codes: Phase::*", "codes: Phase::* LanePhase"))
    invoke(app, error="duplicate code family")

    # A record and a code family both supply iterable names.
    other.write_text("struct SignalPhase id:word\n")
    loop = """types Lane: *
types Signal: *
fn count(): word
  total := 0
  static for item in Phase
    total += 1
  return total
"""
    source.write_text(loop)
    invoke(app, error="ambiguous short name 'Phase'")
    for owner, count in (("Lane", 2), ("Signal", 1)):
        source.write_text(f"types {owner}: Phase\n" + loop)
        assert invoke(app, "run", "--entry", "count")["result"] == count

    # The only short-name read here disappears during declaration expansion.
    source.write_text("""types Lane: *
types Signal: *
static codes Summary =
  static tag := Phase::Ready
  Selected=tag
fn count -> n:word = Summary::Selected
""")
    other.write_text("")
    assert invoke(app, "run", "--entry", "count")["result"] == 9
    other.write_text("struct SignalPhase id:word\n")
    invoke(app, error="ambiguous short name 'Phase'")


if __name__ == "__main__":
    run(typed_empty, child_fields, opened_types, type_namespaces, registered_type_annotations,
        opened_families)
