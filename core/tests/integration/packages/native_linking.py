"""Check name resolution, specialization and incremental linking of package dependencies."""
import ctypes
import json
import shutil
import subprocess
from zipfile import ZipFile

from check import HERE, ROOT, invoke, run


def worker_recovery(work):
    request = work / "wire.json"
    output = work / "wire.admitted"
    request.write_text(json.dumps(dict(identity="wire@1", directory=str(HERE/"wire"), sources=["lib.vive"],
                                       providers=[], imports=[], previous=None)))
    commands = [["admit", str(work/"missing.json"), str(output)], ["admit", str(request), str(output)]]
    # The outer array is missing its bracket after 65,535 complete inner containers.
    unfinished = '[{"k":' * 32_768 + 'null' + '}]' * 32_767 + '}\n'
    replies = subprocess.check_output([ROOT/"core/.lake/build/bin/packageCore", "serve"],
        input=unfinished + "".join(json.dumps(cmd)+"\n" for cmd in commands), text=True)
    malformed, error, success = map(json.loads, replies.splitlines())
    assert f"offset {len(unfinished)}" in malformed
    assert "missing.json" in error and success is None
    admitted = json.loads(output.read_text())
    assert admitted["logical"]["wire@1/"]["core"]["wire_read"] in admitted["checked"]


def published_scalar_expression(work):
    """Open a scalar native expression emitted before grouped results existed."""
    tool = ROOT / "core/.lake/build/bin/packageCore"
    request, result = work / "scalar-request.json", work / "scalar-result.json"
    module = HERE.parent / "ambient_f32"
    request.write_text(json.dumps(dict(identity="numeric@1", directory=str(module),
                                       sources=["policy.vive"], providers=[], imports=[])))
    subprocess.run([tool, "admit", request, result], check=True)
    image = json.loads(result.read_text())["image"]
    member = next(m for m in image["members"] if m["signature"]["name"].startswith("abs_sum@"))
    previous = json.loads((HERE / "native-scalar-leaf.json").read_text())
    member["signature"]["nativeLeaf"] = member["body"]["decl"]["nativeLeaf"] = previous
    unit = work / "scalar-unit.json"
    unit.write_text(json.dumps(image))
    request.write_text(json.dumps([str(unit)]))
    subprocess.run([tool, "declarations", request, result], check=True)


def readers(path, order, width, *, reject_zero=False):
    lib = ctypes.CDLL(str(path))
    for name in ("direct", "guarded"):
        fn = getattr(lib, f"vive_{name}_read")
        word = ctypes.c_uint64
        fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, word, ctypes.POINTER(word), ctypes.POINTER(word)]
        fn.restype = ctypes.c_bool
        data = b"abc" + bytes(4)
        for index in (0, 1, 3, 4, 7, 2**64-1):
            a, b = word(13), word(17)
            result = fn(data, len(data), index, ctypes.byref(a), ctypes.byref(b))
            value = int.from_bytes(data[index:index+4], order)
            assert result == (index <= len(data)-4 and (not reject_zero or value != 0))
            expected = (value, width) if result else (13, 17)
            assert (a.value, b.value) == expected, (name, index, a.value, b.value, expected)


def suite(work):
    source, cache = work/"src", work/"cache"
    for name in ("wire", "direct", "guarded", "application"):
        shutil.copytree(HERE/name, source/name)
    app = source/"application"
    wire = source/"wire/lib.vive"
    original = wire.read_text()
    def build(stage, *opts):
        output = work / stage / "libreaders.so"
        return invoke(app, cache, "build", "-o", output, *opts), output

    cold, lib = build("cold", "--emit-dir", work/"c")
    readers(lib, "little", 4)
    assert len(cold["checked"]) == 5 and len(cold["objects"]) == 3, cold
    wire_names = invoke(source/"wire", cache, "interface")["modules"]["wire@1/"]["core"]
    read_unit, = set(cold["objects"]) - {"vive_guarded_read", "vive_direct_read"}
    copy, = cold["imported_bodies"]["vive_direct_read"]
    assert copy not in cold["objects"]
    assert set(invoke(app, cache, "loops")["units"]) == set(cold["objects"])
    sites = json.loads((work/"c/bounds.json").read_bytes())
    assert any(s["proved"] and "guarded" in s["procedure"] and "wire@1/lib.vive" in s["location"] for s in sites)
    assert any(not s["proved"] and s["procedure"] == read_unit for s in sites)
    header = work / "readers.h"
    clean, shared = build("clean", "--header", header)
    archive = work / "libreaders.a"
    invoke(app, cache, "build", "--kind", "static", "-o", archive)
    client = work / "client.c"
    client.write_text("""#include "readers.h"
int main(void) {
    const uint8_t data[] = {1, 2, 3, 4};
    uint64_t n = 0, used = 0;
    return !vive_direct_read(data, sizeof(data), 0, &n, &used)
        || vive_guarded_read(data, sizeof(data), 1, &n, &used)
        || n != 0x04030201 || used != 4;
}
""")
    for library in (shared, archive):
        subprocess.run(["cc", "-std=c11", "-Werror=implicit-function-declaration", client, library,
                        f"-Wl,-rpath,{library.parent}", "-o", work/"readers"], check=True)
        subprocess.run([work/"readers"], check=True)
    assert not clean["plan_rebuilt"] and not clean["checked"] and not clean["linked"]
    wire.write_text(original.replace("add output a 1", "add output a 2"))
    private, _ = build("private")
    assert len(private["checked"]) == 1 and not private["plan_rebuilt"] and not private["objects"]
    wire.write_text(wire.read_text().replace("u32le", "u32be"))
    order, lib = build("order")
    assert set(order["checked"]) == {wire_names["wire_read"]} and len(order["objects"]) == 3, order
    readers(lib, "big", 4)
    wire.write_text(wire.read_text().replace("set consumed 4", "set consumed 8"))
    generic, lib = build("generic")
    importers = {unit for unit, bodies in cold["imported_bodies"].items() if copy in bodies}
    assert set(generic["checked"]) == {wire_names["wire_copy"]}
    assert set(generic["objects"]) == importers
    readers(lib, "big", 8)
    wire.write_text(wire.read_text().replace("index:word", "val index:word", 1))
    interface, lib = build("signature")
    assert set(interface["admitted_packages"]) >= {"wire@1", "guarded@1", "direct@1"}
    readers(lib, "big", 8)
    # Changing a public formal invalidates both callers. A failed build leaves
    # their last successful executable and cache generation usable.
    last = lib.read_bytes()
    wire.write_text(wire.read_text().replace("index:word", "index:word extra:word", 1))
    invoke(app, cache, "build", "-o", lib, error="'wire@1/wire_read' expects 4 arguments")
    assert lib.read_bytes() == last
    wire.write_text(original)
    restored, lib = build("restored")
    readers(lib, "little", 4)
    for client in ("direct", "guarded"):
        m = source/client/"vive.toml"
        m.write_text(m.read_text().replace('path = "../wire"', 'artifact = "../../wire.vpkg"'))

    # These clients have only an interface and a native object. An exact load
    # summary lets both compile their own fallible read at the original call.
    invoke(source/"wire", cache, "pack", "-o", work/"wire.vpkg")
    with ZipFile(work/"wire.vpkg") as ar:
        members = json.loads(ar.read("interface.json"))["members"]
        i = next(i for i, m in enumerate(members) if m["signature"]["name"] == wire_names["wire_read"])
        assert f"bodies/{i}.json" not in ar.namelist()
    _, lib = build("summarized", "--emit-dir", work/"summarized-c")
    readers(lib, "little", 4)
    def reader_sites(directory):
        return {row["procedure"]: row["proved"] for row in json.loads((directory/"bounds.json").read_text())
                if row["width"] == 4}
    fitted = reader_sites(work/"summarized-c")
    assert any("guarded" in n and decision for n, decision in fitted.items()), fitted
    assert any("direct" in n and not decision for n, decision in fitted.items()), fitted

    # An unreadable dependency must identify the failed field and how to replace the archive.
    with ZipFile(work / "wire.vpkg") as archive, ZipFile(work / "invalid.vpkg", "w") as out:
        for name in archive.namelist():
            data = archive.read(name)
            if name == "interface.json":
                meta = json.loads(data)
                frame = meta["headers"][0]["declarations"][0]["procedure"]["frame"]
                frame["entry"][0] = {"unknown": {}}
                data = json.dumps(meta).encode()
            out.writestr(name, data)
    (work / "invalid.vpkg").replace(work / "wire.vpkg")
    for reason in (
        invoke(app, cache, "build", "-o", lib, error="Signature.entry"),
        invoke(work / "wire.vpkg", cache, "signature", "--entry", "wire_read", error="Signature.entry"),
    ):
        assert "vive package pack" in reason, reason

    archive = work / "wire.vpkg"
    archive.write_bytes(archive.read_bytes()[:-32])
    reason = invoke(app, cache, "check", error="wire.vpkg")
    assert "vive package pack" in reason, reason

    # Rejecting a zero word makes the load alone insufficient. The callers
    # must preserve that refusal when they only have the prebuilt worker.
    wire.write_text(original.replace("  set out loaded", "  lt 0 loaded ?\n  set out loaded"))
    invoke(source/"wire", cache, "pack", "-o", work/"wire.vpkg")
    with ZipFile(work/"wire.vpkg") as ar:
        meta = json.loads(ar.read("interface.json"))
        reader = next(i for i, m in enumerate(meta["members"]) if m["signature"]["name"] == wire_names["wire_read"])
        assert f"bodies/{reader}.json" not in ar.namelist()
    shutil.rmtree(source/"wire")
    binary, lib = build("opaque", "--emit-dir", work/"opaque-c")
    assert not reader_sites(work/"opaque-c")
    readers(lib, "little", 4, reject_zero=True)
    # The archive retains generic bodies for specialization by either caller.
    assert all(name == copy for bodies in binary["imported_bodies"].values() for name in bodies)
    assert read_unit not in binary["objects"]
    thin, lib = build("thin", "--thinlto", "--cc", "clang")
    readers(lib, "little", 4, reject_zero=True)
    for name in ("guarded", "direct"):
        invoke(source/name,cache,"pack","-o",work/(name+".vpkg"))
        shutil.rmtree(source/name)
    (app/"vive.toml").write_text((app/"vive.toml").read_text().replace(
        'path = "../guarded"', 'artifact = "../../guarded.vpkg"').replace(
        'path = "../direct"', 'artifact = "../../direct.vpkg"'))
    diamond, lib = build("binary-diamond")
    readers(lib, "little", 4, reject_zero=True)
    assert len(diamond["objects"]) <= 2
    return cold, clean, private, order, generic, binary, thin


def name_lookup(work):
    steps, caller, cache = work/"steps", work/"lane", work/"lane-cache"
    for pkg in (steps, caller):
        pkg.mkdir()
        (pkg/"vive.toml").write_text(f'[package]\nlanguage="1"\nname="{pkg.name}"\nversion="1"\n')
    with (caller/"vive.toml").open("a") as f:
        f.write('[dependencies]\nsteps={path="../steps"}\n')
    (caller/"lib.vive").write_text("""import steps
places: word
fn step(x) -> value => x +% 1
namespace lane
  pub fn observe(x) -> value => step(x) +% min(x, 1)
""")

    def observe(cache):
        return invoke(caller, cache, "run", "--entry", "lane_observe", "--inputs", "9")["result"]

    lib = steps/"lib.vive"
    lib.write_text("places: word\npub fn other(x) -> value => x\n")
    assert observe(cache) == 11
    # Added exports cannot capture the local helper or the built-in min.
    lib.write_text(lib.read_text() + "pub fn lane_step(x) -> value => x +% 2\npub fn min(x, y) -> value => x\n")
    assert observe(cache) == observe(work/"lane-cold") == 11
    source = caller / "lib.vive"
    source.write_text(source.read_text().replace("min(x, 1)", "steps.min(x, 1)"))
    assert observe(cache) == 19

    # Edited defaults must reach both an omitted input and a constructed field.
    (caller / "lib.vive").write_text("""import steps (Byte, Request, bias)
places: word
type Input = Byte
fn value(inc:Input=1):Byte => inc
pub fn lane_observe(x):word
  item := Request(payload: x)
  return bias(item.payload) +% bias(x, value()) +% word(item.fee)
""")
    for n, fee in ((3, 2), (7, 2), (7, 5), (3, 2)):
        lib.write_text(f"""places: word
pub type Byte = u8
pub record Request repr C fee:Byte={fee} payload:word derive copy forget
pub fn bias(x:word, delta:Byte={n}):word => x +% word(delta)
""")
        assert observe(cache) == 19 + n + fee
    invoke(steps, cache, "pack", "-o", work / "steps.vpkg")
    manifest = caller / "vive.toml"
    manifest.write_text(manifest.read_text().replace('path="../steps"', 'artifact="../steps.vpkg"')
                        + '[exports]\nlane_observe="vive_observe"\n')
    shutil.rmtree(steps)
    out = work / "defaults.so"
    invoke(caller, cache, "build", "-o", out)
    fn = ctypes.CDLL(str(out)).vive_observe
    value = ctypes.c_uint64(0)
    assert fn(ctypes.c_uint64(9), ctypes.byref(value)) and value.value == 24

    # The declared range is checked even when the caller supplies every input.
    src = caller / "lib.vive"
    src.write_text(src.read_text().replace("inc:Input=1", "inc:Input=256").replace("value()", "value(1)"))
    invoke(caller, cache, "check", error="default 256")


def policies(work):
    """Invalidate a guarded or certified client after an opaque worker changes."""
    provider, app = work/"effects", work/"checked"
    provider.mkdir()
    app.mkdir()
    (provider/"vive.toml").write_text('[package]\nlanguage="1"\nname="effects"\nversion="1"\n[native]\ntrust=["effects@1/lib.vive"]\n')
    (app/"vive.toml").write_text('[package]\nlanguage="1"\nname="checked"\nversion="1"\n[dependencies]\neffects={artifact="../effects.vpkg"}\n')
    original = """pub record Pair fd:word peer:word
extern c threadsafe fn flush(id:word) = external_flush effect sync@id
extern c threadsafe fn acquire(id:word) = external_lock effect lock.acquire@id
extern c threadsafe fn release(id:word) = external_unlock effect lock.release@id
pub fn public_leaf(edit pair:Pair)
  id := pair.fd
  invoke flush(id)?
pub fn protected(id:word)
  invoke acquire(id)?
  invoke release(id) either
pub extern c threadsafe fn open() -> id:word = new_queue effect channel.open@id
extern c threadsafe fn send(id:word) = put effect channel.select@id
extern c threadsafe fn recv(id:word) = get effect channel.offer@id
pub fn sender(tx:word,rx:word)
  send tx
  send tx
  recv rx
  recv rx
pub fn peer(tx:word,rx:word)
  recv rx
  send tx
  recv rx
  send tx
"""
    (app/"lib.vive").write_text("""import effects (Pair, public_leaf, protected, open, sender, peer)
method action<T> in pair:Pair ok = err =
record Local
bind action<Local> public_leaf
proc guard<T> in pair:Pair ok = err =
  call.permit[sync@pair.fd] action<T> pair ?
  return ok
end
pub fn barrier(edit pair:Pair)
  invoke guard<Local>(pair)?
pub fn lock(id:word)
  invoke protected(id)?
pub fn caller [deadlock_free](id:word)
  invoke lock(id)?
pub fn network [deadlock_free]() !{spawn}
  invoke open(a)?
  invoke open(b)?
  invoke parallel sender(a,b) | peer(b,a) either
""")
    cache = work/"resource-cache"
    def pack(body):
        (provider/"lib.vive").write_text(body)
        invoke(provider, cache, "pack", "-o", work/"effects.vpkg")
    pack(original)
    invoke(app, cache, "check")
    for alternative, reason in [
        (original.replace("pair.fd","pair.peer"), "outside the permitted resources"),
        (original.replace("  invoke release(id) either","  return"), "worker returns while holding a lock"),
        (original[:original.index("fn peer")] + "fn peer(tx:word,rx:word)\n  sender tx rx\n", "circular wait"),
    ]:
        pack(alternative)
        invoke(app, cache, "check", error=reason)


def recursive_permits(work):
    provider, app = work / "supplier", work / "consumer"
    provider.mkdir()
    app.mkdir()
    (provider / "vive.toml").write_text('[package]\nlanguage="1"\nname="supplier"\nversion="1"\n')
    (provider / "lib.vive").write_text("pub fn seed():word => 7\n")
    (app / "vive.toml").write_text(
        '[package]\nlanguage="1"\nname="consumer"\nversion="1"\n'
        '[dependencies]\nsupplier={artifact="../supplier.vpkg"}\n[native]\ntrust=["consumer@1/lib.vive"]\n')
    cache = work / "cache"
    invoke(provider, cache, "pack", "-o", work / "supplier.vpkg")
    source = """import supplier (seed)
extern c threadsafe fn tick(id:word) -> value:word = tick_word effect sync@id
fn step<A,B>(n d:word) -> a b:word
  if d == 0 return n,n
  {first}
  {second}
  return k,y
fn relay<A,B>(n other:word):word
  first second := step<A,B>(n,other)
  return tick(second)
fn quiet(n d:word) -> a b:word => n,n
bind step<u8,u8> quiet
pub proc caller in n:word other:word answer?:word ok answer err -
  set answer 1
  drop n
  drop other
  return ok
dormant:
  call.permit[sync@n] relay<word,word> n other answer ?
  return ok
end
"""
    seed, recurse = "k := seed()", "x y := step<B,A>(n,d -% 1)"
    for first, second in ((seed, recurse), (recurse, seed)):
        body = source.format(first=first, second=second)
        (app / "lib.vive").write_text(body)
        invoke(app, cache, "check")
        for broken in (body.replace("sync@n", "sync@other"), body.replace("return k,y", "return k,x")):
            (app / "lib.vive").write_text(broken)
            invoke(app, cache, "check", error="outside the permitted resources")


def shared_banks(work):
    for kind, args in (("mutbytes", "x[0,1] x[1,1]"), ("view<word>", "x x")):
        case = work / kind.split("<")[0]
        case.mkdir()
        shared_bank_pair(case, kind, args)


def shared_bank_pair(work, kind, args):
    # Both versions need banks. Only the second writes to a shared
    # formal, so the already admitted window caller must be rechecked.
    provider, app = work/"banked", work/"windows"
    provider.mkdir()
    app.mkdir()
    (provider/"vive.toml").write_text('[package]\nlanguage="1"\nname="banked"\nversion="1"\n')
    (app/"vive.toml").write_text('[package]\nlanguage="1"\nname="windows"\nversion="1"\n[dependencies]\nbanked={artifact="../banked.vpkg"}\n')
    (app/"lib.vive").write_text(f"""import banked (deliver, split, windows)
record Choice
bind deliver<Choice> split
pub proc client in x:{kind} scratch:bytes ok = err =
  call windows<Choice> x scratch ?
  return ok
end
""")
    cache = work/"bank-cache"
    for home in ("scratch", "view"):
        (provider/"lib.vive").write_text(f"""pub method deliver<T> in a:{kind} b:{kind} scratch:bytes ok = err =
pub proc windows<T> in x:{kind} scratch:bytes ok = err =
  call deliver<T> {args} scratch ?
  return ok
end
proc store in view:{kind} scratch:bytes ok = err =
  save {home} 19
  return ok
end
pub proc split in a:{kind} b:{kind} scratch:bytes ok = err =
  call store b scratch ?
  return ok
end
""")
        invoke(provider, cache, "pack", "-o", work/"banked.vpkg")
        if home == "scratch":
            invoke(app, cache, "check")
        else:
            for store in (cache, work/"bank-fresh"):
                reason = invoke(app, store, "check", error="shares its auxiliary bank")
                assert "split.b" in reason, reason


def reordered_records(work):
    app, cache = work/"sizes", work/"size-cache"
    app.mkdir()
    (app/"vive.toml").write_text('[package]\nlanguage="1"\nname="sizes"\nversion="1"\n')
    src = app/"lib.vive"
    item = "record Item id:word derive copy forget\n"
    wrapper = "record Box<T> value:word derive copy forget\n"
    body = "pub proc size in n?:word ok = n err =\n  type.size n Box<Item>\n  return ok\nend\n"
    src.write_text(item + wrapper + body)
    size, = invoke(app, cache, "check")["checked"]
    src.write_text(wrapper + item + body)
    assert invoke(app, cache, "check")["reused"] == [size]
    # The layout is unchanged, but Item is still a dependency through the phantom argument.
    src.write_text(wrapper + item.replace("word", "u8") + body)
    assert invoke(app, cache, "check")["checked"] == [size]


def propagated_effect(work):
    leaf, client = work/"leaf", work/"forwarder"
    leaf.mkdir()
    client.mkdir()
    (leaf/"vive.toml").write_text('[package]\nlanguage="1"\nname="leaf"\nversion="1"\n')
    (client/"vive.toml").write_text('[package]\nlanguage="1"\nname="forwarder"\nversion="1"\n[dependencies]\nleaf={path="../leaf"}\n')
    source = leaf/"lib.vive"
    source.write_text("pub proc touch in data:mutbytes lookup:bytes idx:word ok = err =\n  locals tmp:word\n  bytes.load tmp lookup idx ?\n  bytes.load tmp data idx ?\n  return ok\nend\n")
    preamble = "import leaf (touch)\n"
    (client/"lib.vive").write_text(preamble + "pub proc forward in data:mutbytes lookup:bytes idx:word ok = err =\n  call touch data lookup idx ?\n  return ok\nend\n")
    cache = work/"effects-cache"
    api = invoke(client,cache,"interface")
    key = api["modules"]["forwarder@1/"]["core"]["forward"]
    touch = invoke(leaf,cache,"interface")["modules"]["leaf@1/"]["core"]["touch"]
    before = api["optimization"][key]["during"]
    assert not before["writes"]
    source.write_text(source.read_text().replace("bytes.load tmp data idx", "bytes.store data idx tmp"))
    changed = invoke(client,cache,"check")
    assert changed["checked"] == [touch] and changed["refreshed_packages"] == ["forwarder@1"], changed
    after = invoke(client,cache,"interface")["optimization"][key]["during"]
    assert after["writes"] == 1
    # Reopening a refreshed body can reuse its frame. Moving it must still
    # update the located declaration that an archive consumer opens.
    path = client/"lib.vive"
    forward = path.read_text().removeprefix(preamble)
    sibling = forward.replace("proc forward ", "proc sibling ")
    archive = work/"forward.vpkg"
    for line, text in ((3, forward + sibling), (7, sibling + forward)):
        path.write_text(preamble + text)
        report = invoke(client,cache,"pack","--body","forward","-o",str(archive))
        assert key in report["reused"]
        with ZipFile(archive) as z:
            members = json.loads(z.read("interface.json"))["members"]
            i = next(i for i, m in enumerate(members) if m["signature"]["name"] == key)
            body = json.loads(z.read(f"bodies/{i}.json"))
            assert body["decl"]["body"][0]["location"] == f"forwarder@1/lib.vive:{line}"


def receiver_methods(work):
    provider, client = work/"policies", work/"receiver-client"
    provider.mkdir()
    client.mkdir()
    shutil.copyfile(ROOT/"core/bench/static-methods/receiver.vive", provider/"lib.vive")
    (provider/"vive.toml").write_text('[package]\nlanguage="1"\nname="policies"\nversion="1"\n')
    shutil.copyfile(HERE/"receiver-client.vive", client/"lib.vive")
    manifest = client/"vive.toml"
    manifest.write_text('[package]\nlanguage="1"\nname="client"\nversion="1"\n[dependencies]\npolicies={path="../policies"}\n'
                        '[exports]\nuse_receiver="vive_use_receiver"\n')

    def observe(output):
        invoke(client, work/"receiver-cache", "build", "-o", output)
        run = ctypes.CDLL(str(output)).vive_use_receiver
        word = ctypes.c_uint64
        run.argtypes = [word, word, ctypes.POINTER(word)]
        run.restype = ctypes.c_bool
        for exact, expected in ((0, 0), (1, 37)):
            result = word(99)
            assert run(37, exact, ctypes.byref(result)) and result.value == expected

    observe(work/"source-receiver.so")
    implementation = provider/"lib.vive"
    original = implementation.read_text()
    implementation.write_text(original.replace("proc discard<U>", "proc discard<U:ord>") + """
pub method dispose<P,V> in p:ref<P> item:V result?:word ok p result err p
bind dispose<Policy,_> discard
""")
    report = invoke(provider, work/"receiver-cache", "interface")
    api = report["contracts"]
    for name, parameter in (("finish", "T"), ("dispose", "V")):
        method = report["modules"]["policies@1/"]["core"][name]
        receiver = dict(api["bindings"])[method]["methodReceiverBindings"]
        assert receiver[0]["bounds"] == [["order", parameter]], receiver
    assert "discard@" not in json.dumps(api) and "settle@" not in json.dumps(api)
    invoke(provider, work/"receiver-cache", "pack", "-o", work/"ordered.vpkg")
    invoke(client, work/"receiver-cache", "check", error="does not satisfy the order bound")
    implementation.write_text(original.replace("  drop item", "  locals pending:U\n  move item pending"))
    invoke(client, work/"receiver-cache", "check", error="requires explicit transfer or disposal")
    implementation.write_text(original)
    invoke(provider, work/"receiver-cache", "pack", "-o", work/"policies.vpkg")
    manifest.write_text(manifest.read_text().replace('path="../policies"', 'artifact="../policies.vpkg"'))
    shutil.rmtree(provider)
    observe(work/"binary-receiver.so")
    archive = work/"policies.vpkg"
    permissive = archive.read_bytes()
    shutil.copyfile(work/"ordered.vpkg", archive)
    invoke(client, work/"receiver-cache", "check", error="does not satisfy the order bound")
    archive.write_bytes(permissive)

    with (client/"lib.vive").open("a") as source:
        source.write("""
resource Pending id:word
proc unsettle in p:ref<Policy> item:Pending out?:word ok p out err p
  call finish<Policy,Pending> p item out ?
  return ok
end
""")
    invoke(client, work/"receiver-cache", "check", error="has no implicit disposer")


if __name__ == "__main__":
    run(worker_recovery, published_scalar_expression, suite, name_lookup, policies, recursive_permits, shared_banks,
        propagated_effect, reordered_records, receiver_methods)
