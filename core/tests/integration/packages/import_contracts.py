"""Recheck aliases, inherited policies and promises on procedure exits."""
import json
import subprocess

from check import HERE, ROOT, run
from scoped_imports import invoke, package

METHODS = HERE.parents[2] / "bench/static-methods"


def integer_bounds(work):
    source = """pub fn step<T:integer>(x:T):T => x + 1
pub fn select<T:integer>(flag:bool):T => if flag then 3 else 9
"""
    lib = package(work, "integers", source)
    (lib / "api.json").write_text(json.dumps(invoke(lib, "contract")))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    body = lib / "lib.vive"
    # Every carrier holds 2. Every interval containing 3 and 9 holds 5.
    body.write_text(source.replace("+ 1", "+ 2").replace("if flag then 3 else 9", "5"))
    invoke(lib)
    for before, after, entry in (("+ 1", "+ 128", "step"), ("+ 1", "+% 1", "step"),
                                 ("3 else 9", "2 else 9", "select")):
        body.write_text(source.replace(before, after))
        invoke(lib, error=f"{entry}.requires now needs")


def dependency_language(work):
    manifest = package(work, "codec", "") / "vive.toml"
    package(work, "adapter", "", "codec")
    client = package(work, "consumer", "", "adapter")
    source = '[package]\nname="codec"\nversion="7"\nlanguage="1"\nmin_compiler="1.0.0"\n'
    manifest.write_text(source)
    assert "codec@7" in invoke(client)["packages"]
    # A warm build must still check each dependency's requirements.
    for changed, error in (
        (source.replace('language="1"', ''), "missing package.language"),
        (source.replace('language="1"', 'language="2"'), "unsupported package.language"),
        (source.replace("1.0.0", "1.9999.0"), "requires Vive 1.9999.0"),
    ):
        manifest.write_text(changed)
        assert str(manifest) in invoke(client, error=error)


def scope(work):
    leaf = package(work, "base", "places: word\nfn other(x) -> value = x\n")
    package(work, "shortcut", "places: word\nfn min(x, y) -> value = x\n", "base")
    package(work, "through", "", "base")
    package(work, "right", "places: word\nfn f(x) -> value = min(x, 1)\n", "through")
    root = package(work, "all", "", "shortcut", "right")
    assert invoke(root, "run", "--entry", "f", "--inputs", "7")["result"] == 1
    (leaf / "lib.vive").write_text("places: word\nfn min(x, y) -> value = x\n")
    invoke(root, error="min")
    package(work, "shortcut", "", "base")
    for cache in ("cache", "cold"):
        assert invoke(root, "run", "--entry", "f", "--inputs", "7", cache=cache)["result"] == 7


def named_pair(provider, caller):
    for pkg, name in ((provider, "api"), (caller, "main")):
        with (pkg / "vive.toml").open("a") as manifest:
            manifest.write(f'[[module]]\nname="{name}"\ncore=["lib.vive"]\n')


def interface_reexports(work):
    """A type brings its methods. A fragment keeps its private expansion scope."""
    package(work, "steps", """pub record Box n:word derive copy forget
pub fn Box_read(row:Box):word => row.n
record Secret n:word
pub fn extra():word => 17
fragment Finish(n)
  return n +% 1
pub fragment Next(n)
  expand Finish(n)
""")
    api = package(work, "step_api", "pub import steps (Box as Item, Next as Step)\n", "steps")
    caller = package(work, "step_user", """import step_api (Item, Step)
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
    archive = work / "step_api.vpkg"
    invoke(api, "pack", "--body", "*", "-o", archive)
    assert invoke(archive, "interface") == report
    manifest = caller / "vive.toml"
    manifest.write_text(manifest.read_text().replace('"../step_api"', '{artifact="../step_api.vpkg"}'))
    assert invoke(caller, *args)["result"] == 5


def forwarded_role(work):
    provider = package(work, "labels", "pub fn select(x:word):word\n  return x\n")
    caller = package(work, "forwarded", "import labels.api as m\n"
                     "pub fn pick(x:word, y:word):word\n  return m.select(..)?\n", "labels")
    named_pair(provider, caller)
    args = ("run", "--entry", "main.pick", "--inputs", "11", "22")
    assert invoke(caller, *args)["result"] == 11
    (provider / "lib.vive").write_text("pub fn select(y:word):word\n  return y\n")
    for cache in ("cache", "cold"):
        assert invoke(caller, *args, cache=cache)["result"] == 22


def exclusive_defaults(work):
    source = "pub fn quantity(edit child:mutslice<word>, n:word=7):word\n  return n\n"
    provider = package(work, "quantity", source)
    caller = package(work, "split", """import quantity.api as m
pub fn nested(edit left right:mutslice<word>) -> out:word
  return m.quantity(edit left)?
pub fn test() -> out:word
  using data:buffer<word> := ..0
  split.call(nested, data, 0, out)?
""", "quantity")
    named_pair(provider, caller)
    args = ("run", "--entry", "main.test")
    assert invoke(caller, *args)["result"] == 7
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
    manifest = caller / "vive.toml"
    manifest.write_text(manifest.read_text().replace('"../quantity"', '{artifact="../quantity.vpkg"}'))
    assert invoke(caller, *args)["result"] == 8


def shared_numeric_predicate(work):
    """The same nominal specialization is private in both calling units."""
    pkg = package(work, "compare", """module order;
pub domain Digit = 0..9;
pub less[T](a:T,b:T)->Bool { return a<b; }
pub below(a:Digit,b:Digit)->Bool { return less(a,b); }
""", module="order")
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('[[module]]\nname="range"\nsurface=["range.vive"]\n')
    (pkg / "range.vive").write_text("""module range;
import order as o;
pub inside(x:o.Digit)->Bool { return o.less(2,x) && o.below(x,7); }
""")
    run = ("run", "--entry", "range.inside", "--inputs")
    assert invoke(pkg, *run, "4")["result"] == 1
    assert invoke(pkg, *run, "2")["result"] == 0


def physical_import_qualifiers(work):
    """Qualified package paths resolve locally and two targets cannot share an alias."""
    pkg = package(work, "ports", "fn value(): word = 7\n")
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('[[module]]\nname="low"\ncore=["lib.vive"]\n'
                       '[[module]]\nname="high"\ncore=["high.vive"]\n'
                       '[[module]]\nname="reader"\ncore=["reader.vive","peer.vive"]\n')
    (pkg / "high.vive").write_text("fn value(): word = 42\n")
    (pkg / "peer.vive").write_text("fn pick(x:word) -> word = x +% 50\n")
    caller = pkg / "reader.vive"
    body = "fn get(): word = p.value()?\n"
    caller.write_text("import ports.low as p\n" + body)
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 7
    caller.write_text("import ports.low as 99\nfn get(): word = 7\n")
    invoke(pkg, error="invalid import qualifier '99'")
    (pkg / "disk.vive").write_text("module disk; pub record Cell { n:word; }\n"
                                   "pub fn value(): word { return 17; }\n"
                                   "pub fn pick(x:word) -> word = x +% 2;\n")
    for target in ("low", "disk.vive"):
        caller.write_text(f"import {target} as p\nimport high as p\n" + body)
        invoke(pkg, error="ambiguous import qualifier 'p'")

    for imports in ("import disk\nimport high as disk", 'import high as disk\nimport "disk"'):
        caller.write_text(imports + "\nfn get(): word = disk.value()?\n")
        invoke(pkg, error="ambiguous import qualifier 'disk'")

    caller.write_text("import disk.vive as d\nfn get(): word\n"
                      "  cell := d.Cell(17)\n  n := cell.n\n  drop(cell)\n  return n\n")
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 17

    caller.write_text("imports disk\nimport disk as d\nfn get(): word = pick(1)? +% d.pick(1)?\n")
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 54

    plain = pkg / "plain.vive"
    plain.write_text("fn other(): word = 3\n")
    caller.write_text("imports disk plain\nfn get(): word = value()?\n")
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 17
    plain.write_text("fn value(): word = 3\n")
    invoke(pkg, error="ambiguous procedure 'value'")
    caller.write_text("imports disk plain\nproc get in answer?:word ok = answer err =\n"
                      "call value answer ?\nreturn ok\nend\n")
    invoke(pkg, error="ambiguous procedure 'value'")


def qualifier_and_local_value(work):
    package(work, "pairs", """module pairs;
pub domain N = 0..9;
pub record Pair { a:N; b:N; }
pub next(n:N)->N { return n; }
""", module="pairs")
    client = package(work, "pair_client", """module client;
import pairs as p;
pub read(n:p.N)->p.N {
    p := p.Pair(n,2);
    return p.next(p.a);
}
""", "pairs", module="client")
    assert invoke(client, "run", "--entry", "client.read", "--inputs", "5")["result"] == 5


def logical_ambiguity(work):
    # The second supplier's dotted module name is also an exact
    # package-qualified spelling in the first supplier.
    package(work, "alpha", "module x; pub f(b:Bool)->Bool { return b; }", module="x")
    package(work, "beta", "module alpha.x; pub f(b:Bool)->Bool { return !b; }", module="alpha.x")
    client = package(work, "qualified", """module consumer;
import alpha.x;
import beta.alpha.x as other;
pub both(b:Bool)->Bool { return x.f(b) && !other.f(b); }
""", "alpha", "beta", module="consumer")
    assert invoke(client, "run", "--entry", "consumer.both", "--inputs", "1")["result"] == 1
    package(work, "beta.alpha", "module x; pub f(b:Bool)->Bool { return b; }", module="x")
    spec = client / "vive.toml"
    spec.write_text(spec.read_text().replace("[dependencies]", '[dependencies]\n"beta.alpha"="../beta.alpha"'))
    invoke(client, error="ambiguous imported module beta.alpha.x")

    source = "module m; pub f(x:Bool)->Bool { return x; }"
    package(work, "one", source, module="m")
    package(work, "two", "module z; pub f(x:Bool)->Bool { return x; }", module="z")
    package(work, "bridge", "", "two")
    root = package(work, "client", "module c; import m as a; pub f(x:Bool)->Bool { return a.f(x); }",
                   "one", "bridge", module="c")
    invoke(root)
    package(work, "two", source, module="m")
    for cache in ("cache", "cold"):
        invoke(root, cache=cache, error="ambiguous imported module m")
    (root / "lib.vive").write_text("module c; import one.m as a; pub f(x:Bool)->Bool { return a.f(x); }")
    invoke(root)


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
    joint = package(work, "joint", "pub import Right (Right)\npub import methods (pick)\n",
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
    source = (METHODS / "callbacks.vive").read_text().partition("proc hold")[0]
    source = source.replace("  call digest", "  call opaque ?\n  call digest")
    source += "private proc opaque in - ok - err -\n  return ok\nend\n"
    vendor = package(work, "vendor", source)
    client = (HERE / "held-callback.vive").read_text().replace("call hold receipt", "call forwarded")
    app = package(work, "app", client, "vendor")
    invoke(app)
    (vendor / "lib.vive").write_text(source.removesuffix("  return ok\nend\n") + "  fault\nend\n")
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="fault unwind: 'Receipt' has no implicit disposer")


def export_promises(work):
    # No caller instantiates T. An edit can strengthen the open obligation
    # even when the result slots and present-day specializations agree.
    template = """proc compute<T> in x:ref<T> out?:word ok = out err =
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
    source = """method pick<T> in out?:word ok out err -
proc choose<T,U> in out?:word ok out err -
  call pick<T> out ?
  return ok
end
"""
    (lib / "lib.vive").write_text(source)
    binding = {"method": "pick", "types": [{"var": {"name": "T"}}]}
    spec.write_text(json.dumps({"choose": {"requires": [{"binding": binding}]}}))
    invoke(app)
    (lib / "lib.vive").write_text(source.replace("call pick<T>", "call pick<U>"))
    invoke(app, error="choose.requires now needs")

    # Both versions are well-typed. Only the original parent is promised.
    borrowed = """proc keep in a:ref<word> b:ref<word> out?:ref<word>@a ok = out err =
  borrow.place out a
  return ok
end
"""
    (lib / "lib.vive").write_text(borrowed)
    spec.write_text(json.dumps(invoke(lib, "contract")))
    invoke(app)
    (lib / "lib.vive").write_text(borrowed.replace("@a", "@b").replace("out a", "out b"))
    invoke(app, error="keep.frame changed")

    # The caller grants edit access even when the body leaves the word unchanged.
    source = "fn observe(edit n:word) -> out:word = n\n"
    (lib / "lib.vive").write_text(source)
    spec.write_text(json.dumps(invoke(lib, "contract")))
    invoke(app)
    (lib / "lib.vive").write_text(source.replace("edit n", "n"))
    invoke(app, error="observe.frame changed")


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
    changed = capture(source.replace("word=1", "word=3").replace("word=0", "word=2")
                      .replace("@left", "@right").replace("&left.value", "&right.value") + "  ..body\n")
    before, after = (r["procedures"]["choose"]["frame"] for r in (old, changed))
    assert before["logical"]["defaults"] != after["logical"]["defaults"]
    assert before["slots"][-1]["from"] != after["slots"][-1]["from"]
    assert old["types"]["Schema"]["fieldDefaults"] != changed["types"]["Schema"]["fieldDefaults"]
    assert not old["templates"]["Copy"]["requires_body"] and changed["templates"]["Copy"]["requires_body"]

    (work / "impl.vive").write_text(source)
    forwarded = capture('pub import "impl.vive" (choose as pick, Schema as Box)\n')
    assert list(forwarded["procedures"]) == ["pick"] and list(forwarded["types"]) == ["Box"]
    assert not forwarded["templates"]
    assert forwarded["procedures"]["pick"]["definition"] == ["review@1/impl.vive", "choose"]
    assert forwarded["methods"]["Box"]["count"]["definition"] == ["review@1/impl.vive", "Schema_count"]

    # Split and range workers carry different numbers of private bounds.
    forms = capture("""extern c threadsafe fn tick(key:word) = custom nowait bump@key
pub fn stamp(edit left right:mutslice<word>, edit key:word)
  tick(key)?
""")["slices"]["stamp"]
    for effect in forms.values():
        assert effect["readOnly"] == [2]
        assert effect["effects"][0]["resource"]["input"]["slot"] == 2


if __name__ == "__main__":
    run(integer_bounds, dependency_language, scope, interface_reexports, forwarded_role, exclusive_defaults, shared_numeric_predicate,
        physical_import_qualifiers, qualifier_and_local_value, logical_ambiguity, policy_diamond, open_receiver,
        private_fault, export_promises, review_shapes)
