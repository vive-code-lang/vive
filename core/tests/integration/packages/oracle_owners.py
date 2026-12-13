"""Observe source and archived providers, including owned vectors and borrowed cursors."""
import ctypes
import shutil

from check import ROOT, invoke, run
from mixed_oracle import WORD, module


def owned_provider_package(tmp):
    """Move a public owned result from a Core provider through an object-only package."""
    fixtures=ROOT/'surface/tests/collections/opaque'
    bag,client=tmp/'bag',tmp/'bag-client'
    bag.mkdir(); client.mkdir()
    shutil.copy(fixtures/'peer/fixture/bag.vive',bag/'bag.vive')
    shutil.copy(fixtures/'application.vive',client/'application.vive')
    (bag/'vive.toml').write_text('[package]\nlanguage="1"\nname="defs"\nversion="1"\n[dependencies]\nstd={modules=["owned_vector"]}\n'
        +module('bag',surface=['bag.vive']))
    cache=tmp/'bag-cache'
    invoke(bag, cache, 'pack', '-o', tmp/'bag.vpkg')
    (client/'vive.toml').write_text('[package]\nlanguage="1"\nname="app"\nversion="1"\n[dependencies]\ndefs={artifact="../bag.vpkg"}\n'
        +module('application',surface=['application.vive'])+'[exports]\n"application.run"="vive_run"\n')
    out = client / 'bag.so'
    invoke(client, cache, 'build', '-o', out)
    run=ctypes.CDLL(str(out)).vive_run
    run.restype=ctypes.c_bool
    run.argtypes=[WORD]*4+[ctypes.POINTER(WORD)]*4
    words=[WORD(99) for _ in range(4)]
    assert run(3,1,3,0,*map(ctypes.byref,words)) and [x.value for x in words]==[0,6,3,3]
    words=[WORD(99) for _ in range(4)]
    assert not run(1,4,2,1,*map(ctypes.byref,words)) and [x.value for x in words]==[99]*4
    src=client/'application.vive'
    src.write_text(src.read_text().replace('v.release(numbers)','v.discard(numbers)'))
    invoke(client, cache, 'check', error="'bag.discard' is private")
    print('Object-only providers share owners and preserve private finalization on a normal exit and a trap.')


def borrowed_deque_package(tmp):
    """Keep the issuer and the helper in separate, independently packed libraries."""
    queue, pair, app = (tmp / n for n in ("deqs", "pair", "borrowed"))
    cache = tmp / "deque-cache"
    for pkg in (queue, pair, app):
        pkg.mkdir()

    def base(p):
        return f'[package]\nlanguage="1"\nname="{p.name}"\nversion="1"\n'

    shutil.copy(ROOT / "surface/std/deque.vive", queue / "deque.vive")
    (queue / "vive.toml").write_text(base(queue) + module("std.deque", surface=["deque.vive"])
        + '[dependencies]\nstd={modules=["deque_into_iter"]}\n')
    (pair / "vive.toml").write_text(base(pair) + module("pair", interface="api.vive",
        core=["call.vive"], surface=["body.vive"])
        + '[dependencies]\ndeqs={path="../deqs"}\n')
    header = "module pair; import std.deque as d;\n"
    contract = "(view left:d.Deque,view right:d.Deque,edit pos:d.Iter@left)->d.Value;"
    (pair / "api.vive").write_text(header + "pub step" + contract + "pub via" + contract)
    (pair / "call.vive").write_text("""implements via in q spare cursor result?
  call step q spare cursor result ?
  return ok
end
""")
    (pair / "body.vive").write_text(header + """
pub item = d.iter_next();
implements step(parent,spare,cursor) {
  match item(parent,cursor) { Ok(value) => { return value; } Err(_) => { return 100; } }
}
""")
    api = pair / "api.vive"
    original = api.read_text()
    api.write_text(original.replace("@left", "@parent", 1))
    invoke(pair, cache, "check", error="unknown parent 'parent' in shared signature")
    api.write_text(original.replace("@left", "@right", 1))
    implementation = pair / "body.vive"
    body = implementation.read_text()
    typed = "step(view parent:d.Deque,view spare:d.Deque,edit cursor:d.Iter@parent)->d.Value"
    implementation.write_text(body.replace("implements step(parent,spare,cursor)", typed))
    invoke(pair, cache, "check", error="shared parent")
    implementation.write_text(body)
    api.write_text(original)
    src = (ROOT / "surface/tests/modules/composition/deque_helpers.vive").read_text()
    src = src.replace("import std.deque as d;", "import std.deque as d; import pair as p; pub advance = p.via();")
    src = src.replace("step(a,q) + step(b,q)", "advance(q,other,a) + p.step(q,other,b)")
    client = app / "client.vive"
    manifest = base(app) + module("borrowed", surface=["client.vive"]) + '[exports]\n"borrowed.run"="vive_run"\n[dependencies]\n'
    client.write_text(src)
    # One package places the private scratch Result outside the issuer's
    # file and resolves the Core implementation after the issuer is checked.
    together = tmp / "together.toml"
    together.write_text('[package]\nlanguage="1"\nname="together"\nversion="1"\n[dependencies]\nstd={modules=["deque_into_iter"]}\n'
        + module("std.deque", surface=["deqs/deque.vive"])
        + module("pair", interface="pair/api.vive", core=["pair/call.vive"], surface=["pair/body.vive"])
        + module("borrowed", surface=["borrowed/client.vive"]))
    assert invoke(together, cache, "run", "--entry", "borrowed.run", "--inputs", "1") == dict(status="ok", result=124)
    cases = [(1, 124), (5, 0), (2**64-1, None)]
    for mode in ("source", "bodies", "objects"):
        if mode == "bodies":
            for pkg in (queue, pair):
                for kind, flags in (("bodies", ["--body", "*"]), ("objects", ["--no-summaries"])):
                    invoke(pkg, cache, "pack", *flags, "-o", tmp / f"{pkg.name}-{kind}.vpkg")
            shutil.rmtree(queue)
            shutil.rmtree(pair)
        deps = [f'{n}={{path="../{n}"}}' if mode == "source" else
                f'{n}={{artifact="../{n}-{mode}.vpkg"}}' for n in ("deqs", "pair")]
        (app / "vive.toml").write_text(manifest + "\n".join(deps))
        work = cache if mode == "source" else tmp / f"deque-{mode}"
        out = app / f"{mode}.so"
        invoke(app, work, "build", "-o", out)
        run = ctypes.CDLL(str(out)).vive_run
        run.argtypes = [WORD, ctypes.POINTER(WORD)]
        run.restype = ctypes.c_bool
        for x, expected in cases:
            if mode != "objects":
                ref = invoke(app, work, "run", "--entry", "borrowed.run", "--inputs", str(x))
                assert ref == dict(status="err" if expected is None else "ok", result=expected), ref
            n = WORD(77)
            actual = (run(x, ctypes.byref(n)), n.value)
            assert actual == ((False, 77) if expected is None else (True, expected)), (mode, x, actual)
        client.write_text(src.replace("p.step(q,other,b)", "p.step(other,q,b)"))
        invoke(app, work, "check", error="iterator argument belongs to a different parent")
        client.write_text(src)
    print("Source and archived deque helpers retain both cursors and reject a substituted parent.")


if __name__ == "__main__":
    run(owned_provider_package, borrowed_deque_package)
