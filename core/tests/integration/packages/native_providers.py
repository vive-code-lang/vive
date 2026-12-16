"""Check service grants, platform calls, callbacks and floating-point controls."""
import ctypes
import shutil
import subprocess

from check import HERE, ROOT, invoke, run
from scoped_imports import package


def native_services(work):
    source = HERE / "native_services"
    assert not invoke(source, work / "cache", "interface")["requires_default_fp"]
    assert not invoke(source, work / "cache", "inspect", "--entry", "run_fp")["default_fp_path"]
    lib = work / "host.a"
    exe = work / "host"
    invoke(source, work / "cache", "build", "--profile", "release", "--kind", "static",
           "--header", work / "native_services.h", "-o", lib)
    subprocess.run(["cc", "-std=c11", "-I", work, "-I", ROOT / "core/runtime",
                    source / "client.c", lib, "-lm", "-pthread", "-o", exe], check=True)
    subprocess.run([exe], cwd=work, check=True)


def ambient_calls(work):
    project = work / "rounding-project"
    shutil.copytree(HERE / "ambient", project)
    api = invoke(project, work / "cache", "interface")
    assert api["requires_default_fp"] == ["double_sum"]
    path = invoke(project, work / "cache", "inspect", "--entry", "double_sum")["default_fp_path"]
    assert [s["procedure"] for s in path] == ["double_sum", "twice"]
    assert path[-1]["operation"].startswith("fp.add ") and "client.vive" in path[-1]["location"]
    lib = work / "rounding.so"
    exe = work / "rounding"
    plan = invoke(project, work / "cache", "build", "--profile", "release",
                  "--header", work / "rounding.h", "-o", lib)
    assert plan["imported_bodies"]["vive_samples"]
    signed, = plan["imported_bodies"]["vive_convert_samples"]
    assert signed.endswith(b"ambient_f32_from_i32".hex())
    subprocess.run(["cc", "-I", work, HERE / "ambient/client.c", lib, f"-Wl,-rpath,{lib.parent}", "-lm", "-o", exe], check=True)
    subprocess.run([exe], check=True)

    # Changing only the defining policy should re-elaborate the imported family.
    family = project / "formulas.vive"
    family.write_text(family.read_text().replace("wrapping ambient", "wrapping"))
    api = invoke(project, work / "cache", "interface")
    assert api["requires_default_fp"] == ["double_sum", "family_sum"]


def callback_edits(work):
    release = """opaque record Quiet dispose c release_quiet data:word
opaque record Loud dispose clobbers_fp c release_loud data:word
fn value(n:word):word => n
pub fn spend(n:word) !{spawn}
  guard n < 100
  item := Quiet(n)
  using item
"""
    lib = package(work, "items", release)
    client = package(work, "buyer", """import items (spend)
opaque record Cursor pos:word derive copy forget
fn use(p:Cursor, n:word) !{spawn}
  spend(n)?
extern c noescape ambient fn visit(p:Cursor, n:word) !{spawn} = run_scope via use
""", "items")
    with (client / "vive.toml").open("a") as f:
        f.write('[native]\ntrust=["items@1/lib.vive","buyer@1/lib.vive"]\n')
    for edit in (release.replace("Quiet(n)", "Loud(n)"),
                 release.replace("Quiet(n)", "Quiet((f64(n) + f64(n)).bits)"),
                 release + "  invoke parallel value(n, a) | value(n, b) ?\n"):
        (lib / "lib.vive").write_text(release)
        invoke(client, work / "cache", "check")
        (lib / "lib.vive").write_text(edit)
        invoke(client, work / "cache", "check", error="floating-point controls")

    held = "pub fn spend(weights:bytes,n:word)\n  guard n < 100\n"
    (lib / "lib.vive").write_text(held)
    (client / "lib.vive").write_text("""import items (spend)
fn use(weights:bytes,n:word)
  spend(weights,n)?
extern c noescape fn visit(weights:bytes,n:word) = run_scope via use(weights)
""")
    invoke(client, work / "cache", "check")
    (lib / "lib.vive").write_text(held + "  aux:u8[5] := ..0\n  part:mutbytes := edit aux[..]\n  save part 71\n")
    invoke(client, work / "cache", "check", error="must preserve its captured loan")


def linked_fp_controls(work):
    """Two entries share an integer helper with successive foreign calls."""
    provider, app = work/"notes", work/"control-test"
    provider.mkdir()
    app.mkdir()
    helper = """pub interface Notes
  fn note(self:&Self, step:word)
pub dynamic Observer = Notes
pub fn deliver(io:&Observer, step:word, initial:word=0)
  io.note(initial)?
  io.note(step)?
"""
    caller = """pub fn strict_sum(io:&Observer, step:word, a b:f64) -> sum:f64
  deliver(io, step)?
  return a + b

pub fn report(io:&Observer, step:word)
  deliver(..)?
"""
    (provider/"lib.vive").write_text(helper)
    (provider/"vive.toml").write_text('[package]\nlanguage="1"\nname="notes"\nversion="1"\n'
                                      '[native]\ntrust=["notes@1/lib.vive"]\n')
    cache = work/"controls-cache"
    invoke(provider, cache, "pack", "--profile", "release", "-o", work/"notes.vpkg")
    exports = '[package]\nlanguage="1"\nname="client"\nversion="1"\n[exports]\nstrict_sum="vive_strict_sum"\nreport="vive_report"\n'
    for mode in ("local", "separate", "archive"):
        if mode == "archive":
            config = '[dependencies]\nnotes={artifact="../notes.vpkg"}\n[native]\ntrust=["notes@1/lib.vive"]\n'
            (app/"lib.vive").write_text("pub import notes (Observer, deliver)\n" + caller)
        else:
            config = '[native]\ntrust=["client@1/lib.vive"]\nlocal=["vive_strict_sum","vive_report"]\n'
            if mode == "separate":
                config += 'separate=["lib.vive#deliver"]\n'
            (app/"lib.vive").write_text(helper + caller)
        (app/"vive.toml").write_text(exports + config)
        lib, exe = work/f"{mode}.a", work/f"controls-{mode}"
        if mode == "separate":
            # The integer worker is cached before any caller needs its protected entry.
            (app/"lib.vive").write_text(helper + caller.replace("return a + b", "return a"))
            invoke(app, cache, "build", "--kind", "static", "-o", lib)
            (app/"lib.vive").write_text(helper + caller)
        invoke(app, cache, "build", "--profile", "release", "--kind", "static",
               "--header", work/"controls.h", "-o", lib)
        subprocess.run(["cc", "-I", work, HERE/"linked-controls.c", lib, "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)


def masked_calls(work):
    """A nested foreign call needs protection even when both frames are reused."""
    app = work / "masked"
    app.mkdir()
    (app / "vive.toml").write_text("""[package]
language = "1"
name = "masked"
version = "1"
[exports]
walk = "vive_walk"
length = "vive_length"
[native]
trust = ["masked@1/lib.vive"]
local = ["vive_walk"]
separate = ["lib.vive#sample"]
call_sites = ["vive_walk"]
[native.reborrow]
vive_walk = ["weights"]
""")
    (app / "lib.vive").write_text("""fn read_weight(weights:bytes, index:word) -> n:word
  return word(weights[index])

extern c threadsafe noescape ambient fn visit(weights:bytes, index:word) -> n:word = visit_weight via read_weight(weights)

fn sample(weights:bytes, index a b c d e scale:word) -> n:word
  x := visit(..)?
  y := f32.from_bits(scale)?
  z := y + y
  return x + a + b + c + d + e + z.bits

pub fn walk(edit dst:buffer<u8>, weights:bytes, count scale:word) -> total:word
  sum := dst.len
  for index in ..count
    x := sample(weights index count count count count count scale)?
    sum += x
  return sum

pub fn length(dst:&buffer<u8>) -> size:word => dst.len
""")
    lib, exe = app / "calls.a", app / "calls"
    invoke(app, work / "cache", "build", "--profile", "release", "--kind", "static",
           "--header", app / "calls.h", "-o", lib)
    symbols = subprocess.check_output(["nm", lib])
    assert b"vv_exec_vive_walk" in symbols and b"vv_exec_args_" in symbols
    subprocess.run(["c++", "-std=c++20", "-O2", "-pthread", "-I", app, "-I", ROOT / "core/runtime",
                    HERE / "masked.cc", lib, "-lm", "-o", exe], check=True)
    subprocess.run([exe], check=True)


def host_grants(work):
    provider, app = work/"provider", work/"importer"
    provider.mkdir()
    app.mkdir()
    (provider/"vive.toml").write_text('[package]\nlanguage="1"\nname="provider"\nversion="1"\n[native]\ntrust=["provider@1/lib.vive"]\n')
    (provider/"lib.vive").write_text("""places: word
pub extern c threadsafe fn read_pair n -> first second = external_provider
method sum<P> in n:word out?:word ok = out err =
record Concurrent
record Local

fn add n -> out
  a,b := read_pair(n)?
  return a +% b

fn local n -> out
  fault()

bind sum<Concurrent> add
bind sum<Local> local

fn dispatch<P> val n -> out
  invoke sum<P> n out ?

pub fn public_leaf n -> out
  invoke dispatch<Concurrent> n out ?
""")
    (app/"vive.toml").write_text('[package]\nlanguage="1"\nname="importer"\nversion="1"\n[dependencies]\nprovider={artifact="../provider.vpkg"}\n[exports]\ncall_leaf="vive_call_leaf"\n')
    imports = "pub import provider (read_pair)\nimport provider (public_leaf)\n"
    (app/"lib.vive").write_text(imports + """pub fn call_leaf(n:word) -> out:word !{spawn}
  invoke parallel public_leaf(n, first) | public_leaf(n, second) ?
  guard first == second
  return first
""")
    cache = work/"provider-cache"
    invoke(provider,cache,"pack","--no-summaries","-o",work/"provider.vpkg")
    reason = invoke(app, cache, "build", error="requires host grant")
    assert "provider@1/lib.vive" in reason, reason
    # Export the packed provider directly and through the archived caller.
    with (app/"vive.toml").open("a") as manifest:
        manifest.write('read_pair="vive_read_pair"\n[native]\ntrust=["provider@1/lib.vive"]\n')
    obj = work/"provider.o"
    subprocess.run(["cc", "-fPIC", "-x", "c", "-c", "-", "-o", obj], check=True, text=True, input="""#include <stdint.h>
_Bool external_provider(uint64_t n, uint64_t *a, uint64_t *b) {
    *a = n;
    *b = n + 1;
    return n != 0;
}
""")
    lib = ctypes.CDLL(invoke(app,cache,"build","--provider-object",obj)["output"])
    word = ctypes.c_uint64
    a, b = word(), word()
    lib.vive_read_pair.restype = lib.vive_call_leaf.restype = ctypes.c_bool
    pair = ctypes.byref(a), ctypes.byref(b)
    assert lib.vive_read_pair(word(5), *pair) and (a.value, b.value) == (5, 6)
    assert not lib.vive_read_pair(word(0), *pair) and (a.value, b.value) == (5, 6)
    assert lib.vive_call_leaf(word(5), ctypes.byref(a)) and a.value == 11

    # The same ABI and concurrent-call grant cannot discharge isolation once
    # a private implementation starts using the host. Exercise an opaque
    # package replacement against an already admitted client.
    original = (provider / "lib.vive").read_text()
    (app / "lib.vive").write_text(imports + """pub fn call_leaf(n:word) -> out:word
  isolated invoke public_leaf(n, out)?
""")
    (provider / "lib.vive").write_text(original.replace("a,b := read_pair(n)?", "a := n\n  b := n + 1"))
    invoke(provider, cache, "pack", "--no-summaries", "-o", work / "provider.vpkg")
    invoke(app, cache, "check")
    (provider / "lib.vive").write_text(original)
    invoke(provider, cache, "pack", "--no-summaries", "-o", work / "provider.vpkg")
    reason = invoke(app, cache, "check", error="isolated call")
    assert "public_leaf" in reason, reason


def held_callback(work):
    provider, client = work/"callbacks", work/"receipt-client"
    provider.mkdir()
    client.mkdir()
    library = provider/"lib.vive"
    callbacks = (ROOT/"core/bench/static-methods/callbacks.vive").read_text()
    library.write_text(callbacks)
    (provider/"vive.toml").write_text('[package]\nlanguage="1"\nname="callbacks"\nversion="1"\n')
    source = (HERE/"held-callback.vive").read_text()
    for mode, dependency in (("source", 'path="../callbacks"'), ("archive", 'artifact="../callbacks.vpkg"')):
        cache = work/("receipt-" + mode + "-cache")
        if mode == "archive":
            invoke(provider, cache, "pack", "-o", work/"callbacks.vpkg")
            shutil.rmtree(provider)
        (client/"vive.toml").write_text('[package]\nlanguage="1"\nname="receipts"\nversion="1"\n[dependencies]\n'
                                        f'callbacks={{{dependency}}}\n[exports]\nobserved="vive_observed"\n')
        buyer = client/"lib.vive"
        buyer.write_text(source)
        output = work/("receipt-" + mode + ".so")
        invoke(client, cache, "build", "-o", output)
        observed = ctypes.CDLL(str(output)).vive_observed
        word = ctypes.c_uint64
        observed.argtypes = [word, ctypes.POINTER(word)]
        observed.restype = ctypes.c_bool
        value = word()
        assert observed(41, ctypes.byref(value)) and value.value == 48
        if mode == "source":
            library.write_text(callbacks.replace("set word 7\n  return ok", "fault"))
            invoke(client, cache, "check", error="has no implicit disposer")
            library.write_text(callbacks)
        buyer.write_text(source.replace("selected:Fast loan:ref<Fast>", "selected:Risk loan:ref<Risk>"))
        invoke(client, cache, "check", error="has no implicit disposer")


if __name__ == "__main__":
    run(masked_calls, ambient_calls, callback_edits, native_services, linked_fp_controls, host_grants, held_callback)
