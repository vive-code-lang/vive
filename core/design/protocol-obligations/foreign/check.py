"""Replay a retained-close error against the real Rust cursor on x86-64 Linux."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LOSS = """
pub proc discard_after_refusal(cursor:Cursor) ok - err -
  locals handle:word
  unpack cursor handle
  call raw_try_destroy handle else refused
  return ok
refused: drop handle
  return err
end
"""


def client(name, module, resource, acquire, close, recovery=None):
    fail = "recover" if recovery else "failed"
    recover = f"recover: call {recovery} h -> failed failed\n" if recovery else ""
    roles = ", ".join(x for x in (resource, acquire, close, recovery) if x)
    return f"""import "{module}.vive" ({roles})
pub proc {name}(start:word, count:word, out?:word) ok start count out err start count
  locals h:{resource}
  call {acquire} start count h else failed
  call {close} h -> done {fail}
{recover}done: set out 73
  return ok
failed: return err
end
"""


READBACK = """import "reader.vive" (Reader, reader_open, reader_next, reader_try_close, reader_close)
pub proc readback(start:word, count:word, out?:word) ok start count out err start count
  locals r:Reader item:word
  call reader_open start count r else failed
  call reader_try_close r -> closed retained
closed: set out 0
  return ok
retained: call reader_next r item -> value eof
value: call reader_close r else failed
  set out item
  return ok
eof: call reader_close r -> failed failed
failed: return err
end
"""


def run(core, out):
    def proc(args, **kwargs):
        return subprocess.run(args, cwd=out, capture_output=True, text=True, **kwargs)

    clean = (core / "examples/resource/cursor.vive").read_text()
    (out / "cursor.vive").write_text(clean)
    (out / "lossy.vive").write_text(clean + LOSS)
    policy = (HERE.parents[2] / "examples/resource/reader.vive").read_text()
    (out / "reader.vive").write_text(policy)
    decisions = []
    entries = {
        "lost": ("lossy", "Cursor", "cursor_open", "discard_after_refusal"),
        "direct": ("cursor", "Cursor", "cursor_open", "cursor_try_destroy", "cursor_destroy"),
        "layered": ("reader", "Reader", "reader_open", "reader_try_close", "reader_close"),
        "consumed": ("cursor", "Cursor", "cursor_open", "cursor_destroy"),
    }
    clients = {name: client(name, *spec) for name, spec in entries.items()}
    clients["readback"] = READBACK
    emitted = []
    for name, source in clients.items():
        path = out / f"{name}.vive"
        path.write_text(source)
        grant = out / ("lossy.vive" if name == "lost" else "cursor.vive")
        compiler = [core / ".lake/build/bin/nativeC", "export", path, name, "vive_" + name]
        checked = proc([core / ".lake/build/bin/vive", "check", path])
        unit = proc([*compiler, "--trust-foreign-module", grant])
        if name == "lost" and unit.returncode == 1 and not unit.stdout:
            decisions.append([name, "refused", checked.stderr, unit.stderr])
            continue
        checked.check_returncode()
        unit.check_returncode()
        denied = proc(compiler)
        assert denied.returncode == 1 and not denied.stdout and "requires host trust" in denied.stderr
        emitted.append(name)
        (out / f"{name}.c").write_text(unit.stdout)
        decisions.append([name, denied.stderr.strip(), "emitted with declaring module grant"])

    # An application can unpack its own Reader, but its inner Cursor remains opaque.
    for action, diagnostic in [("drop inner", "no implicit disposer"), ("", "must be vacant"),
                               ("unpack inner handle", "private to its module")]:
        path = out / ("invalid-" + (action.split() or ["return"])[0] + ".vive")
        wrong = policy.replace("ok - err reader", "ok - err -").replace("retained: pack reader inner", "retained: " + action)
        if action.startswith("unpack"):
            wrong = wrong.replace("locals inner:Cursor\n  unpack reader", "locals inner:Cursor handle:word\n  unpack reader")
        path.write_text(wrong)
        refused = proc([core / ".lake/build/bin/vive", "check", path])
        assert refused.returncode == 1 and diagnostic in refused.stderr, refused
        decisions.append([path.name, refused.stderr.strip()])
    (out / "decisions.json").write_text(json.dumps(decisions, indent=2) + "\n")

    # Include the complete, unchanged provider and the separate observer inside one Rust module.
    provider = core / "bench/foreign/files.rs"
    (out / "driver.rs").write_text(
        f'mod host {{ include!(r#"{provider}"#); include!(r#"{HERE / "observe.rs"}"#); }}\n'
        'fn main() { host::observe(); }\n')
    (out / "bytes").write_bytes(bytes([11, 23, 37, 49]))
    for cc, opt in [("gcc-13", "-O2"), ("clang-18", "-O3")]:
        objects = []
        for name in emitted:
            obj = out / f"{cc}-{name}.o"
            proc([cc, opt, "-std=c11", "-I", core / "runtime", "-c", out / f"{name}.c", "-o", obj], check=True)
            objects.append(obj)
        lib = out / cc
        lib.mkdir(exist_ok=True)
        library = f"retention{len(emitted)}"
        proc(["ar", "rcs", lib / f"lib{library}.a", *objects], check=True)
        exe = out / f"{cc}-observer"
        cfg = ["--cfg", "lossy_admitted"] if "lost" in emitted else []
        p = proc(["rustc", *cfg, "--edition=2021", "-A", "dead_code", "-C", "panic=abort", "-L", f"native={lib}",
                  "-l", f"static={library}", "-C", "link-arg=-Wl,--wrap=vf_open", out / "driver.rs", "-o", exe])
        if p.returncode: raise RuntimeError(p.stderr)
        trace = proc([exe, out / "bytes"], check=True).stdout
        (out / f"{cc}.tsv").write_text(trace)
        relocations = []
        for name in ("direct", "layered"):
            obj = out / f"{cc}-{name}.o"
            proc(["objcopy", "-O", "binary", "--only-section=.text", obj, obj.with_suffix(".text")], check=True)
            rel = proc(["objdump", "-r", "-j", ".text", obj], check=True).stdout
            relocations.append(rel[rel.index("OFFSET"):])
        direct = (out / f"{cc}-direct.text").read_bytes()
        same = direct == (out / f"{cc}-layered.text").read_bytes() and relocations[0] == relocations[1]
        print(f"{cc} {opt}: {4 * len(emitted)} native calls; direct text {len(direct)} B; same policy text and relocations: {same}")
    assert (out / "gcc-13.tsv").read_bytes() == (out / "clang-18.tsv").read_bytes()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=HERE.parents[2])
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        run(args.core.resolve(), args.out.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="vive-retained-file-") as directory:
            run(args.core.resolve(), Path(directory))
