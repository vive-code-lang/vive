"""Exercise source-defined collection boundaries through the public Vive CLIs."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
RUNTIME = CORE / "runtime"

# This library is created outside the checkout. No built-in knowledge of Crate
# or of its private representation can make this example work.
CRATE = """\
pub frame Crate data:owner value:word secret:word
  expose value
  state capacity value

pub proc crate_init in %Crate.capacity ok %Crate err %Crate.capacity
  owner.new data value else refused
  set secret 42
  return ok
refused:
  return err
end

proc reveal in %Crate ok = err =
  set value secret
  return ok
end

pub proc crate_read in %Crate ok = err =
  tail reveal
end

pub proc crate_drop in %Crate ok %Crate.empty err %Crate.empty
  cleanup
  return ok
end
"""

CLIENT = """\
import crate (Crate, crate_init, crate_read, crate_drop)
pub proc main in %Crate.empty spare answer ok answer:word err -
  owner.new spare 1 else spare_failed
  owner.store spare 0 73 else spare_only
  set value 1
  call crate_init else refused
  call crate_read %Crate else read_failed
  eq value 42 else read_failed
  call crate_drop -> dropped dropped
dropped:
  owner.load answer spare 0 else spare_only
  release spare
  return ok
read_failed:
  call crate_drop -> spare_only spare_only
refused:
  clear value
spare_only:
  release spare
spare_failed:
  return err
end
"""

IMPOSTOR = """\
frame Impostor data:owner value:word secret:word
  expose value
"""

HOST = """\
frame Receiver data:owner
frame Result value:word
frame Scratch local:word

proc helper in data:owner value ok data:owner value:word err data:owner value:word
  set value 9
  return ok
end

pub proc method in %Receiver value ok %Receiver value:word err %Receiver value:word
  set value 9
  return ok
end

pub proc project in data:owner %Result.empty ok data:owner %Result err data:owner %Result
  set value 9
  return ok
end

pub proc wrapped in data:owner value %Scratch.empty ok data:owner value:word err data:owner value:word
  set value 0
  owner.load local data 0 else empty
  add value local 1
  clear local
  return ok
empty:
  return err
end

proc main in - ok - err -
  return ok
end
"""


def run(*args):
    p = subprocess.run(args, cwd=CORE, text=True, capture_output=True)
    if p.returncode:
        raise AssertionError(f"{args}\n{p.stderr}")
    return p.stdout


def check_erasure(root, backend, source):
    """Compile the same client and library with their raw slot declarations."""
    def raw(text):
        return (text.replace("call crate_read %Crate", "call crate_read data value secret")
                    .replace("%Crate.empty", "data:vacant value:vacant secret:vacant")
                    .replace("%Crate.capacity", "data:vacant value:word secret:vacant")
                    .replace("%Crate", "data:owner value:word secret:word"))

    control = root / "raw"
    control.mkdir()
    (control / "crate.vive").write_text(raw(CRATE.split("\n\n", 1)[1]))
    raw_client = control / "client.vive"
    raw_client.write_text(raw(CLIENT.replace("Crate, ", "", 1)))
    emit = lambda path: subprocess.check_output([backend, "--observe", path], cwd=CORE)
    emitted = emit(source)
    assert emitted == emit(raw_client), "named frames changed the C emitted for equivalent raw slots"
    print("Named and raw versions of the client and library emitted identical native C bytes.")
    return emitted


def check_client(root, binaries):
    source = root / "client.vive"
    source.write_text(CLIENT)
    vive, backend = binaries / "vive", binaries / "nativeC"
    report = json.loads(run(vive, "run", source, "--observe"))
    assert report["status"] == "ok" and report["rows"][4]["word"] == 73, report
    assert {r["bank"]: r["receipts"] for r in report["rows"] if r["receipts"]} == {0: [0], 3: [0]}, report
    if not backend.is_file():
        print("nativeC unavailable; checked the interpreter only")
        return
    code = check_erasure(root, backend, source)
    cc = shutil.which(os.environ.get("CC", "clang"))
    if cc:
        c, executable = root / "client.c", root / "client"
        c.write_bytes(code)
        run(cc, "-O2", "-std=c11", "-pthread", "-DVIVE_OBSERVE=1", "-I", RUNTIME,
            c, RUNTIME / "runtime.c", "-o", executable)
    else:
        print("C compiler unavailable; checked the native reference only")
    for flags, status, owners in [((), "ok", {0, 3}), (("--deny", "0", "0"), "err", {3})]:
        machine = json.loads(run(backend, "reference", source, "--observe", *flags))
        assert machine["status"] == status, machine
        receipts = {r["bank"]: r["receipts"] for r in machine["rows"] if r["receipts"]}
        assert receipts == {n: [0] for n in owners}, receipts
        if cc:
            assert json.loads(run(executable, *flags)) == machine


def calls(op):
    return f"  {op} -> yes no\nyes:\n  return ok\nno:\n  return err"


def rejected(tool, source, name, reason, subject, action="check", *extra):
    p = subprocess.run([tool, action, source, *extra], cwd=CORE, capture_output=True, text=True)
    diagnostic = p.stderr.removeprefix(str(source) + ": ")
    matched = re.search(reason, diagnostic, re.I) and subject.lower() in diagnostic.lower()
    if p.returncode != 1 or p.stdout or not matched:
        raise AssertionError(f"{name}: expected rejection about {subject}; got {p.returncode}: {diagnostic}")


def check_direct_calls(root, binaries):
    source = root / "calls.vive"
    for opcode in ("call", "call.isolated", "call.permit[]"):
        source.write_text(f"""frame Product with:word else:word
proc echo in %Product scratch?:owner ok %Product err %Product
  return ok
end
pub proc caller in %Product scratch ok %Product err %Product
start: {opcode} echo %Product scratch -> done failed
done: return ok
failed: return err
end
pub proc scalar in x:word y:word result?:word scratch ok = result err =
  {opcode} echo x => result y scratch ?
  return ok
end
""")
        run(binaries / "vive", "check", source)
        valid = source.read_text()
        for place, original, replacement in (
            ("echo", "echo %Product", "%Alias %Product"),
            ("done", "-> done failed", "-> %Alias failed"),
        ):
            source.write_text(f"frame Alias {place}:word\n" + valid.replace(original, replacement))
            rejected(binaries / "vive", source, f"{opcode} target {place}", "unknown|invalid", "%Alias")


def check_layouts(root, binaries):
    source = root / "layouts.vive"
    for declaration in ("proc probe in %Missing ok - err -\n  return ok\nend\n",
                        "extern c proc probe = api in %Missing ok - err -\n"):
        source.write_text(declaration)
        rejected(binaries / "vive", source, "unknown group without schemas", "unknown frame", "Missing")
    source.write_text("frame\n" + CRATE)
    rejected(binaries / "vive", source, "nameless frame", "name", "frame")
    source.write_text("frame Pair x y:word\n" + CRATE)
    rejected(binaries / "vive", source, "implicit type grouping", "needs a type", "'x'")
    source.write_text("frame Buffer pending:vacant\n  state idle\n  state filled pending\n" + CRATE)
    rejected(binaries / "vive", source, "unrepresentable live state", "vacant", "pending")
    distinct = CRATE.replace(
        "state capacity value", "state capacity value\n  state first data secret\n  state second value secret")
    source.write_text(distinct)
    run(binaries / "vive", "check", source)
    source.write_text(distinct.replace("second value secret", "second secret data"))
    rejected(binaries / "vive", source, "reordered equal frame layouts", "same live fields", "second")

    fields = " ".join(f"x{i}:word" for i in range(65))
    wide = f"frame Wide {fields}\n  state first x0\n  state last x64\n  state pair x63 x64\n"
    source.write_text(wide + CRATE)
    run(binaries / "vive", "check", source)
    source.write_text(wide + "  state repeated x64 x63\n" + CRATE)
    rejected(binaries / "vive", source, "wide duplicate", "same live fields", "'pair' and 'repeated'")


def check_rejections(root, binaries):
    private = r"private|hidden|not exposed|not visible|unknown (slot|procedure)"
    shape = r"frame|nominal"
    raw = "data:owner value:word secret:word"
    cases = [
        ("hidden read", "%Crate", "  set value secret\n  return ok", private, "secret"),
        ("hidden write", "%Crate", "  set secret 9\n  return ok", private, "secret"),
        ("hidden dispatch tag", "%Crate", "  taildispatch secret in crate_read -> miss\nmiss:\n  return err",
         private, "secret"),
        ("private helper", "%Crate", "  tail reveal", private, "reveal"),
        ("state on a grouped operand", "%Crate", calls("call crate_read %Crate.empty"), "state suffix", "Crate"),
        ("raw receiver", raw, calls("call crate_read"), shape, "crate_read"),
        ("explicit raw receiver", raw, calls("call crate_read data value secret"), shape, "crate_read"),
        ("raw constructor", "data value:word secret", calls("call crate_init"), shape, "crate_init"),
        ("raw return as frame", raw, "  return ok", shape, "%Crate"),
        ("nominal tail", "%Impostor", "  tail crate_read", shape, "crate_read"),
        ("nominal to raw prefix", "%Crate", calls("call scribble"), shape, "scribble"),
        ("indexed dispatch", "%Impostor", calls("dispatch value in crate_read fake_read with data value secret"),
         shape, "crate_read"),
        ("right fork", "guard:word %Impostor", calls("fork left crate_read with guard"), shape, "crate_read"),
        ("vector as deque", "%Vector", calls("call seq_push_front"), shape, "seq_push_front"),
    ]
    source = root / "rejected.vive"
    for name, frame, body, reason, subject in cases:
        exports = {"raw constructor": raw, "raw return as frame": "%Crate"}.get(name, "=")
        imports = "import crate (Crate, crate_init, crate_read, crate_drop)\n"
        if name == "vector as deque":
            imports += "import std.sequence (Vector, seq_push_front)\n"
        source.write_text(imports + IMPOSTOR +
                          "proc fake_read in %Crate ok = err =\n  return ok\nend\n"
                          "proc left in guard:word ok = err =\n  return ok\nend\n" +
                          f"proc scribble in x:owner ok = err =\n{calls('owner.store x 0 99')}\nend\n" +
                          f"proc probe in {frame} ok {exports} err =\n{body}\nend\n")
        rejected(binaries / "vive", source, name, reason, subject)
    (root / "other.vive").write_text("pub frame Crate word:word\n")
    source.write_text("import crate (Crate, crate_init, crate_read, crate_drop)\nimport other (Crate)\nproc probe in - ok - err -\n  return ok\nend\n")
    rejected(binaries / "vive", source, "conflicting frame selections", r"ambiguous|conflict|already|duplicate", "Crate")
    return len(cases) + 1


def check_host(root, binaries):
    source = root / "host.vive"
    source.write_text(HOST)
    vive, backend = binaries / "vive", binaries / "nativeC"
    run(vive, "check", source)
    rejected(vive, source, "private main", "private procedure", "main", "check-exe")
    if not backend.is_file():
        return
    for proc, message in [("helper", "private procedure"), ("method", "raw slots"), ("project", "raw slots")]:
        rejected(backend, source, f"export {proc}", message, proc, "export", proc, "vive_boundary")
    generated = root / "export.c"
    generated.write_text(run(backend, "export", source, "wrapped", "vive_boundary"))
    cc = shutil.which(os.environ.get("CC", "clang"))
    if cc:
        caller, exe = root / "caller.c", root / "caller"
        caller.write_text("""\
#include "runtime.h"
bool vive_boundary(const uint64_t *, size_t, uint64_t *);
int main(void) {
    uint64_t word = 41, result = 0;
    if (!vive_boundary(&word, 1, &result) || result != 42) return 1;
    return vive_boundary(NULL, 0, &result) || result != 42;
}
""")
        run(cc, "-O2", "-std=c11", "-pthread", "-I", RUNTIME, generated, caller, RUNTIME / "runtime.c", "-o", exe)
        run(exe)
        print("C caller read a result through a public wrapper with private frame scratch.")
    print("Private main/helper, branded host receiver and projected branded result rejected.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    binaries = parser.parse_args().bin_dir.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-frames-") as tmp:
        root = Path(tmp).resolve()
        (root / "crate.vive").write_text(CRATE)
        check_client(root, binaries)
        check_layouts(root, binaries)
        check_direct_calls(root, binaries)
        count = check_rejections(root, binaries)
        check_host(root, binaries)
    print(f"Third-party frame, private helper and drop preserving a caller-owned suffix passed; {count} clients rejected.")


if __name__ == "__main__":
    main()
