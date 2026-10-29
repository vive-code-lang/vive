"""Run the checked lexical read client against its scripted receipt provider."""
import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
MAX = 2**64 - 1


def run(args, **kwargs):
    return subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE, **kwargs).stdout


def prepare(out):
    provider = HERE.parent / "owned-read/protocol.vive"
    (out / "provider.vive").write_text(provider.read_text() + (HERE / "fixture.vive.in").read_text())
    (out / "client.vive").write_text("import provider.vive\n" + (HERE / "finish.vive.in").read_text())
    entry = out / "entry.vive"
    entry.write_text("import provider.vive\nimport client.vive\n" + (HERE / "entry.vive.in").read_text())
    return entry


def outcome(gen, target, ack):
    if target != gen:
        return [0, 99, gen, ack]
    if ack != gen:
        return [1, 0, gen, 0]
    if gen < MAX:
        return [2, 0, gen + 1, 0]
    return [3, 0, 0, 0]


def live_inputs(gen, target, ack):
    kind, *_ = outcome(gen, target, ack)
    branch = ["on_pending", "on_late", "on_ready", "on_retired"][kind]
    roles = [f"both=read({gen},99) ack=receipt({ack})", f"data=buffer(0) late=phase({gen})",
             f"data=buffer(0) next=phase({gen + 1})", "data=buffer(0)"][kind]
    return f"{branch} slot=slice(0,0) {roles}"


def check_reference(core, out, rows, lean):
    env = {**os.environ, "LEAN_PATH": str(core / ".lake/build/lib/lean")}
    proofs = run([lean, "--run", HERE / "Custody.lean", out / "entry.vive"], env=env)
    (out / "custody.txt").write_text(proofs)
    result = run([lean, "--run", HERE / "Trace.lean", out / "entry.vive"], env=env)
    (out / "reference.tsv").write_text(result)
    for inputs, line in zip(rows, result.splitlines(), strict=True):
        gen, target, ack, deny = inputs
        edge = "-" if deny else live_inputs(gen, target, ack)
        words = "" if deny else " ".join(map(str, outcome(gen, target, ack)))
        expected = [*map(str, inputs), edge, "false" if deny else "true", words, "1", "0"]
        assert line.split("\t") == expected, (inputs, line)


def check_refusals(vive, out):
    code = (out / "client.vive").read_text()
    changes = {
        "missing_ack": (" ack:Receipt<Ack>@slot", " ack?:Receipt<Ack>@slot", "'ack'"),
        "joined_before_settlement": ("call on_late slot data late kind payload identity receipt -> observed refused",
                                     "jump reusable", "'next'"),
        "reuse_before_ack": ("call on_late slot data late kind payload identity receipt -> observed refused",
                             "call recycle slot late next -> reusable retired", "Settled"),
    }
    errors = {}
    for name, (before, after, diagnostic) in changes.items():
        assert code.count(before) == 1
        source = out / f"{name}.vive"
        source.write_text(code.replace(before, after))
        check = subprocess.run([vive, "check", source], text=True, capture_output=True)
        assert check.returncode != 0 and diagnostic in check.stderr, (name, check.stderr)
        errors[name] = check.stderr.strip()
    (out / "refusals.json").write_text(json.dumps(errors, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path, help="Core checkout containing built vive and nativeC")
    parser.add_argument("out", type=Path)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    core, out = args.core.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    entry = prepare(out)
    bins = core / ".lake/build/bin"
    admission = run([bins / "vive", "check", entry]).strip()
    generated = run([bins / "nativeC", "export", entry, "probe", "vive_finish_probe"])
    (out / "generated.c").write_text(generated)
    flags = ["-std=c11", "-O2", "-I", core / "runtime", "-I", out]
    if args.sanitize:
        flags.extend(["-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])
    run([args.cc, *flags, HERE / "host.c", "-o", out / "host"])
    rows = []
    for gen in [0, 9, 2**32, MAX - 1, MAX]:
        wrong = (gen + 1) % (MAX + 1)
        rows.extend(itertools.product([gen], [gen, wrong], [gen, wrong], [0, 1]))
    inputs = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    results = run([out / "host"], input=inputs)
    (out / "inputs.tsv").write_text(inputs)
    (out / "native.tsv").write_text(results)
    for (gen, target, ack, deny), row in zip(rows, results.splitlines(), strict=True):
        fields = outcome(gen, target, ack)
        want = [0, 29, 29, 29, 29, 1, 0, 0] if deny else [1, *fields, 1, 1, fields[1]]
        assert list(map(int, row.split())) == want, (gen, target, ack, deny, row)
    check_reference(core, out, rows, args.lean)
    check_refusals(bins / "vive", out)
    result = {"admission": admission, "ordinary": len(rows) // 2, "denied": len(rows) // 2,
              "reference": len(rows), "generated_c_bytes": len(generated.encode())}
    (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
