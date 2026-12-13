# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the sequential or forked FIFO progress check and its native witnesses on Linux."""
import argparse
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

here = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--core", type=Path, default=here.parent.parent.parent)
cli.add_argument("--lean", default=shutil.which("lean"))
cli.add_argument("--out", type=Path, required=True)
cli.add_argument("--group", action="store_true", help="exercise the forked-group progress policy")
args = cli.parse_args()
core = args.core.resolve()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=True)
lake = Path(args.lean).with_name("lake")
lean_path = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=core, text=True).strip()
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), lean_path]),
           LEAN_NUM_THREADS="1")
native = core / ".lake/build/bin/nativeC"
records = []


def record(label, argv, park=0, expect=0, timeout=60):
    argv = list(map(str, argv))
    start = time.time_ns()
    with subprocess.Popen(argv, cwd=core, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True) as child:
        row = dict(label=label, argv=argv, pid=child.pid, start_ns=start, cwd=str(core))
        stdout = stderr = ""
        try:
            if park:
                proc = Path("/proc") / str(child.pid)
                deadline = time.monotonic() + 10
                while child.poll() is None and time.monotonic() < deadline:
                    try:
                        waits = {int(task.name): (task / "wchan").read_text().strip()
                                 for task in (proc / "task").iterdir()}
                    except FileNotFoundError:
                        continue
                    if len(waits) == park and all("futex" in w for w in waits.values()):
                        row.update(wchan=waits[child.pid], tids=sorted(waits), wait_channels=waits)
                        break
                    time.sleep(0.005)
                else:
                    raise RuntimeError(f"{label}: no {park}-thread futex wait observed")
                child.terminate()
            stdout, stderr = child.communicate(timeout=timeout)
        finally:
            if child.poll() is None:
                child.kill()
                stdout, stderr = child.communicate()
            row.update(exit=child.returncode, end_ns=time.time_ns(), stdout=stdout, stderr=stderr)
            records.append(row)
            (out / "commands.json").write_text(json.dumps(records, indent=2) + "\n")
    assert child.returncode == expect, (label, row)
    return stdout, stderr


def screen(n, paths):
    stdout, _ = record(f"screen/{n}/{len(paths)}",
                       [args.lean, "--run", here / "Screen.lean", str(n), *paths])
    return dict(line.split("\t", 1) for line in stdout.splitlines())


def expected(actions):
    full = False
    for pc, action in enumerate(actions, 1):
        sends = action in ("send", "try-send")
        if sends == full:
            if not action.startswith("try-"):
                return f"wait at proc 0 pc {pc},"
            break
        full = sends
    return "bounded"


def corpus():
    root = out / "corpus"
    root.mkdir(exist_ok=True)
    cases = {}
    for size in range(5):
        for ops in itertools.product(("send", "recv", "try-send", "try-recv"), repeat=size):
            path = root / ("_".join(ops) + ".vive")
            body = "".join(f"  channel.{op} value else failed\n" for op in ops)
            failure = "failed:\n  channel.close-tx\n  channel.close-rx\n  return err\n" if ops else ""
            path.write_text("import std.channel\npub proc main in value @tx @rx ok value:word err value:word\n"
                            "  set value 11\n" + body +
                            "  channel.close-tx\n  channel.close-rx\n  return ok\n" + failure + "end\n")
            cases[str(path)] = expected(ops)
    results = screen(8, list(cases))
    assert results.keys() == cases.keys()
    for name, want in cases.items():
        assert results[name].startswith(want), (name, want, results[name])
    (out / "corpus.tsv").write_text("source\texpected\tobserved\n" + "".join(
        f"{Path(name).name}\t{want}\t{results[name]}\n" for name, want in cases.items()))
    return sum(s == "bounded" for s in cases.values()), sum(s != "bounded" for s in cases.values())


def native_cases(source, wait_flags, recover_flags):
    name = source.stem
    code, _ = record(f"emit/{name}", [native, "--observe", source])
    cfile = out / (name + ".c")
    cfile.write_text(code)
    refs = {}
    for label, flags, want in (("success", [], "ok"), ("recovery", recover_flags, "err")):
        stdout, _ = record(f"ref/{name}/{label}", [native, "reference", source, "--observe", *flags])
        refs[label] = json.loads(stdout)
        assert refs[label]["status"] == want
    _, message = record(f"ref/{name}/wait", [native, "reference", source, "--observe", *wait_flags], expect=1)
    assert "has not returned after 100000 steps" in message
    for cc, flags in (("clang-18", ["-O3"]),
                      ("gcc-13", ["-O1", "-g", "-fsanitize=address,undefined",
                                  "-fno-omit-frame-pointer", "-no-pie"])):
        binary = out / f"{name}-{cc}"
        record(f"build/{name}/{cc}", [cc, *flags, "-DVIVE_OBSERVE=1", "-std=c11", "-pthread",
               f"-I{core / 'runtime'}", cfile, core / "runtime/runtime.c", "-o", binary])
        for label, options in (("success", []), ("recovery", recover_flags)):
            stdout, _ = record(f"native/{name}/{cc}/{label}", [binary, *options])
            assert json.loads(stdout) == refs[label]
        record(f"park/{name}/{cc}", [binary, *wait_flags], park=1, expect=-15)


def emit_cases(paths, prior):
    def emit(label, n, path, expect=0):
        return record(f"required/{label}", [args.lean, "--run", here / "Screen.lean",
                      "emit", str(n), path], expect=expect)

    good = prior / "send-first.vive"
    sizes = {}
    for source in (good, paths[3], paths[6]):
        stock, _ = record(f"ordinary/{source.stem}", [native, "--observe", source])
        gated, _ = emit(source.stem, 16, source)
        assert stock == gated
        if source != good:
            continue
        for cc in ("clang-18", "gcc-13"):
            images = []
            for mode, code in (("ordinary", stock), ("required", gated)):
                unit = out / "send-first.c"
                unit.write_text(code)
                binary = out / f"send-first-{cc}-{mode}"
                record(f"link/{cc}/{mode}", [cc, "-O3", "-std=c11", "-DVIVE_OBSERVE=1", "-pthread",
                       f"-I{core / 'runtime'}", unit, core / "runtime/runtime.c", "-o", binary])
                images.append(binary.read_bytes())
                for label, flags, want in (("success", [], "ok"), ("refusal", ["--channel-io-error"], "err")):
                    stdout, _ = record(f"call/{cc}/{mode}/{label}", [binary, *flags])
                    assert json.loads(stdout)["status"] == want
            assert images[0] == images[1]
            sizes[cc] = len(images[0])
    (out / "native-sizes.json").write_text(json.dumps(sizes, indent=2) + "\n")

    for label, n, path, reason in (
        ("full", 16, paths[0], "wait at proc 0 pc 3"),
        ("denied", 16, paths[1], "wait at proc 0 pc 4"),
        ("busy", 16, paths[2], "inconclusive"),
        ("fork", 16, paths[7], "inconclusive"),
        ("fuel", 5, good, "inconclusive"),
        ("storage", 16, core / "bench/ieee/signed64/bits.vive", "outside the System progress profile"),
        ("invalid", 16, core / "examples/double-release.vive", "release")):
        stdout, stderr = emit(label, n, path, expect=1)
        assert not stdout and reason in stderr, (label, stdout, stderr)


record("toolchain", [args.lean, "--version"])
record("compiler-source", ["git", "rev-parse", "HEAD"])
record("policy-source", ["git", "-C", here, "rev-parse", "HEAD"])
record("proof", [args.lean, "-R", here, "-o", out / "Progress.olean", here / "Progress.lean"])
record("emit-proof", [args.lean, "-R", here, "-o", out / "Emit.olean", here / "Emit.lean"])
for module in ("Group", "GroupEmit"):
    record(module, [args.lean, "-R", here, "-o", out / (module + ".olean"), here / (module + ".lean")])
if args.group:
    from group_cases import suite
    record("unfair-control", [args.lean, "-R", here, here / "GroupControls.lean"])
    record("round-proof", [args.lean, "-R", here, "-o", out / "Rounds.olean", here / "Rounds.lean"])
    stdout, _ = record("round-policies", [args.lean, "--run", here / "RoundControls.lean"])
    (out / "round-policies.tsv").write_text(stdout)
    suite(core, here, out, args.lean, record)
    raise SystemExit(0)
prior = core / "design/protocol-obligations/fifo-wait"
paths = [here / name for name in ("branch-full.vive", "allocation-failure.vive", "busy.vive", "counted.vive")]
paths += [prior / "receive-first.vive", prior / "send-first.vive", core / "bench/native/channel-discard.vive",
          core / "bench/native/channel-stream.vive", core / "bench/native/vector-channel.vive"]
for n in (0, 1, 2, 3, 5, 6, 7, 8, 11, 12, 16):
    rows = screen(n, paths)
    for path, first, verdict in zip(paths, (3, 2, None, 8, 1, 6, 12, None, None),
                                    ("wait at proc 0 pc 3,", "wait at proc 0 pc 4,", None, "bounded",
                                     "wait at proc 0 pc 1,", "bounded", "bounded", None, None)):
        wanted = "inconclusive" if first is None or n < first else verdict
        assert rows[str(path)].startswith(wanted), (path, n, wanted, rows[str(path)])
bounded, waits = corpus()
native_cases(paths[0], ["--branch-false"], ["--branch-false", "--channel-io-error"])
native_cases(paths[1], ["--allocation-fails"], ["--allocation-fails", "--channel-io-error"])
emit_cases(paths, prior)
print(f"{bounded} bounded and {waits} reachable waits in the 341-program corpus; "
      f"99 focused bound decisions, four single-TID futex waits and eight native returns")
print("Three C outputs match the ordinary emitter, two complete host executables match, "
      "and seven refused emissions produce no C")

