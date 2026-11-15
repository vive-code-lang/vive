"""Run the frozen scalar pair through Core Reference and both native C interfaces."""
import argparse
import errno
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
ROOT = HERE.parents[4]
CORE = ROOT / "core"
BIN = CORE / ".lake/build/bin"
ACTOR = CORE / "bench/concurrency"
REFERENCE = ROOT / "surface/tests/host-ordering/HostReference.lean"


def run(argv, *, cwd=ROOT, env=None):
    result = subprocess.run(list(map(str, argv)), cwd=cwd, env=env, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        if result.stdout:
            print(result.stdout, file=sys.stderr, end="")
        raise SystemExit(result.returncode if result.returncode > 0 else 128 - result.returncode)
    return result.stdout


def check_row(name, expected, observed):
    if observed != expected:
        raise ValueError(f"{name}: expected {expected!r}, observed {observed!r}")


def check_reference(cases, program, lake):
    tape = program.with_suffix(".json")
    tape.write_text(json.dumps([
        dict(id=c["id"], procedure="surface_export", inputs=[dict(kind="word", value=x) for x in c["inputs"]])
        for c in cases]))
    observed = json.loads(run([lake, "env", "lean", "--run", REFERENCE, program, tape], cwd=CORE))
    for case, row in zip(cases, observed, strict=True):
        expected = case["expected"]
        check_row(case["id"], (case["id"], expected["native_ok"], expected["words"],
                               expected["reference_elements_held"]),
                  (row["id"], row["ok"], row["words"], row["elements_held"]))


def check_native(cases, denied, candidate, work, cc):
    sdk, pointer = work / "sdk", work / "pointer.c"
    count = 0
    trials = [(case, "admit", case["expected"]) for case in cases]
    for case in denied:
        # The sequential control keeps the ordinary result when its host denies new threads.
        ordinary = next(c for c in cases if c["inputs"] == case["inputs"])
        trials.append((case, "refuse", (case if candidate else ordinary)["expected"]))
    for abi, flags in (("pointer", [pointer, "-I", CORE / "runtime"]),
                       ("value_root", ["-DVALUE_ROOT", "-I", sdk, "-L", sdk,
                                       "-Wl,-rpath," + str(sdk), "-lvive"])):
        host = work / abi
        run([cc, "-std=c11", "-O2", "-pthread", "-Wl,--export-dynamic", "-I", ACTOR,
             ACTOR / "linux_launch_actor.c", HERE / "host.c", *flags, "-ldl", "-o", host])
        for case, policy, expected in trials:
            sent = candidate and case["id"] != "raw-input-contract-refusal-before-launch"
            started = int(sent and policy == "admit")
            status = errno.EAGAIN if sent and not started else 0
            counters = [int(sent), started, started, started, started, status]
            outputs = expected.get(abi + "_words", expected["words"])
            got = list(map(int, run([host, policy, *case["inputs"]]).split()))
            check_row(f"{case['id']}/{abi}/{policy}", [int(expected["native_ok"]), *outputs, *counters], got)
            count += 1
    return count


def mixed_cohorts():
    packet = PACKET.parent / "result-workers/mixed"
    for entry, examples in json.loads((packet / "cases.json").read_text()).items():
        cases = []
        for name, inputs, payload in examples:
            ok = payload is not None
            words = [0, payload] if ok else []
            cases.append(dict(id=name, inputs=inputs, expected=dict(
                native_ok=ok, words=words, reference_elements_held=0,
                pointer_words=words if ok else [987654321, 987654322],
                value_root_words=words if ok else [0, 0])))
        refused = dict(cases[0], expected=dict(native_ok=True, words=[1, 0]))
        yield entry, packet / "source.vive", entry, cases, [refused]


def scalar_cohorts(candidate):
    packet = json.loads((PACKET / "CASES.json").read_text())
    ordered = json.loads((PACKET / "ORDERED.json").read_text())
    for name, fixture, cases, denied in [
        ("run", packet["source"], packet["cases"], packet["native_only_controls"]),
        ("ordered", ordered["source"], [ordered["case"]], []),
    ]:
        path = PACKET / fixture if candidate else HERE / "synchronous.vive"
        yield name, path, packet["entry"] if candidate else name, cases, denied


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("synchronous", "candidate", "mixed"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    if not sys.platform.startswith("linux"):
        parser.error("the ELF client and real pthread refusal require Linux")
    candidate = args.mode != "synchronous"
    cohorts = mixed_cohorts() if args.mode == "mixed" else scalar_cohorts(candidate)
    with tempfile.TemporaryDirectory(prefix="vive-scalar-pair-") as temp:
        for name, path, entry, cases, denied in cohorts:
            for calls in ("inline", "shared"):
                work = Path(temp) / name / calls
                work.mkdir(parents=True)
                options = [path, "--entry", entry, "--calls", calls]
                program, sdk, pointer = work / "program.vive", work / "sdk", work / "pointer.c"
                run([ROOT / "surface/vive", "emit-core-export", *options, "--output", program])
                run([BIN / "vive", "check", program])
                check_reference(cases, program, args.lake)
                run([ROOT / "surface/vive", "build-lib", *options, "--output", sdk],
                    env=dict(os.environ, CC=args.cc))
                pointer.write_text(run([BIN / "nativeC", "export", program, "surface_export", "vive_pointer"]))
                count = check_native(cases, denied, candidate, work, args.cc)
                print(f"{args.mode} {name} {calls}: {len(cases)} Reference, {count} native calls", flush=True)


if __name__ == "__main__":
    main()
