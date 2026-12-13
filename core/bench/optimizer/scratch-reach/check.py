"""Compare scratch reachability with raw execution and checked buffer exports."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE / "bench"))
from native.check import Case, run, verify
from optimizer.scratch.check import calls_made, compile_native


def cases():
    p = HERE / "backedge.vive"
    for flags, tag in [((), 1), (("--branch-false",), 2)]:
        yield Case(p, flags, "ok", {1: 22, 2: 11, 3: 1, 4: tag}, {})
    p = HERE / "merge.vive"
    for flags, status, word in [((), "ok", 74), (("--branch-false",), "err", 19)]:
        for extra, births in [((), {0: 1}), (("--allocation-fails",), {})]:
            yield Case(p, flags + extra, status, {1: word, 3: 91}, births)
    yield Case(HERE / "reentry.vive", (), "ok", {2: 77, 3: 1}, {})
    moved = HERE.parent / "scratch/fixtures/reverse-move.vive"
    yield Case(moved, (), "ok", {0: 23, 1: 17}, {}, banks=(1, 0))
    yield Case(HERE / "cleanup.vive", (), "ok", {1: 19}, {0: 1})
    yield Case(HERE / "cleanup.vive", ("--allocation-fails",), "err", {}, {})


def execute(exe, args=()):
    result = subprocess.run([exe, *args], capture_output=True, text=True, check=True, timeout=10)
    calls_made(result)
    return result.stdout


def rejects(backend, source, name):
    out = subprocess.run([backend, "export", source, name, "vive_test"], capture_output=True, text=True)
    assert out.returncode == 1 and not out.stdout and "cannot call library operations (channel)" in out.stderr, out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path)
    parser.add_argument("--runtime", type=Path, default=CORE / "runtime")
    parser.add_argument("--baseline", action="store_true", help="expect exports rejected by the previous planner")
    opts = parser.parse_args()
    if opts.backend:
        backend = opts.backend.resolve()
    else:
        run(["lake", "build", "nativeC"])
        backend = CORE / ".lake/build/bin/nativeC"
    runtime = opts.runtime.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-scratch-reach-") as tmp:
        work = Path(tmp)
        source = HERE / "exports.vive"
        for observe in (False, True):
            exe = compile_native(backend, runtime, work, [source], observe)
            output = execute(exe)
            if observe:
                actual = json.loads(output)
                assert actual == json.loads(run([backend, "reference", source]))
                assert actual["rows"][2]["saved"] == [73] and actual["rows"][0]["receipts"] == [0]

        checks = list(cases())
        for path in dict.fromkeys(case.source for case in checks):
            if not opts.baseline and path.name == "cleanup.vive":
                (work / "channel.h").write_text('#error "dead channel dependency"\n')
            exe = compile_native(backend, runtime, work, [path], True)
            for case in (c for c in checks if c.source == path):
                native = json.loads(execute(exe, case.args))
                reference = json.loads(run([backend, "reference", path, *case.args]))
                verify(case, native, reference)

        rejects(backend, source, "conditional")
        driver = work / "host.c"
        driver.write_text('''#include "runtime.h"
bool vive_test(const uint64_t *, size_t, uint64_t *);
int main(void) {
    uint64_t word = 9, result = 0;
    if (!vive_test(&word, 1, &result) || result != PRESENT) return 1;
    vv_rt_branch = false;
    return !vive_test(&word, 1, &result) || result != ABSENT;
}
''')
        for name, hit, miss in [("before_save", 23, 23), ("cycle", 17, 17), ("failed_restore", 71, 29)]:
            if opts.baseline:
                rejects(backend, source, name)
                continue
            for observe in (False, True):
                exe = compile_native(backend, runtime, work, ["export", source, name, "vive_test"], observe,
                                     extra=[driver, f"-DPRESENT={hit}", f"-DABSENT={miss}"])
                execute(exe)
        print(f"{len(checks)} control-flow traces matched Core. All calls balanced allocations and frees.")


if __name__ == "__main__":
    main()
