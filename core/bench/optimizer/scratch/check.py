"""Exercise scratch effects through frame cuts, recursion, row swaps and export."""

import argparse
import collections
import json
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
ALLOCATORS = ("malloc", "calloc", "free")
SCRATCH_CALLS = ("vv_rt_restore", "vv_rt_forget_saved", "vv_rt_dispose")


def trace_calls(names):
    return '#include "calls.h"\n' + "".join(f"#define {name} probe_{name}\n" for name in names)


def compile_native(backend, runtime, work, args, observe, *, extra=()):
    generated = work / "generated.c"
    generated.write_text(trace_calls(ALLOCATORS + SCRATCH_CALLS) +
                         subprocess.check_output([backend, *args], text=True))
    traced_runtime = work / "traced-runtime.c"
    traced_runtime.write_text(trace_calls(ALLOCATORS) + '#include "runtime.c"\n')
    exe = work / "program"
    subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-pthread",
                    f"-I{runtime}", f"-I{HERE}", f"-DVIVE_OBSERVE={int(observe)}", generated,
                    traced_runtime, HERE / "calls.c", *extra, "-o", exe], check=True)
    return exe


def calls_made(run):
    calls = collections.Counter(run.stderr.splitlines())
    assert calls["malloc"] + calls["calloc"] == calls["free"], calls
    return calls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=CORE / "runtime")
    parser.add_argument("--baseline", action="store_true", help="report calls from the old compiler")
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-scratch-") as tmp:
        work = Path(tmp)
        for name, variants in [("uncalled-save", [[], ["--allocation-fails"]]),
                               ("reverse-move", [[]]),
                               ("nested", [[], ["--branch-false"]])]:
            source = HERE / "fixtures" / f"{name}.vive"
            for observe in (True, False):
                exe = compile_native(opts.backend, opts.runtime, work, [source], observe)
                for flags in variants:
                    ref = json.loads(subprocess.check_output([opts.backend, "reference", source, *flags]))
                    run = subprocess.run([exe, *flags], capture_output=True, text=True, timeout=10)
                    calls = calls_made(run)
                    if observe:
                        assert run.returncode == 0 and json.loads(run.stdout) == ref, (name, run)
                        continue
                    assert run.returncode == (ref["status"] != "ok"), (name, run)
                    if name == "nested":
                        if opts.baseline:
                            assert calls["malloc"] == 2, calls
                        else:
                            assert not calls["restore 0"] and not calls["forget 4"], calls
                    elif name == "uncalled-save" and not opts.baseline:
                        assert not any(c.startswith(("restore", "forget", "dispose")) for c in calls), calls
                    print(name, " ".join(flags), dict(calls))

        driver = work / "export.c"
        driver.write_text('''#include "runtime.h"
bool vive_test(const uint64_t *, size_t, uint64_t *);
int main(int argc, char **argv) {
    uint64_t x = 17, result = 0;
    size_t count = argc == 1;
    bool ok = vive_test(&x, count, &result);
    return ok != (count != 0) || result != (count ? 18 : 0);
}
''')
        exports = [(CORE / "bench/native/export-buffer.vive", "bump_first", []),
                   (HERE / "fixtures/export-saved.vive", "bump_saved", [0, 2])]
        for source, name, saved in exports:
            for observe in (True, False):
                exe = compile_native(opts.backend, opts.runtime, work,
                                     ["export", source, name, "vive_test"], observe, extra=[driver])
                for args in ([], ["empty"]):
                    run = subprocess.run([exe, *args], capture_output=True, text=True, check=True)
                    calls = calls_made(run)
                    # The control really leaves the two stacks live across return.
                    # Future native lowering may remove some allocations entirely.
                    if opts.baseline:
                        assert calls["malloc"] == len(saved) + int(observe), calls
                        assert calls["calloc"] == int(not args), calls
                    if not opts.baseline and not observe:
                        touched = {int(c.split()[1]) for c in calls if c.startswith(("forget ", "dispose "))}
                        assert touched <= set(saved), calls
                    print(name, "observed" if observe else "production", " ".join(args), dict(calls))


if __name__ == "__main__":
    main()
