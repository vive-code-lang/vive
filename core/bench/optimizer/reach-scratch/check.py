"""Check channel linkage across proven-empty and potentially live restores."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE / "bench"))
from native.check import Case, compile_native, run, verify


def rejected(backend, source, entry, reason):
    out = subprocess.run([backend, "export", source, entry, "vive_probe"], capture_output=True, text=True)
    assert out.returncode == 1 and not out.stdout and reason in out.stderr, out


def executable(backend, cc, work, source, cases):
    exe = work / source.stem
    compile_native(backend, cc, source, exe)
    for case in cases:
        native = json.loads(run([exe, *case.args], timeout=10))
        ref = json.loads(run([backend, "reference", source, *case.args], timeout=10))
        verify(case, native, ref)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path)
    args = parser.parse_args()
    if args.backend:
        backend = args.backend.resolve()
    else:
        run(["lake", "build", "nativeC"])
        backend = CORE / ".lake/build/bin/nativeC"
    cc = os.environ.get("CC", "clang")
    with tempfile.TemporaryDirectory(prefix="vive-reach-scratch-") as tmp:
        work = Path(tmp)
        incoming = HERE / "incoming.vive"
        cascade = HERE / "cascade.vive"
        executable(backend, cc, work, incoming, [Case(incoming, (), "ok", {1: 75}, {0: 1}),
                    Case(incoming, ("--branch-false",), "ok", {1: 19}, {0: 1})])
        executable(backend, cc, work, cascade, [Case(cascade, (), "ok", {1: 0}, {0: 1}),
                   Case(cascade, ("--branch-false",), "ok", {1: 85}, {0: 1}),
                   Case(cascade, ("--allocation-fails",), "err", {}, {})])
        rejected(backend, incoming, "maybe", "cannot call library operations (channel)")
        rejected(backend, cascade, "seeded_cascade", "cannot call library operations (channel)")
        rejected(backend, HERE / "invalid.vive", "invalid", "primitive requires different input slots or permissions")

        # The remaining executables and direct exports need no channel adapter.
        (work / "channel.h").write_text('#error "dead channel dependency"\n')
        empty = HERE / "empty.vive"
        executable(backend, cc, work, empty, [Case(empty, (), "ok", {1: 0}, {0: 1}),
                   Case(empty, ("--allocation-fails",), "err", {}, {})])

        # Exporting probe enters it directly with a fresh owner. Calling it from
        # maybe in this same file can instead pass the saved word on its owner.
        (work / "driver.c").write_text('''#include "runtime.h"
bool vive_probe(const uint64_t *, size_t, uint64_t *);
int main(void) {
    uint64_t x = 39, result = 0;
    return !vive_probe(&x, 1, &result) || result != x || !vive_probe(NULL, 0, &result) || result != 19;
}
''')
        for source, entry in [(incoming, "probe"), (cascade, "cascade")]:
            (work / "export.c").write_text(run([backend, "export", source, entry, "vive_probe"]))
            run([cc, "-std=c11", "-O2", "-pthread", f"-I{CORE / 'runtime'}", work / "export.c",
                 work / "driver.c", CORE / "runtime/runtime.c", "-o", work / "export"])
            run([work / "export"])
        print("Seven native runs matched Core. Both direct exports passed both buffer sizes. "
              "Both seeded callers and the ill-typed restore were rejected.")


if __name__ == "__main__":
    main()
