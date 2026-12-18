"""Check ordinary failure propagation, staged cleanup and uncatchable callee faults."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
NATIVE = CORE / ".lake/build/bin/nativeC"
SOURCE = (HERE / "propagate.vive").read_text()
DRIVER = '''#include <assert.h>
#include <stdlib.h>
static unsigned acquired, released, refuse_nth;
static void *acquire(size_t n) {
    if (refuse_nth && !--refuse_nth) return NULL;
    void *p = malloc(n);
    acquired += p != NULL;
    return p;
}
static void release(void *p) { released += p != NULL; free(p); }
#define VV_MALLOC acquire
#define VV_FREE release
#include "generated.c"
int main(void) {
    uint64_t result = 105;
    assert(vive_host(6, &result) && result == 13);
    assert(vive_host(0, &result) && result == 99 && acquired == 0);
    assert(vive_host(1, &result) && result == 17 && acquired == 1 && released == 1);
    assert(!vive_host(2, &result) && result == 17 && acquired == 2 && released == 2);
    assert(vive_host(3, &result) && result == 99 && acquired == 3 && released == 3);
    assert(vive_host(4, &result) && result == 12 && acquired == 5 && released == 5);
    assert(vive_host(5, &result) && result == 99 && acquired == 7 && released == 7);
    refuse_nth = 2;
    assert(vive_host(4, &result) && result == 99 && acquired == 8 && released == 8);
}
'''


def long_refusal_chain(path):
    # Every guard joins the same refusal exit. Only the last one can reject
    # the second input. Both slot checking and SSA must handle the full chain.
    path.write_text("pub proc count in val x:word out?:word ok = out err =\n"
                    "  locals s:word\n  set s x\n"
                    + "  le s 32767 ?\n  add s s 1\n" * 16384
                    + "  set out s\n  return ok\nend\n")
    for x, result in [(16384, 32768), (16385, None)]:
        run = subprocess.check_output([NATIVE, "reference", path, "count", str(x)])
        assert json.loads(run) == {"status": "ok" if result is not None else "err", "result": result}, run


def main():
    with TemporaryDirectory() as temp:
        work = Path(temp)
        path = work / "propagate.vive"
        path.write_text(SOURCE)
        for mode, expected in [(0, 99), (1, 17), (2, None), (3, 99), (4, 12), (5, 99), (6, 13)]:
            run = subprocess.run([NATIVE, "reference", path, "host", str(mode)], text=True, capture_output=True)
            if expected is None:
                line = SOURCE.splitlines().index("  fault") + 1
                message = f"{path}:{line}: fault in procedure 'acquire'"
                assert run.returncode and run.stderr.rstrip().endswith(message), run
            else:
                assert json.loads(run.stdout) == {"status": "ok", "result": expected}, run
        with (work / "generated.c").open("w") as out:
            subprocess.run([NATIVE, "export", path, "host", "vive_host"], stdout=out, check=True)
        (work / "host.c").write_text(DRIVER)
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", CORE / "runtime", work / "host.c",
                        "-o", work / "host"], check=True)
        subprocess.run([work / "host"], check=True)
        for old, new, failing_line, error in [
            ("call acquire mode owned ?", "call acquire mode owned -> joined\njoined:\n  return err",
             "return err", "'owned' at join. The slot is live on one path and vacant on another"),
            ("owner.load result owned 0 else cleanup", "owner.load result owned 0 ?", "owner.load result owned 0 ?",
             "'owned' must be vacant when procedure 'work' propagates refusal"),
            ("ok = result err =", "ok = result err = result", "call acquire mode owned ?", "'result' is not definitely live"),
            ("return n +% 1", "guard n != 0\n  return n +% 1", "other := next_entry(n)",
             "'left' must be vacant when procedure 'adjacent' propagates refusal"),
            ("move temp out", "move temp out ?", "move temp out ?", "infallible operation cannot branch"),
            ("return ok\nexplode:\n  fault", "return ok\nexplode:\n  lt mode 3 ?", "lt mode 3 ?", "falls off the end"),
        ]:
            bad = SOURCE.replace(old, new, 1)
            path.write_text(bad)
            line = next(i for i, s in enumerate(bad.splitlines(), 1) if s.strip() == failing_line)
            run = subprocess.run([NATIVE.parent / "vive", "check", path], capture_output=True, text=True)
            assert run.returncode and f"{path}:{line}:" in run.stderr and error in run.stderr, run.stderr
        long_refusal_chain(path)
    print("propagated refusal through 16384 guards, owner transfer/drop, fault unwinding "
          "and six source-located rejections passed")


if __name__ == "__main__":
    main()
