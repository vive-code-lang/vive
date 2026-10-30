"""Exercise a live read across disjoint edits, reversals and a nested split."""
import json
import os
from itertools import product
from pathlib import Path
import subprocess
import sys

from check_bound_chunks import run

HERE = Path(__file__).resolve().parent
MAX = (1 << 64) - 1


def expected(mode, cut, direction, index, halt):
    words = [9, 11, 3, 4]
    accepted = False
    if cut <= len(words):
        left, right = words[:cut], words[cut:]
        source, dest = (right, left) if direction else (left, right)
        if mode == "reverse":
            dest.reverse()
        offset = 1 if mode == "nested" else 0
        if index < len(source) and offset + index < len(dest):
            dest[offset + index] = source[index]
            accepted = not halt
        words = left + right
    image = int(accepted)
    for value in reversed(words):
        image = image * 100 + value
    return image


def check(core, out):
    out.mkdir()
    bins = core / ".lake/build/bin"
    original = (HERE / "sibling.vive").read_text()
    nested = ("private proc nested in a:mutslice<word> b:mutslice<word> v:slice<word> "
              "i:word h:word ok = err =\n  call copy_one b v i h ?\n  return ok\nend\n")
    programs = {"edit": original, "reverse": original, "nested": original + "\n" + nested}
    for side in ("left", "right"):
        call = "  call copy_one " + side
        programs["reverse"] = programs["reverse"].replace(call, f"  slice.reverse {side} else refused\n" + call)
        programs["nested"] = programs["nested"].replace(call, "  split.call nested " + side + " 1")

    cases = list(product((0, 1, 2, 3, 4, 5, MAX), (0, 1), (0, 1, 2, 4, MAX), (0, 1)))
    tape = "".join(" ".join(map(str, case)) + "\n" for case in cases)
    driver = out / "driver.c"
    driver.write_text('''#include <inttypes.h>
#include <stdio.h>
#include "unit.c"
int main(void) {
    uint64_t cut, direction, index, halt, image;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &cut, &direction, &index, &halt) == 4) {
        if (!vive_sibling(cut, direction, index, halt, &image)) return 1;
        printf("%" PRIu64 "\\n", image);
    }
    return 0;
}
''')
    for mode, source in programs.items():
        path = out / f"{mode}.vive"
        path.write_text(source)
        run([bins / "vive", "check", path])
        unit = run([bins / "nativeC", "export", path, "sibling_case", "vive_sibling"])
        (out / "unit.c").write_text(unit)
        answers = [expected(mode, *case) for case in cases]
        for profile, flags in [("release", ["-O3"]), ("fatal", ["-O2", "-fsanitize=address,undefined",
                                                               "-fno-sanitize-recover=all"])]:
            exe = out / f"{mode}-{profile}"
            run([os.environ["CC"], *flags, "-std=c11", "-I", core / "runtime", driver, "-o", exe])
            got = list(map(int, run([exe], tape).splitlines()))
            assert got == answers, [(case, a, b) for case, a, b in zip(cases, answers, got) if a != b][:3]
        with (out / f"{mode}.tsv").open("w") as raw:
            for case, value in zip(cases, answers):
                observed = json.loads(run([bins / "nativeC", "reference", path, "sibling_case", *map(str, case)]))
                assert observed == {"status": "ok", "result": value}, (case, observed, value)
                print(*case, value, file=raw, sep="\t")

    for mode, source in programs.items():
        path = out / f"overlap-{mode}.vive"
        path.write_text(source.replace("slice.view view left", "slice.view view right"))
        for args in ([bins/"vive","check",path], [bins/"nativeC","export",path,"sibling_case","vive_sibling"]):
            result = subprocess.run(args, capture_output=True, text=True)
            assert result.returncode == 1 and "has a live read" in result.stderr, result.stderr
    print(f"{len(programs) * len(cases)} reference, {2 * len(programs) * len(cases)} native histories, "
          f"{len(programs)} rejected overlaps checked at both entries")


if __name__ == "__main__":
    check(*(Path(arg).resolve() for arg in sys.argv[1:]))
