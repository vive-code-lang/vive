"""Compare grouped byte maps against ordered writes into the same backing."""
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
check = runpy.run_path(str(HERE.parent / "fixed_byte_reads.py"))["check"]


def cases():
    for name in ("add_shifted", "read_written"):
        for displacement in (0, 1, 15, 16, 32, 64):
            for count in (0, 1, 15, 16, 17, 31, 32, 48, 64, 65):
                for reject in (0, 17, 64):
                    before = bytearray((i * 11 + 5) % 128 for i in range(64))
                    if reject < len(before):
                        before[reject] = 255
                    after = before.copy()
                    last = 999
                    for i in range(count):
                        dst = i + displacement
                        if i >= len(after) or dst >= len(after) or after[i] == 255:
                            result = None
                            break
                        after[dst] = after[i] + 1
                        last = after[i]
                    else:
                        result = last if name == "read_written" else count
                    yield name, bytes(before), displacement, count, result, bytes(after)


def entry_checks(compiler, cc, work):
    samples = [
        (CORE.parent / "ports/defradb/regolith_lz4/expand.vive", "expand_match",
         "0, n, 3", "next == n + 3 && bytes[n + 2] == bytes[(n - 1) % 3]"),
        (HERE / "overlap.vive", "add_shifted", "1, n", "next == n && bytes[n] == n + 3"),
    ]
    for source, name, arguments, completed in samples:
        generated = subprocess.check_output(
            [compiler, "export", source, name, "vive_entry"], text=True)
        unit = work / "entry.c"
        unit.write_text('''#include "vive_core.h"
static unsigned checks;
static bool observe(const void *a, size_t n, const void *b, size_t m) {
    ++checks;
    return vv_byte_ranges_overlap(a, n, b, m);
}
#define vv_byte_ranges_overlap observe
''' + generated + f'''
int main(void) {{
    unsigned first = 0;
    for (size_t n = 16; n <= 128; n *= 2) {{
        uint8_t bytes[131] = {{3, 5, 7}};
        uint64_t next = 0;
        checks = 0;
        if (!vive_entry(bytes, n + 3, {arguments}, &next) || !({completed})) return 1;
        if (n == 16) first = checks;
        if (checks != first) return 2;
    }}
    return 0;
}}
''')
        exe = work / "entry"
        subprocess.run([cc, "-std=c11", "-O3", "-I", CORE / "runtime", unit, "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="vive-overlapping-lanes-") as tmp:
        cc = os.environ.get("CC", "cc")
        check(CORE, cc, Path(tmp), HERE / "overlap.vive", list(cases()))
        entry_checks(CORE / ".lake/build/bin/nativeC", cc, Path(tmp))
