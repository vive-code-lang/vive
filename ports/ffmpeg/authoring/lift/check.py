"""Exercise C promotions at type boundaries and reject an effectful callee."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from scalar import lift

SOURCE = """#include <stdint.h>
static uint32_t low_shift(int8_t a, uint16_t b) {
    return (uint8_t)(a + b) >> 1;
}
static uint32_t mix(int8_t a, uint16_t b, uint32_t u) {
    if ((int32_t)(u + b) < a)
        return (int8_t)(u >> (b & 31)) + (uint32_t)b;
    return low_shift(a, b) ^ (uint32_t)(((int16_t)b) >> 3);
}
static int state;
static int change(int increment) { return state += increment; }
static int effectful(int x) { return change(x); }
"""

DRIVER = """#include "input.h"
#include <stdbool.h>
bool vive_mix(uint64_t, uint64_t, uint64_t, uint64_t *);
int main(void) {
    const uint32_t u[] = {0, 127, 128, 255, 65535, 0x7fffffff, 0x80000000, UINT32_MAX};
    for (int a = -128; a <= 127; a++)
        for (int b = 0; b <= UINT16_MAX; b += 257)
            for (unsigned k = 0; k < sizeof(u) / sizeof(*u); k++) {
                uint64_t out;
                if (!vive_mix(a, b, u[k], &out) || mix(a, b, u[k]) != out)
                    return 1;
            }
    return 0;
}
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=Path(__file__).resolve().parents[4] / "core")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        header = out / "input.h"
        header.write_text(SOURCE)
        try:
            lift(header, [("effectful", "effectful")], "", args.cc, [])
        except ValueError as error:
            if "change: unsupported" not in str(error):
                raise
        else:
            raise AssertionError("accepted a write to global state")
        module = out / "mix.vive"
        module.write_text(lift(header, [("mix", "mix")], "", args.cc, []))
        subprocess.run([args.core / ".lake/build/bin/nativeC", "export-many", module, out,
                        "mix", "vive_mix"], check=True)
        driver = out / "driver.c"
        driver.write_text(DRIVER)
        subprocess.run([args.cc, "-O2", "-I", args.core / "runtime", out / "vive_mix.c", driver,
                        "-o", out / "check"], check=True)
        subprocess.run([out / "check"], check=True)
    print("524288 mixed-width comparisons matched; transitive global write rejected")
