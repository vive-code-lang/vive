"""Compare native table lookup and outside-domain execution with checked source."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MAX = (1 << 64) - 1
HOST = r'''
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
bool vive_query(uint64_t, uint64_t, uint64_t *);
int main(void) {
    uint64_t x, mode;
    while (scanf("%" SCNu64 " %" SCNu64, &x, &mode) == 2) {
        uint64_t result = UINT64_MAX;
        bool ok = vive_query(x, mode, &result);
        printf("%d %" PRIu64 "\n", ok, result);
    }
}
'''


def expected(x, mode):
    if mode == 0:
        if x == 5:
            return None
        if x == 4:
            return 1091
        return (x + (249 if x < 4 else 1000)) & MAX
    return ((x + 500) & MAX, (x + 4294901760) & MAX, MAX - x, x, x)[mode - 1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    native = args.bin_dir / "nativeC"
    fixture = HERE / "native.vive"
    cases = [(x, mode) for mode in range(6) for x in (*range(9), MAX)]
    with tempfile.TemporaryDirectory() as folder:
        temp = Path(folder)
        unit = temp / "query.c"
        with unit.open("w") as f:
            subprocess.run([native, "export", fixture, "query", "vive_query"], stdout=f, check=True)
        batch = temp / "batch"
        subprocess.run([native, "export-many", fixture, batch, "query", "vive_query", "query", "vive_second_query"],
                       check=True)
        assert (batch / "vive_query.c").read_bytes() == unit.read_bytes()
        second = subprocess.check_output([native, "export", fixture, "query", "vive_second_query"])
        assert (batch / "vive_second_query.c").read_bytes() == second
        (temp / "host.c").write_text(HOST)
        flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
        host = temp / "host"
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", *flags, "-I", CORE / "runtime",
                        unit, temp / "host.c", "-o", host], check=True)
        rows = subprocess.check_output([host], text=True, input="".join(f"{x} {m}\n" for x, m in cases)).splitlines()
        for (x, mode), row in zip(cases, rows, strict=True):
            want = expected(x, mode)
            assert row == (f"0 {MAX}" if want is None else f"1 {want}"), (x, mode, row, want)
            ref = subprocess.run([native, "reference", fixture, "query", str(x), str(mode)],
                                 capture_output=True, text=True)
            if want is None:
                assert ref.returncode and "fault" in ref.stderr, ref.stderr
            else:
                assert ref.returncode == 0 and json.loads(ref.stdout) == {"status": "ok", "result": want}, ref

        source = fixture.read_text()
        for replacement, error in (("return err", "refused"), ("fault", "fault"), ("set x 256\n  return ok", "u8")):
            path = temp / "invalid.vive"
            path.write_text(source.replace("add x x 249\n  return ok",
                                           "eq x 2 -> invalid keep\ninvalid:\n  " + replacement + "\nkeep:\n  return ok"))
            result = subprocess.run([native, "export", path, "query", "vive_query"], text=True, capture_output=True)
            assert result.returncode and "'narrow'[2]" in result.stderr and error in result.stderr, result.stderr
            failed = subprocess.run([native, "export-many", path, temp / "failed",
                                     "query", "vive_query", "unknown", "vive_missing"], text=True, capture_output=True)
            assert (failed.returncode, failed.stderr) == (result.returncode, result.stderr)
            assert not (temp / "failed").exists()
    print(f"native: {len(cases)} table/fallback comparisons, all four widths and three rejected tables passed")


if __name__ == "__main__":
    main()
