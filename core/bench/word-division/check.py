"""Compare checked reference and native unsigned quotient/remainder with Python."""

import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MAX = (1 << 64) - 1
HOST = r'''
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
bool vive_divide(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
int main(void) {
    uint64_t a, b, mode, part;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &a, &b, &mode, &part) == 4) {
        uint64_t out = UINT64_MAX;
        bool ok = vive_divide(a, b, mode, part, &out);
        printf("%d %" PRIu64 "\n", (int)ok, out);
    }
}
'''
BORROW = """import storage
proc borrowed in a:word b:word out?:word ok = out err =
  locals view:ref<word> q:word r:word
  ref.local view a
  divmod q r a b else missing
  set out q
  drop view
  return ok
missing:
  drop view
  return err
end
"""

PROJECT = """import storage
proc project in a:word b:word out?:word ok = out err =
  locals q?:word r?:word
  {setup}divmod q r a b ?
  {discard}set out {value}
  return ok
end
"""
PROJECT_HOST = r'''
#include <stdbool.h>
#include <stdint.h>
bool vive_project(uint64_t, uint64_t, uint64_t *);
int main(void) {
    uint64_t out = UINT64_MAX;
    if (vive_project(17, 0, &out) || out != UINT64_MAX) return 1;
    return !(vive_project(17, 5, &out) && out == EXPECTED);
}
'''


def check_projections(native, work, flags):
    source, unit = work / "project.vive", work / "project.c"
    driver, host = work / "project-host.c", work / "project-host"
    driver.write_text(PROJECT_HOST)
    for value, expected_result, discard in [
        ("q", 3, ""), ("r", 2, ""), ("37", 37, ""),
        ("q", 3, "drop r\n  "), ("37", 37, "drop q\n  drop r\n  "),
    ]:
        setup = "set q 11\n  " if value == "r" else ""
        source.write_text(PROJECT.format(value=value, setup=setup, discard=discard))
        unit.write_bytes(subprocess.check_output([native, "export", source, "project", "vive_project"]))
        subprocess.run([os.getenv("CC", "cc"), "-std=c11", "-O2", *flags, "-Wall",
                        "-Werror=unused-variable", "-Werror=unused-but-set-variable",
                        f"-DEXPECTED={expected_result}", "-I", CORE / "runtime", unit, driver, "-o", host], check=True)
        subprocess.run([host], check=True)


def expected(a, b, mode, part):
    if mode == 4:
        return divmod(MAX, 10)[part]
    if mode == 5:
        return (17, 19)[part]
    if b:
        return divmod(a, b)[part]
    if mode == 0:
        return None
    return ((a, b) if mode < 3 else (17, 19))[part]


def reject(vive, path, source, error):
    path.write_text(source)
    result = subprocess.run([vive, "check", path], text=True, capture_output=True)
    assert result.returncode and error in result.stderr, (error, result.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    native = args.bin_dir / "nativeC"
    vive = args.bin_dir / "vive"
    fixture = HERE / "divide.vive"
    operands = [(0, 0), (0, 7), (1, MAX), (MAX, 0), (MAX, 1), (MAX, MAX), (MAX, 10), (2**63+17, 13)]
    cases = [(a, b, mode, part) for (a, b), mode, part in itertools.product(operands, range(4), range(2))]
    cases += [(0, 0, mode, part) for mode, part in itertools.product([4, 5], range(2))]
    with TemporaryDirectory() as work:
        work = Path(work)
        unit, host = work / "divide.c", work / "host"
        with unit.open("w") as stream:
            subprocess.run([native, "export", fixture, "divide", "vive_divide"], stdout=stream, check=True)
        driver = work / "driver.c"
        driver.write_text(HOST)
        flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", *flags, "-Werror=div-by-zero", "-I", CORE / "runtime",
                        unit, driver, "-o", host], check=True)
        rows = subprocess.check_output([host], text=True, input="".join(" ".join(map(str, row)) + "\n" for row in cases))
        for case, row in zip(cases, rows.splitlines(), strict=True):
            want = expected(*case)
            assert row == (f"0 {MAX}" if want is None else f"1 {want}"), (case, want, row)
            ref = subprocess.check_output([native, "reference", fixture, "divide", *map(str, case)], text=True)
            assert json.loads(ref) == {"status": "err" if want is None else "ok", "result": want}, (case, ref)
        digits = subprocess.check_output([native, "reference", fixture, "split_digits", "63"], text=True)
        assert json.loads(digits) == {"status": "ok", "result": 4}, digits
        check_projections(native, work, flags)
        text = fixture.read_text()
        line = "divmod q r a b else refused"
        invalid = work / "invalid.vive"
        for before, after, error in [
            (line, "divmod q q a b else refused", "distinct result slots"),
            ("q:word r:word", "q:owner r:word", "'q': expected word"),
            (line, "divmod q r q b else refused", "'q' is not definitely live"),
            (line, "divmod q r a b else remainder", "'r' is not definitely live"),
        ]:
            reject(vive, invalid, text.replace(before, after, 1), error)
        # A read loan permits using its original word as an operand, but neither result may overwrite it.
        loan = work / "borrowed.vive"
        loan.write_text(BORROW)
        ref = subprocess.check_output([native, "reference", loan, "borrowed", "17", "3"], text=True)
        assert json.loads(ref) == {"status": "ok", "result": 5}, ref
        for outputs in ["a r", "q a"]:
            reject(vive, invalid, BORROW.replace("divmod q r", "divmod " + outputs), "'a' has a live read")
    print(f"word division: {len(cases)} native/reference comparisons, borrowed input and six checked rejections passed")


if __name__ == "__main__":
    main()
