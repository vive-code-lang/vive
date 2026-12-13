"""Check signed word operations against independent native and reference oracles."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
WIDTHS = (8, 16, 32, 64)
MASK = (1 << 64) - 1
SOURCE = """pub proc shift in val:word count:word extend:word out?:word ok = out err =
  eq extend 1 -> extension shift
extension:
  sext val val {width}
  set out val
  return ok
shift:
  sar out val count {width}
  return ok
end
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    native, vive = args.bin_dir / "nativeC", args.bin_dir / "vive"
    with TemporaryDirectory() as temp:
        work = Path(temp)
        units = []
        for width in WIDTHS:
            source = work / f"shift{width}.vive"
            source.write_text(SOURCE.format(width=width))
            unit = work / f"shift{width}.c"
            with unit.open("w") as output:
                subprocess.run([native, "export", source, "shift", f"vive_shift{width}"], stdout=output, check=True)
            units.append(unit)
            sign = 1 << (width - 1)
            for value in (0, 1, sign - 1, sign, 2 * sign - 1, MASK):
                signed = (value & (2 * sign - 1)) - (2 * sign if value & sign else 0)
                for count in (0, width - 1, width, width + 1, MASK):
                    for extend in (0, 1):
                        expected = (signed >> (0 if extend else count % width)) & MASK
                        ref = subprocess.check_output([native, "reference", source, "shift", str(value), str(count),
                                                       str(extend)], text=True)
                        assert json.loads(ref) == {"status": "ok", "result": expected}, (value, width, count, ref)
        for value in (-(1 << 63), -1, 0, (1 << 63) - 1):
            ref = subprocess.check_output([native, "reference", CORE / "std/signed_arithmetic.vive",
                                           "i64_magnitude", str(value & MASK)], text=True)
            assert json.loads(ref) == {"status": "ok", "result": abs(value)}
        clamp = work / "clamp.c"
        with clamp.open("w") as output:
            subprocess.run([native, "export", CORE / "std/signed_arithmetic.vive", "i64_clamp", "vive_i64_clamp"],
                           stdout=output, check=True)
        units.append(clamp)
        flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
        for portable in (False, True):
            exe = work / ("portable" if portable else "native")
            mode = ["-DVV_SIGNED_PORTABLE"] if portable else []
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", *flags, *mode, "-I", CORE / "runtime",
                            HERE / "oracle.c", *units, "-o", exe], check=True)
            subprocess.run([exe], check=True)
        for width in ("24", "count"):
            source = work / "invalid.vive"
            source.write_text(SOURCE.format(width=width))
            result = subprocess.run([vive, "check", source], capture_output=True, text=True)
            assert result.returncode and "expected a static word width" in result.stderr, result.stderr
    print("244 checked source results matched signed Python integers; invalid widths were rejected")


if __name__ == "__main__":
    main()
