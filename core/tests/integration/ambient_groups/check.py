"""Compare grouped floating expressions with the driver's native call under the same options."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def check(native, cc):
    module = HERE / "groups.vive"
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        subprocess.run([native, "export-many", module, out, "circle_bits", "vive_circle_bits",
                        "position_bits", "vive_position_bits", "below_bits", "vive_below_bits",
                        "envelope_bits", "vive_envelope_bits", "scaled_bits", "vive_scaled_bits", "--trust-foreign-module", module], check=True)
        for options in ([], ["-fno-math-errno", "-fno-signed-zeros"]):
            binary = out / "check"
            subprocess.run([cc, "-std=c11", "-O3", *options, "-I", CORE / "runtime",
                            *sorted(out.glob("vive_*.c")), HERE / "check.c", HERE / "scale_oracle.c",
                            "-lm", "-o", binary], check=True)
            subprocess.run([binary], check=True)
        for formulas, message in (("[x0, from_u32(x0)]", "conflicting scalar types"),
                                  ("[x0, x2]", "numbered consecutively"),
                                  ("scalbn(x0, x0)", "conflicting scalar types"),
                                  ("[x0 * (x0 < x1)]", "expected floating operands"),
                                  ("[x0 && x1]", "expected predicate operands"),
                                  ("[select(x0 == x1, x0, x0 < x1)]", "same scalar type")):
            source = out / "invalid.vive"
            source.write_text(f"places: word\nambient fn group = f32.native_expr {formulas}\n"
                              "pub fn probe() -> answer\n  return 0\n")
            run = subprocess.run([native, "export", source, "probe", "vive_probe",
                                  "--trust-foreign-module", source], capture_output=True, text=True)
            if not run.returncode or message not in run.stderr:
                raise ValueError(f"unexpected result for {formulas}: {run.stderr}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="clang")
    opts = parser.parse_args()
    check(opts.native, opts.cc)
