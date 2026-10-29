"""Compile the same checked client twice and run the protected-buffer comparison."""
import argparse
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("baseline", type=Path)
parser.add_argument("candidate", type=Path)
parser.add_argument("runtime", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("--cc", default="clang-18")
parser.add_argument("--sanitize", action="store_true")
args = parser.parse_args()

here = Path(__file__).resolve().parent
args.output.mkdir(parents=True, exist_ok=True)
flags = ["-std=c11", "-mfma", "-I", str(args.runtime)]
flags += ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else ["-O3"]
objects = []
for name, compiler in [("baseline", args.baseline), ("candidate", args.candidate)]:
    cfile = args.output / f"{name}.c"
    with cfile.open("w") as f:
        subprocess.run([compiler, "export", here / "accumulate.vive", "repeat_rows",
                        f"vive_{name}_rows"], stdout=f, check=True)
    obj = cfile.with_suffix(".o")
    subprocess.run([args.cc, *flags, "-c", cfile, "-o", obj], check=True)
    objects.append(obj)

program = args.output / "compare"
subprocess.run([args.cc, *flags, here / "check.c", *objects, "-lm", "-o", program], check=True)
subprocess.run([program], check=True)
