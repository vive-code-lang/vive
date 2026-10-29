"""Exercise trusted foreign byte views using the checked local-export boundary."""

from argparse import ArgumentParser
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
ROOTS = ["direct", "window", "nested", "reborrow", "overlapping", "reported"]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    source = HERE / "views.vive"
    pairs = [arg for root in ROOTS for arg in (root, "vive_" + root)]
    export = [args.compiler, "export-local", source, *pairs]
    trusted = ["--trust-foreign-module", source]
    with TemporaryDirectory(prefix="vive-foreign-view-") as temp:
        work = Path(temp)
        denied = subprocess.run(export, capture_output=True, text=True)
        assert denied.returncode == 1 and not denied.stdout and "requires host trust" in denied.stderr
        header = work / "views.h"
        header.write_bytes(subprocess.check_output([*export, *trusted]))
        for label, changed, diagnostic in [
            ("implicit", source.read_text().replace(" nounwind noescape", " nounwind"), "require noescape"),
            ("consumed", source.read_text().replace("out?:word ok = out err =", "out?:word ok = out err mode", 1),
             "must remain live on both exits"),
            ("mutable", source.read_text().replace("input:bytes mode:word", "input:bytes other:mutbytes mode:word", 1),
             "only words or immutable byte inputs"),
        ]:
            bad = work / (label + ".vive")
            bad.write_text(changed)
            result = subprocess.run([args.compiler, "export", bad, "direct", "vive_direct",
                                     "--trust-foreign-module", bad], capture_output=True, text=True)
            assert result.returncode == 1 and not result.stdout and diagnostic in result.stderr
        flags = ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else ["-O3"]
        for name in ["native", "capture"]:
            obj = work / (name + ".o")
            subprocess.run([args.cc, "-std=c17", *flags, "-I", work, "-I", CORE / "runtime",
                            "-c", HERE / (name + ".c"), "-o", obj], check=True)
            exe = work / name
            runtime = ["-lasan", "-lubsan"] if args.sanitize else []
            subprocess.run([args.cc, "-no-pie", obj, *runtime, "-o", exe], check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
