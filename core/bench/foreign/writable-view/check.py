"""Run the checked native writer across real caller-owned storage."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
ROOTS = ("window", "observed", "split", "separate", "joined")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--compiler", type=Path, default=CORE / ".lake/build/bin/nativeC")
    cli.add_argument("--cc", default="clang-18")
    cli.add_argument("--sanitize", action="store_true")
    args = cli.parse_args()
    source = HERE / "writes.vive"
    exports = [arg for root in ROOTS for arg in (root, "vive_" + root)]
    with TemporaryDirectory(prefix="vive-foreign-writer-") as temp:
        work = Path(temp)
        header = subprocess.check_output([args.compiler, "export-local", source, *exports,
                                          "--trust-foreign-module", source])
        (work / "writes.h").write_bytes(header)
        text = source.read_text()
        for label, before, after, diagnostic in (
            ("sequential", "threadsafe noescape", "noescape", "without the threadsafe contract"),
            ("escaping", "threadsafe noescape", "threadsafe", "foreign byte views require noescape"),
            ("unmarked", "nounwind noescape", "nounwind", "foreign byte views require noescape"),
            ("immutable", "proc window in dst:mutbytes", "proc window in dst:bytes", "expected mutbytes, found bytes"),
            ("overlap", "dst[0,cut] dst[cut,1]", "dst[0,2] dst[1,2]", "cannot prove dst[0,2] and dst[1,2] disjoint"),
            ("vacant", "in dst:mutbytes mode:word", "in dst?:mutbytes mode:word", "must remain live on both exits"),
        ):
            bad = work / (label + ".vive")
            bad.write_text(text.replace(before, after, 1))
            result = subprocess.run([args.compiler, "export-local", bad, *exports,
                                     "--trust-foreign-module", bad], capture_output=True, text=True)
            assert result.returncode == 1 and not result.stdout and diagnostic in result.stderr, (label, result)

        flags = ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else ["-O3"]
        obj = work / "native.o"
        subprocess.run([args.cc, "-std=c17", *flags, "-I", work, "-I", CORE / "runtime",
                        "-c", HERE / "native.c", "-o", obj], check=True)
        runtime = ["-lasan", "-lubsan"] if args.sanitize else []
        exe = work / "native"
        subprocess.run([args.cc, "-pthread", obj, *runtime, "-o", exe], check=True)
        subprocess.run([exe], check=True)
    print("Writable windows, partial refusal, joined disjoint borrows and six rejected declarations/calls passed.")


if __name__ == "__main__":
    main()
