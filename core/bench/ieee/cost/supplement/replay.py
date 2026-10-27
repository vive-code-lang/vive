"""Replay fixed-format FIR and corrected-header measurements after the baseline run."""
import argparse
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "corrected-core", "ffmpeg", "fir", "baseline", "work"):
        cli.add_argument("--" + name, type=Path, required=True)
    cli.add_argument("--build-only", action="store_true", help="Build the two studies without running their clocks")
    args = cli.parse_args()
    parent, corrected, ff, fir, baseline, work = (
        p.resolve() for p in (args.core, args.corrected_core, args.ffmpeg, args.fir, args.baseline, args.work))
    work.mkdir(parents=True, exist_ok=True)

    def run(label, argv):
        with (work / (label + ".stdout")).open("wb") as out, (work / (label + ".stderr")).open("wb") as err:
            subprocess.run(list(map(str, argv)), cwd=work, stdout=out, stderr=err, check=True)

    source = work / "fixed.vive"
    source.write_text((HERE / "fixed.vive").read_text().replace("../../ffmpeg-dsp-8184/floating.vive",
                                                                 os.path.relpath(fir, work)))
    names = [f"fixed_{width}_{linear}_{profile}"
             for width, linear in ((4, 0), (4, 1), (8, 1)) for profile in (0, 5)]
    native = corrected / ".lake/build/bin/nativeC"
    run("fixed-emit", [native, "export-many", source, work, *[v for n in names for v in (n, "vive_" + n)]])
    strict = ["-std=gnu11", "-O3", "-march=native", "-frounding-math", "-ffp-contract=off", "-fno-fast-math"]
    for cc in ("clang", "gcc"):
        objects = []
        for source in [baseline / "generated/fir.c", *[work / ("vive_" + n + ".c") for n in names]]:
            obj = work / (cc + "-" + source.stem + ".o")
            run(obj.stem, [cc, *strict, "-I", corrected / "runtime", "-c", source, "-o", obj])
            objects.append(obj)
        run(cc + "-sizes", ["size", *objects])
        binary = work / (cc + "-shape")
        run(cc + "-fixed-link", [cc, *strict, "-no-pie", "-I", ff, "-I", ff / "src", HERE / "fixed.c",
                                 *objects, ff / "libswresample/libswresample.a", ff / "libavutil/libavutil.a",
                                 "-lm", "-pthread", "-ldl", "-o", binary])
        if not args.build_only:
            run(cc + "-fixed", [binary])

        objects = []
        for name in ("positive", "negative", "float"):
            symbol = "vive_number_" + name
            source = baseline / "generated" / (symbol + ".c")
            for label, core in (("parent", parent), ("split", corrected)):
                obj = work / (cc + "-" + name + "-" + label + ".o")
                rename = [] if label == "parent" else ["-D" + symbol + "=candidate_" + name]
                run(obj.stem, [cc, *strict, *rename, "-I", core / "runtime", "-c", source, "-o", obj])
                objects.append(obj)
        binary = work / (cc + "-control")
        run(cc + "-x87-link", [cc, *strict, "-no-pie", HERE / "x87.c", *objects, baseline / "cpp.o",
                               baseline / "rust.o", "-lm", "-o", binary])
        if not args.build_only:
            run(cc + "-x87", [binary])


if __name__ == "__main__":
    main()
