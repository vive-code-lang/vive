"""Compare CUVID parser, queue, capability, display, decode and flush callbacks."""
import argparse
import filecmp
from pathlib import Path
import shlex
import subprocess
import tempfile

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    args = parser.parse_args()
    source = Path(__file__).with_suffix(".c").resolve()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        traces = []
        for label, build in (("stock", args.stock), ("vive", args.vive)):
            exe = directory / label
            recipe = ("include ffbuild/config.mak\nprobe:\n\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -Isrc "
                      + shlex.quote(str(source)) + " $(LDFLAGS) libavcodec/libavcodec.a libavutil/libavutil.a "
                      "$(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) $(EXTRALIBS) -o " + shlex.quote(str(exe)) + "\n")
            subprocess.run(["make", "-sf", "-", "probe"], cwd=build, input=recipe, text=True, check=True)
            trace = directory / (label + ".bin")
            with trace.open("wb") as output:
                subprocess.run([exe], stdout=output, check=True)
            traces.append(trace)
        if not filecmp.cmp(*traces, shallow=False):
            raise ValueError("CUVID callback, payload, queue or cleanup histories differed")
        print(f"8,192 CUVID SDK callback histories matched ({traces[0].stat().st_size:,} observation bytes)")

if __name__ == "__main__":
    main()
