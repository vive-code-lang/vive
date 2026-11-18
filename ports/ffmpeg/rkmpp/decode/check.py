"""Compare registered Rockchip decoder outputs and SDK calls in two FFmpeg builds."""
import argparse
import filecmp
from pathlib import Path
import shlex
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for name in ("callbacks",):
            traces = []
            summaries = []
            for label, build in (("stock", args.stock), ("vive", args.vive)):
                out = directory / (name + "-" + label)
                src = here / ("check_" + name + ".c")
                wraps = " ".join("-Wl,--wrap=" + n for n in re.findall(r"__wrap_([a-z0-9_]+)\(", src.read_text()))
                recipe = ("include ffbuild/config.mak\nprobe:\n\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -Isrc "
                          + shlex.quote(str(src)) + " " + wraps + " $(LDFLAGS) libavcodec/libavcodec.a libavutil/libavutil.a "
                          "$(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) $(EXTRALIBS) -o " + shlex.quote(str(out)) + "\n")
                subprocess.run(["make", "-sf", "-", "probe"], cwd=build, input=recipe, text=True, check=True)
                trace = out.with_suffix(".bin")
                with trace.open("wb") as f:
                    p = subprocess.run([out], stdout=f, stderr=subprocess.PIPE)
                if p.returncode:
                    raise RuntimeError(f"{name}/{label} exited {p.returncode}: {p.stderr.decode(errors='replace')}")
                traces.append(trace)
                summaries.append(next(line for line in p.stderr.splitlines() if line.startswith(b"sessions=")))
            if summaries[0] != summaries[1] or not filecmp.cmp(*traces, shallow=False):
                raise ValueError(f"{name}: stock and checked Rockchip decoder sessions differ")
            size = traces[0].stat().st_size
            detail = summaries[0].decode()
            print(f"{name}: {size:,} bytes matched; {detail}")

if __name__ == "__main__":
    main()
