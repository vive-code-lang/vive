"""Compare real libvpx packets, ROI maps and frame-property queues in two FFmpeg builds."""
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
    parser.add_argument("--only", choices=("state", "packets"), help="run one comparison")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for name in ((args.only,) if args.only else ("state", "packets")):
            traces = []
            summaries = []
            for label, build in (("stock", args.stock), ("vive", args.vive)):
                out = directory / (name + "-" + label)
                src = here / ("check_" + name + ".c")
                recipe = ("include ffbuild/config.mak\nprobe:\n\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -Isrc "
                          + shlex.quote(str(src)) + " $(LDFLAGS) libavcodec/libavcodec.a libavutil/libavutil.a "
                          "$(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) $(EXTRALIBS) -o " + shlex.quote(str(out)) + "\n")
                subprocess.run(["make", "-sf", "-", "probe"], cwd=build, input=recipe, text=True, check=True)
                trace = out.with_suffix(".bin")
                with trace.open("wb") as f:
                    p = subprocess.run([out], stdout=f, stderr=subprocess.PIPE)
                if p.returncode:
                    raise RuntimeError(f"{name}/{label} exited {p.returncode}: {p.stderr.decode(errors='replace')}")
                traces.append(trace)
                summaries.append(p.stderr)
            if summaries[0] != summaries[1] or not filecmp.cmp(*traces, shallow=False):
                raise ValueError(f"{name}: stock and checked encoder results differ")
            size = traces[0].stat().st_size
            detail = "8,192 sets of ROI maps and FIFO histories" if name == "state" else summaries[0].decode().strip()
            print(f"{name}: {size:,} bytes matched; {detail}")

if __name__ == "__main__":
    main()
