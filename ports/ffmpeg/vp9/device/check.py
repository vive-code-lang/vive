"""Compare device-downloaded VP9 frames, format offers and decoder refusals."""
import argparse
import filecmp
from pathlib import Path
import shlex
import subprocess
import tempfile


def client(build, dest):
    source = Path(__file__).with_suffix(".c").resolve()
    recipe = ("include ffbuild/config.mak\nprobe:\n\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -Isrc "
              + shlex.quote(str(source)) + " $(LDFLAGS) libavformat/libavformat.a libavcodec/libavcodec.a "
              "libavutil/libavutil.a $(EXTRALIBS-avformat) $(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) "
              "$(EXTRALIBS) -o " + shlex.quote(str(dest)) + "\n")
    subprocess.run(["make", "-sf", "-", "probe"], input=recipe, text=True, cwd=build, check=True)
    return dest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "vive", "samples"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--device", required=True, choices=("cuda", "vaapi", "vdpau", "vulkan", "d3d11va", "d3d12va", "dxva2"))
    parser.add_argument("--decoder", default="vp9", help="registered decoder, for example vp9_cuvid")
    parser.add_argument("--selector", default="-", help="FFmpeg device selector, such as a CUDA ordinal or DRM node")
    parser.add_argument("--report", type=Path, help="save each vector's status and downloaded byte count")
    parser.add_argument("vectors", nargs="*")
    args = parser.parse_args()
    directory = args.samples / "vp9-test-vectors"
    files = ([directory / n for n in args.vectors] if args.vectors else
             sorted(p for p in directory.iterdir() if p.suffix in (".ivf", ".webm")))
    if not files: parser.error("no VP9 vectors")
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        outputs, rows = [], []
        for label, build in (("stock", args.stock), ("vive", args.vive)):
            exe = client(build.resolve(), work / label)
            pixels = work / (label + ".raw")
            with pixels.open("wb") as output:
                result = subprocess.run([exe, args.device, args.selector, args.decoder, *files], stdout=output, stderr=subprocess.PIPE, text=True)
            if result.returncode:
                raise RuntimeError(f"{label} device probe exited {result.returncode}\n{result.stderr[-2000:]}")
            rows.append([line.split()[1:] for line in result.stderr.splitlines() if line.startswith("vp9-hardware ")])
            outputs.append(pixels)
        if len(rows[0]) != len(files) or rows[0] != rows[1]:
            raise ValueError("stock and Surface reported different frame, transfer or rejection histories")
        if not filecmp.cmp(*outputs, shallow=False):
            raise ValueError("the downloaded frame layouts or pixels differed")
    good = sum(row[2] == "0" and int(row[4]) > 0 for row in rows[0])
    partial = sum(row[2] != "0" and int(row[4]) > 0 for row in rows[0])
    frames = sum(int(row[4]) for row in rows[0])
    size = sum(int(row[5]) for row in rows[0])
    if not frames: raise ValueError("the selected device produced no downloadable VP9 frame")
    if args.report:
        args.report.write_text("".join(f"{path.name} {' '.join(row[1:])}\n" for path, row in zip(files, rows[0])))
    print(f"{args.device}: {good} complete, {partial} partial and {len(files) - good - partial} other matching streams; "
          f"{frames:,} device frames and {size:,} identical downloaded bytes")


if __name__ == "__main__":
    main()
