"""Compare FFmpeg's registered VP9 pixel functions with its scalar reference."""
import argparse
from pathlib import Path
import shlex
import tempfile
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="configured FFmpeg build with both VP9 DSP providers")
    args = parser.parse_args()
    source = Path(__file__).with_suffix(".c").resolve()
    with tempfile.TemporaryDirectory() as directory:
        probe = Path(directory) / "vp9-dsp"
        recipe = ("include ffbuild/config.mak\nprobe:\n\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -Isrc "
                  + shlex.quote(str(source)) + " $(LDFLAGS) libavcodec/libavcodec.a libavutil/libavutil.a "
                  "$(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) $(EXTRALIBS) -o " + shlex.quote(str(probe)) + "\n")
        subprocess.run(["make", "-sf", "-", "probe"], input=recipe, text=True, cwd=args.build, check=True)
        subprocess.run([probe], check=True)


if __name__ == "__main__":
    main()
