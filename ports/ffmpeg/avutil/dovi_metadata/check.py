"""Compare the public Dolby metadata buffer and extension lookup across runtime record layouts."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def run(build, link, work):
    source = Path(__file__).with_name("client.c")
    exe = work / ("checked" if link else "stock")
    archives = [link / "libvive_dovi_metadata.a"] if link else []
    subprocess.run(["cc", "-std=c17", "-O2", "-I", build, "-I", build / "src",
                    source, build / "libavutil/libavutil.a", *archives, "-lm", "-pthread", "-o", exe], check=True)
    return subprocess.check_output([exe])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("link", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        stock, checked = run(args.stock, None, work), run(args.vive, args.link, work)
        if stock != checked:
            raise SystemExit("Dolby metadata layout or first matching extension differed")
        print(f"Matched allocated records, failure outputs and 34,816 level queries ({len(stock)} output bytes).")
