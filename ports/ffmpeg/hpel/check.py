"""Compare every checked half-pixel DSP slot with FFmpeg's portable and CPU-selected callbacks."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="a pinned FFmpeg build with HpelDSP")
    parser.add_argument("link", type=Path, help="output from this provider's build.py")
    args = parser.parse_args()
    stock, link = args.stock.resolve(), args.link.resolve()
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "hpel-check"
        cmd = client_link(stock)
        at = cmd.index("ffprobe_g")
        cmd[at:at + 1] = [exe, "-std=c11", "-I", stock, "-I", (stock / "src").resolve(),
                          "-I", link, HERE / "check.c", link / "libvive_hpel.a"]
        subprocess.run(cmd, cwd=stock, check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
