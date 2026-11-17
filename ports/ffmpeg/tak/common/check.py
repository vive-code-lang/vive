"""Compare the shared TAK header reader and its bit cursor with pinned FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "library"):
        p.add_argument("--"+name, type=Path, required=True)
    a = p.parse_args()
    stock = a.stock.resolve()
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory)/"tak-common-oracle"
        cmd = client_link(stock)
        i = cmd.index("ffprobe_g")
        cmd[i:i+1] = [str(binary), "-std=c11", "-I", str(stock), "-I", str((stock/"src").resolve()),
                      "-I", str(HERE), str(HERE/"oracle.c")]
        subprocess.run([*cmd, a.library.resolve()], cwd=stock, check=True)
        subprocess.run([binary], check=True)
