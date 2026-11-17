"""Compare public device APIs using synthetic callbacks and no capture hardware."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


def run(build, directory):
    binary = directory / "device-client"
    link = client_link(build)
    link[link.index("ffprobe_g")] = str(binary)
    link[1:1] = [str(HERE / "api_client.c"), "-I" + str(build), "-I" + str(build / "src")]
    subprocess.run(link, cwd=build, check=True)
    result = subprocess.run([binary], check=True, capture_output=True)
    assert b"lavfi registration 1 audio 1 video 1" in result.stdout
    assert b"listing 0 9 0 -> 3 1 2 first second cleared 1" in result.stdout
    assert b"listing 1 4 1 -> -5 0 cleared 1" in result.stdout
    assert b"allocation -12 1" in result.stdout
    return result.stdout, re.sub(rb"@ 0x[0-9a-fA-F]+", b"@ context", result.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as name:
        path = Path(name)
        expected = run(args.stock.resolve(), path)
        actual = run(args.vive.resolve(), path)
        assert expected == actual, (expected, actual)
        print(actual[0].decode(), end="")
