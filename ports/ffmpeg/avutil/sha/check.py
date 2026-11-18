"""Verify the public libavutil SHA streaming API against FIPS digests from hashlib."""
import argparse
from functools import cache
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client

ALGORITHMS = ("sha1", "sha224", "sha256", "sha512_224", "sha512_256", "sha384", "sha512")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, nargs="+")
    opts = parser.parse_args()
    data = bytes(((i*31+5) ^ (i >> 7)) & 255 for i in range(1048576))

    @cache
    def oracle(algorithm, size):
        return hashlib.new(algorithm, data[:size]).hexdigest()

    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "sha"
        for build in opts.build:
            compile_client(build, HERE / "probe.c", exe)
            rows = subprocess.check_output([exe], text=True).splitlines()
            for row in rows:
                ix,n,chunk,out = row.split()
                algo = ALGORITHMS[int(ix)]
                expect = oracle(algo, int(n))
                if out != expect:
                    raise ValueError(f"{build.name}/{algo}/{n}/{chunk}: {out}, expected {expect}")
            print(f"{build.name}: {len(rows):,} independent stream digests matched")


if __name__ == "__main__":
    main()
