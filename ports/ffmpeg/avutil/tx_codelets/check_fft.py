"""Compare public FFT calls with the portable and host-selected dispatch."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link

HEADER = struct.Struct("=7i")


def build_client(build, output):
    args = client_link(build)
    args[args.index("-o") + 1] = output
    args[1:1] = ["-std=c11", "-I.", "-Isrc", str(HERE / "fft_probe.c")]
    subprocess.run(args, cwd=build, check=True)


def observations(program, cpu):
    blob = subprocess.check_output([program, *(["native"] if cpu else [])])
    pos = 0
    while pos < len(blob):
        row = HEADER.unpack_from(blob, pos)
        pos += HEADER.size
        yield row, blob[pos:pos + row[-1]]
        pos += row[-1]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True)
    cli.add_argument("--vive", type=Path, required=True)
    cli.add_argument("--work", type=Path, required=True)
    args = cli.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    programs = [work / arm for arm in ("stock", "vive")]
    with ThreadPoolExecutor() as pool:
        list(pool.map(build_client, (args.stock.resolve(), args.vive.resolve()), programs))
    for cpu in (False, True):
        cases = size = 0
        for expected, observed in zip(*(observations(program, cpu) for program in programs), strict=True):
            if expected != observed:
                raise ValueError(f"FFT result differs at type, length, inverse, alias, stride {expected[0][:5]}")
            cases += 1
            size += len(expected[1])
        print(f"{'Host-selected' if cpu else 'Scalar'} FFTs matched on {cases} cases and {size:,} bytes.")


if __name__ == "__main__":
    main()
