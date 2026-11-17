"""Compare RTP session and queue histories against an independent stock FFmpeg build."""
import argparse
from itertools import zip_longest
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    runs = []
    for build in (args.stock.resolve(), args.candidate.resolve()):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "rtp-demux-client"],
                       cwd=build, check=True)
        result = subprocess.run([build / "rtp-demux-client"], capture_output=True, check=True)
        runs.append((result.stdout.splitlines(), result.stderr.splitlines()))
    for kind, (stock,candidate) in zip(("observation","diagnostic"),zip(*runs)):
        for i,(a,b) in enumerate(zip_longest(stock,candidate)):
            if a != b:
                raise ValueError(f"{kind} {i}: {a!r} != {b!r}")
    rows, logs = runs[0]
    histories = sum(s.startswith(b"open ") and not s.startswith(b"open refusal") for s in rows)
    packets = sum(s.startswith(b"event ") for s in rows)
    print(f"{histories} matched RTP sessions, {packets} packet and queue events, "
          f"{len(rows)-histories-packets} service observations, {len(logs)} diagnostics")


if __name__ == "__main__":
    main()
