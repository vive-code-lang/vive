#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Run the registered MOV audio-index timer and independently verify every packet."""
import argparse
from contextlib import ExitStack
import itertools
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ARMS = ("stock", "chunk", "packet")
HEADER = struct.Struct("=7q")


def movie(ffmpeg, path, seconds):
    samples = [((i*i*17 + i*31 + channel*12011) & 65535) - 32768 for i in range(4096) for channel in range(2)]
    tile = struct.pack("<8192h", *samples)
    full, rest = divmod(seconds * 48000 * 4, len(tile))
    with subprocess.Popen([ffmpeg, "-v", "error", "-y", "-f", "s16le", "-ar", "48000", "-ac", "2",
                           "-i", "pipe:0", "-c", "copy", "-movflags", "+faststart", path], stdin=subprocess.PIPE) as proc:
        for _ in range(full):
            proc.stdin.write(tile)
        proc.stdin.write(tile[:rest])
        proc.stdin.close()
        if proc.wait():
            raise ValueError("MOV fixture mux failed")
    return tile


def qualify(product, path, tile, expected):
    count = offset = 0
    first = last = None
    with ExitStack() as stack:
        programs = [stack.enter_context(subprocess.Popen([product / arm / "witness", path], stdout=subprocess.PIPE)) for arm in ARMS]
        while True:
            records = [proc.stdout.read(HEADER.size) for proc in programs]
            if not all(record == records[0] for record in records):
                raise ValueError("ordered MOV packet metadata differs")
            if not records[0]:
                break
            fields = HEADER.unpack(records[0])
            size = fields[-1]
            data = [proc.stdout.read(size) for proc in programs]
            start = offset % len(tile)
            pcm = (tile * ((start + size + len(tile) - 1) // len(tile)))[start:start + size]
            if not all(chunk == pcm for chunk in data):
                raise ValueError(f"MOV packet {count} does not reproduce the original PCM")
            count += 1
            offset += size
            first = first or fields
            last = fields
        if any(proc.wait() for proc in programs) or offset != expected:
            raise ValueError("incomplete registered MOV packet read")
    return {"packets": count, "payload_bytes": offset, "first_packet": first, "last_packet": last}


def main():
    common = Path(subprocess.check_output(["git", "-C", ROOT, "rev-parse", "--path-format=absolute", "--git-common-dir"],
                                         text=True).strip()).parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=os.getenv("VIVE_FFMPEG_FORMAT_PRODUCTS", common / ".research-cache/ffmpeg"))
    p.add_argument("--original", action="store_true", help="the original 300-second movie, 64 opens and four reads per arm")
    p.add_argument("--rounds", type=int, help="defaults to six bounded blocks or the original 18 blocks")
    p.add_argument("--cpu", type=int)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    seconds, opens, reads = (300, 64, 4) if args.original else (2, 8, 1)
    rounds = args.rounds if args.rounds is not None else (18 if args.original else 6)
    if rounds < 0:
        p.error("rounds must be nonnegative")
    product = args.cache.resolve() / "historical/mov-index"
    receipt = json.loads((product / "build.json").read_text())
    generator = Path(receipt["stock_build"]) / "ffmpeg"
    receipt["stock_build"] = "$STOCK_BUILD"
    with tempfile.TemporaryDirectory(prefix="vive-mov-index-") as temporary:
        path = Path(temporary) / "pcm.mov"
        tile = movie(generator, path, seconds)
        witness = qualify(product, path, tile, seconds * 48000 * 4)
        if witness["packets"] != (seconds * 48000 + 1023) // 1024:
            raise ValueError("MOV PCM group count differs from the original 1,024-sample geometry")
        samples = {}
        orders = list(itertools.permutations(ARMS))
        for mode, repeat in (("index", opens), ("read", reads)):
            cells = []
            for rnd in range(max(1, rounds)):
                block = {}
                for arm in orders[rnd % len(orders)]:
                    values = list(map(int, subprocess.check_output([product / arm / "timer", path, mode, str(repeat)]).split()))
                    ns, streams, entries, packets, payload = values
                    expected = ((witness["packets"] * repeat, witness["payload_bytes"] * repeat)
                                if mode == "read" else (0, 0))
                    if streams != repeat or entries != witness["packets"] * repeat or (packets, payload) != expected:
                        raise ValueError(f"{arm} changed the MOV index or packet census")
                    block[arm] = {"process_cpu_ns": ns, "streams": streams, "entries": entries, "packets": packets, "bytes": payload}
                if rounds:
                    cells.append(block)
            samples[mode] = {"operations_per_arm": repeat, "blocks": cells}
        host = {"kernel": platform.release(), "affinity": sorted(os.sched_getaffinity(0)),
                "cpu": next(x.split(":", 1)[1].strip() for x in Path("/proc/cpuinfo").read_text().splitlines() if x.startswith("model name"))}
        report = {"study": "ffmpeg-mov-audio-index", "host": host, "products": receipt, "seconds": seconds,
                  "movie_bytes": path.stat().st_size, "qualified": witness, "rounds": rounds, "samples": samples}
    encoded = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
