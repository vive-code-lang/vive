"""Compare RealAudio 14.4 packets, timestamps and drain with pinned FFmpeg."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.avclient import client_link


def client(build, out, objects=()):
    target = out / "encoder-client"
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as staging:
        fresh = Path(staging) / target.name
        command = client_link(build)
        command[command.index("ffprobe_g")] = fresh
        command[1:1] = ["-std=c11", "-I", build, "-I", (build / "src").resolve(),
                        HERE / "client.c", *objects]
        subprocess.run(command, cwd=build, check=True)
        fresh.replace(target)
    return target


def cases():
    yield (0, 0, 0, 0, 0, 0, 0, 0)
    for signal in range(6):
        for time, tail in [(0, 160), (1, 1), (2, 39), (0, 40), (1, 60), (2, 159)]:
            yield (5, tail, signal, time, (signal + tail) % 5, 0, 0, 0)
    for mask in range(2):
        for rounding in range(4):
            yield (23, 160, 4, 0, 0, 0, mask, rounding)
        yield (1, 1, 1, 2, 4, 0, mask, 0)
    for alloc in (1, 2, 6):
        yield (5, 37, 5, 1, 2, alloc, 0, 0)


def run(programs, out, case):
    frames, tail, signal, time, stamp, alloc, mask, rounding = case
    rng = random.Random(912731)
    signal_at = [lambda i: 0, lambda i: (32767 if i % 2 else -32768) if i % 53 == 0 else 0,
                 lambda i: (i * 421 + 32768) % 65536 - 32768, lambda i: 32767 if i % 2 else -32768,
                 lambda i: rng.randrange(-32768, 32768),
                 lambda i: (64 - abs(i % 256 - 128)) * 429 + rng.randrange(-350, 351)][signal]
    count = (frames - 1) * 160 + tail if frames else 0
    pcm = struct.pack(f"={count}h", *(signal_at(i) for i in range(count)))
    args = [*[(1, 8000), (1, 1000), (1001, 30000)][time], stamp, alloc, mask, rounding]
    prefix = out / "-".join(map(str, case))
    results = []
    for idx, program in enumerate(programs):
        p = subprocess.run([program, *map(str, args)], input=pcm, capture_output=True, check=True)
        prefix.with_suffix(f".{idx}.trace").write_bytes(p.stdout)
        prefix.with_suffix(f".{idx}.stderr").write_bytes(p.stderr)
        results.append((p.stdout, p.stderr))
    packets = [row for row in results[0][0].splitlines() if row.startswith(b"P ")]
    if not alloc and frames:
        assert len(packets) == frames + 1, (case, len(packets))
        assert all(int(row.split()[5]) == 20 for row in packets)
        assert results[0][0].splitlines()[-1][2:] == packets[0][2:]
    return case, len(packets), results[0] == results[1]


def compare(programs, out):
    with ThreadPoolExecutor() as pool:
        rows = list(pool.map(lambda case: run(programs, out, case), cases()))
    result = {"cases": len(rows), "packets": sum(row[1] for row in rows),
              "different": [row[0] for row in rows if not row[2]]}
    (out / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
    return bool(result["different"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    programs = [client(build.resolve(), out / name) for name, build in
                (("stock", args.stock), ("candidate", args.candidate))]
    raise SystemExit(compare(programs, out))
