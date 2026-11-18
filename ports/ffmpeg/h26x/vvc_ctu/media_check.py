"""Compare complete and damaged H.266 streams through two FFmpeg CLI builds."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def variants(data):
    starts = list(re.finditer(b"\x00\x00\x01", data))
    for i, mark in enumerate(starts):
        head = mark.end()
        if head + 2 > len(data) or data[head + 1] >> 3 >= 12:
            continue
        end = starts[i + 1].start() if i + 1 < len(starts) else len(data)
        return {
            "complete": data,
            "before-slice": data[:head],
            "nal-header": data[:head + 2],
            "short-slice": data[:head + 8],
            "half-slice": data[:(end + head) // 2],
            "last-byte-missing": data[:-1],
            "zero-slice": data[:head + 2] + bytes(end - head - 2) + data[end:],
        }
    return {}


def by_producer(log):
    messages = defaultdict(list)
    for line in log.splitlines():
        messages[line.partition(b"]")[0]].append(line)
    return messages


def decode(executable, packet, frames, errors, muxer):
    cmd = [executable, "-y", "-hide_banner", "-nostats", "-loglevel", "error", "-threads", "1",
           "-cpuflags", "0", "-f", "vvc", "-i", packet, "-map", "0:v:0", "-c:v", "rawvideo",
           "-threads:v", "1", "-fflags", "+bitexact", "-f", muxer, frames]
    with errors.open("wb") as log:
        rc = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=log).returncode
    frames = frames.read_bytes() if frames.exists() else b""
    log = re.sub(rb"(?<= @ )0x[0-9a-fA-F]+", b"ADDRESS", errors.read_bytes())
    return rc, frames, log


def compare(args, name, variant, data):
    with TemporaryDirectory(dir=args.out) as tmp:
        work = Path(tmp)
        packet = work / "input.vvc"
        packet.write_bytes(data)
        results = [decode(executable, packet, work / (label + ".frames"), work / (label + ".err"), args.muxer)
                   for label, executable in (("stock", args.stock), ("checked", args.checked))]
        baseline, actual = results
        same = baseline[:2] == actual[:2] and by_producer(baseline[2]) == by_producer(actual[2])
        if not same:
            target = args.out / (name + "-" + variant)
            target.mkdir(exist_ok=True)
            for f in work.iterdir():
                f.replace(target / f.name)
        return {"sample": name, "variant": variant, "stock_exit": baseline[0], "checked_exit": actual[0],
                "frames": sum(line[:1].isdigit() for line in baseline[1].splitlines()),
                "diagnostic_lines": len(baseline[2].splitlines()), "same_exit": baseline[0] == actual[0],
                "same_frames": baseline[1] == actual[1], "same_stderr": baseline[2] == actual[2],
                "same_producer_order": by_producer(baseline[2]) == by_producer(actual[2]), "pass": same}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True, help="native FFmpeg executable")
    p.add_argument("--checked", type=Path, required=True, help="Surface-backed FFmpeg executable")
    p.add_argument("--samples", type=Path, required=True, help="FFmpeg FATE sample directory")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--muxer", choices=("framecrc", "framemd5"), default="framecrc")
    p.add_argument("--jobs", type=int)
    args = p.parse_args()
    args.stock, args.checked = args.stock.resolve(), args.checked.resolve()
    args.out.mkdir(exist_ok=True, parents=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        checks = [pool.submit(compare, args, f.name, variant, data)
                  for f in sorted((args.samples / "vvc-conformance").glob("*.bit"))
                  for variant, data in variants(f.read_bytes()).items()]
        rows = [check.result() for check in checks]
    passed = sum(row["pass"] for row in rows)
    (args.out / "report.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{passed}/{len(rows)} public VVC decodes matched, {sum(r['frames'] for r in rows)} frame records")
    return 0 if checks and passed == len(rows) else 1


if __name__ == "__main__":
    raise SystemExit(main())
