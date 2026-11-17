"""Compare packet filtering, scheduler drain, looping and per-stream EOF in full FFmpeg."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from command_check import video


def run(stock, candidate, folder):
    left, right = folder / "left.y4m", folder / "right.y4m"
    left.write_bytes(video(3, 12))
    right.write_bytes(video(67, 5))
    multi = folder / "two.mkv"
    def execute(cmd):
        return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    base = ["-nostdin", "-v", "error", "-nostats", "-y"]
    subprocess.run([stock, *base, "-i", left, "-i", right, "-map", "0:v", "-map", "1:v",
                    "-c:v", "ffv1", "-threads:v", "1", "-fflags", "+bitexact", multi], check=True)
    damaged = folder / "truncated.mkv"
    damaged.write_bytes(multi.read_bytes()[:-99])
    original = ["-i", multi, "-map", "0", "-c", "copy"]
    framecrc = ["-f", "framecrc", "pipe:1"]
    cases = [
        ("two-stream-packet-drain", [*original, *framecrc]),
        ("input-bitstream-filter", ["-bsf:v", "null", *original, *framecrc]),
        ("output-bitstream-filter", [*original, "-bsf:v", "null", *framecrc]),
        ("filter-chain-both-ends", ["-bsf:v", "null", *original, "-bsf:v", "null,null", *framecrc]),
        ("shortest-queue", [*original, "-shortest", *framecrc]),
        ("shortest-filter-drain", [*original, "-bsf:v", "null", "-shortest", *framecrc]),
        ("limit-one-stream", [*original, "-frames:v:1", "2", *framecrc]),
        ("streamcopy-start", ["-ss", "0.08", *original, "-copyinkf", *framecrc]),
        ("streamcopy-end", [*original, "-to", "0.12", *framecrc]),
        ("stream-loop-and-flush", ["-stream_loop", "1", *original, "-bsf:v", "null", *framecrc]),
        ("filter-dropping-packets", [*original, "-bsf:v", "noise=drop=not(mod(n\\,2))", *framecrc]),
        ("filter-init-refusal", [*original, "-bsf:v", "no_such_checked_filter", *framecrc]),
        ("truncated", ["-i", damaged, "-map", "0", "-c", "copy", *framecrc]),
        ("truncated-xerror", ["-xerror", "-i", damaged, "-map", "0", "-c", "copy", *framecrc]),
    ]
    rows = []
    for name, args in cases:
        a, b = [execute([exe, *base, *args]) for exe in (stock, candidate)]
        stderr = lambda result: re.sub(rb"0x[0-9a-fA-F]+", b"<address>", result.stderr)
        assert (a.returncode, a.stdout, stderr(a)) == (b.returncode, b.stdout, stderr(b)), (
            name, a.returncode, b.returncode, a.stdout[-400:], b.stdout[-400:], a.stderr[-350:], b.stderr[-350:])
        if name in ("filter-init-refusal", "truncated-xerror"):
            assert b.returncode or name == "truncated-xerror", name
        else:
            assert b.returncode == 0 and b.stdout, name
        rows.append({"case": name, "status": b.returncode,
                     "packets": sum(i[:1].isdigit() for i in b.stdout.splitlines())})
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--candidate", type=Path, required=True)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="ffmpeg-packet-workers-") as tmp:
        rows = run(args.stock.resolve(), args.candidate.resolve(), Path(tmp))
    if args.report:
        args.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} complete packet and flush jobs matched stock")
