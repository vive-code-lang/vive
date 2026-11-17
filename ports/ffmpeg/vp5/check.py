"""Compare VP5 decoder callback state and recovery using two pinned FFmpeg builds."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link
from upstream.video_decoder_check import Tape, client, compare, run


def state_client(build, exe, include=None):
    link = client_link(build)
    pos = link.index("ffprobe_g")
    link[pos:pos + 1] = [exe, "-std=c11", "-I", build, "-I", (build / "src").resolve(),
                         *(["-I", include] if include else []), HERE / "check.c"]
    subprocess.run(link, cwd=build, check=True)
    return exe


def compare_states(stock, checked):
    size = 0
    with stock.open("rb") as a, checked.open("rb") as b:
        while True:
            label = a.readline()
            if b.readline() != label:
                raise ValueError(f"callback sequence differs at {label!r}")
            if not label:
                return size
            n = int(label.split()[-1])
            left, right = a.read(n), b.read(n)
            if len(left) != n or len(right) != n:
                raise ValueError(f"short snapshot at {label!r}")
            if left != right:
                off = next(i for i in range(n) if left[i] != right[i])
                raise ValueError(f"{label.decode().strip()} byte {off}: stock={left[off]} checked={right[off]}")
            size += n


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "samples", "work"):
        ap.add_argument("--" + name, type=Path, required=True)
    ap.add_argument("--repaired", type=Path, help="pinned native VP56 with its frame recovery fixes")
    ap.add_argument("--include", type=Path, help="checked provider headers if other selected libraries expose them")
    a = ap.parse_args()
    work = a.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    builds = (a.stock.resolve(), a.vive.resolve())
    names = ("stock", "checked")
    players = [client(build, work / (name + "-decoder")) for build, name in zip(builds, names)]
    tape_path = work / "original.tape"
    subprocess.run([players[0], "dump", a.samples / "vp5/potter512-400-partial.avi", tape_path],
                   capture_output=True, check=True)
    tape = Tape.read(tape_path)
    # This AVI marks every packet as a keyframe. The VP5 header carries the frame type.
    key = next(p for p in tape.packets if not p[1][0] & 0x80)
    inter = next(p for p in tape.packets if p[1][0] & 0x80)
    headers = work / "headers.bin"
    headers.write_bytes(key[1][:16] + inter[1][:16])
    states, traces = [], []
    for build, name in zip(builds, names):
        exe = state_client(build, work / (name + "-state"), a.include.resolve() if a.include and name == "checked" else None)
        path = work / (name + ".state")
        with path.open("wb") as out:
            p = subprocess.run([exe, headers], stdout=out, stderr=subprocess.PIPE)
        (work / (name + "-state.log")).write_bytes(p.stderr)
        p.check_returncode()
        states.append(path)
        traces.append(p.stderr)
    n = compare_states(*states)
    if traces[0] != traces[1]:
        raise ValueError("callback coverage differs")
    results = {"state_bytes": n, **{k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", traces[0].decode())}}
    if not all(results[k] for k in ("accepted", "changed_size", "rejected", "exhausted")):
        raise ValueError(f"missing decoder-state branch: {results}")
    def play(exe, name, packets):
        path = tape.write(work / (name + ".tape"), packets)
        pixels = work / (name + ".yuv")
        trace = run(exe, path, pixels, 0, 0, len(packets), -1, 0, {"VIVE_VIDEO_CONCEAL": "0"})
        (work / (name + ".log")).write_bytes(trace)
        return pixels.read_bytes(), trace

    # Pristine FFmpeg can retain a broken AVFrame after entropy failure. Its first
    # healthy keyframe in a fresh decoder supplies the independent recovery pixels.
    good, _ = play(players[0], "healthy", [key, inter])
    repaired = client(a.repaired.resolve(), work / "repaired-decoder") if a.repaired else None
    rows = []
    for name, packet in (("short-key", (key[0], key[1][:1])),
                         ("truncated-key", (key[0], key[1][:len(key[1]) // 3])),
                         ("truncated-inter", (inter[0], inter[1][:len(inter[1]) // 3])),
                         ("short-inter", (inter[0], inter[1][:1]))):
        packets = [key, inter, packet, key, inter]
        first, original_trace = play(players[0], name + "-before", packets[:3])
        actual, checked_trace = play(players[1], name, packets)
        # Check every public event through the damaged packet, including the error and range diagnostics.
        marker = rb"(?m)^SEND i=2 [^\n]*"
        left, right = [re.search(marker, trace) for trace in (original_trace, checked_trace)]
        if (not left or not right or original_trace[:left.end()] != checked_trace[:right.end()] or
                first + good != actual):
            raise ValueError(f"{name}: refusal or recovered pixels differ")
        row = {"case": name, "damaged": left.group().decode(), "recovered_bytes": len(good)}
        if repaired:
            row["repaired_native"] = compare(name + "-repaired", (repaired, players[1]), work / (name + ".tape"),
                                             work, count=len(packets), VIVE_VIDEO_CONCEAL="0")
        rows.append(row)
    results["recovery"] = rows
    (work / "report.json").write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results))


if __name__ == "__main__":
    main()
