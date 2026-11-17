"""Run the pinned Monkey's Audio FATE targets and compare public decoder chunk sizes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from ape.decoder.cursor_oracle import build as corrected_stock


def fate(stock, checked, samples, out):
    targets = ["fate-lossless-monkeysaudio", "fate-cover-art-ape"]
    listing = subprocess.check_output(["make", "-sn", "V=1", f"SAMPLES={samples}", *targets],
                                      cwd=stock, text=True)
    jobs = [shlex.split(line) for line in listing.splitlines()
            if line.split(" ", 1)[0].endswith("/fate-run.sh")]
    if len(jobs) != 15:
        raise RuntimeError(f"expected 14 Monkey's Audio decoder tests and the APE cover-art test, found {len(jobs)}")
    for mode, binary in (("stock", stock), ("surface", checked)):
        cwd = out / mode
        (cwd / "tests/data/fate").mkdir(parents=True, exist_ok=True)
        for local, source in (("ffmpeg", binary / "ffmpeg"), ("ffprobe", binary / "ffprobe"),
                              ("tests/base64", stock / "tests/base64")):
            alias = cwd / local
            if alias.is_symlink():
                alias.unlink()
            alias.symlink_to(source)

    def execute(task):
        mode, binary, original = task
        cmd = original.copy()
        cwd = out / mode
        cmd[4] = str(cwd)
        run = subprocess.run(cmd, cwd=cwd, capture_output=True)
        if run.returncode:
            (cwd / (cmd[1] + ".log")).write_bytes(run.stdout + run.stderr)
        return {"target": cmd[1], "mode": mode, "exit": run.returncode}

    with ThreadPoolExecutor() as pool:
        return list(pool.map(execute, ((m, b, j) for j in jobs for m,b in
                                       (("stock", stock), ("surface", checked)))))


def decode(binary, path, fmt, size):
    cmd = [binary / "ffmpeg", "-nostdin", "-v", "error", "-threads", "1",
           "-err_detect", "crccheck", "-max_samples", size, "-i", path,
           "-map", "0:a:0", "-c:a", "pcm_" + fmt, "-f", fmt, "pipe:1"]
    p = subprocess.run(cmd, capture_output=True)
    log = re.sub(rb" @ 0x[\da-fA-F]+\]", b"]", p.stderr)
    return p.returncode, p.stdout, sorted(log.splitlines())


def compare(path, stock, checked, cursor):
    info = json.loads(subprocess.check_output([stock / "ffprobe", "-v", "error", "-select_streams", "a:0",
        "-show_entries", "stream=channels,bits_per_raw_sample", "-of", "json", path]))["streams"][0]
    source = path.read_bytes()
    header = source.index(b"MAC ") + 4
    version = int.from_bytes(source[header:header+2], "little")
    depth = int(info["bits_per_raw_sample"])
    fmt = {8: "u8", 16: "s16le", 24: "s32le"}[depth]
    original = decode(stock, path, fmt, "all")
    rows = []
    for chunk in (("all", "4608", "997") if version >= 3900 else ("all",)):
        ref = original if chunk == "all" else decode(stock, path, fmt, chunk)
        got = decode(checked, path, fmt, chunk)
        same = ref == got
        corrected = None if same else decode(cursor, path, fmt, chunk)
        common = min(len(original[1]), len(got[1]))
        rows.append({"file": path.name, "version": version, "depth": depth, "channels": info["channels"],
                     "max_samples": chunk, "stock_status": ref[0], "surface_status": got[0],
                     "pcm_bytes": len(got[1]), "stock_bytes": len(ref[1]), "equal": same,
                     "cursor_control_equal": corrected == got if corrected is not None else None,
                     "full_frame_common_bytes": common, "pcm_matches_common_full_frames": original[1][:common] == got[1][:common],
                     "stock_pcm_matches_its_full_frame": original[1] == ref[1],
                     "diagnostics_match": ref[2] == got[2]})
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    a = p.parse_args()
    stock, checked, samples, out = (x.resolve() for x in (a.stock, a.checked, a.samples, a.out))
    out.mkdir(parents=True, exist_ok=True)
    targets = fate(stock, checked, samples, out)
    _, control = corrected_stock(stock, out / "upstream-cursor")
    inputs = sorted([*samples.glob("lossless-audio/*.ape"), *samples.glob("cover_art/*.ape")])
    with ThreadPoolExecutor() as pool:
        rows = [r for group in pool.map(lambda f: compare(f, stock, checked, control.parent), inputs) for r in group]
    report = {"fate": targets, "decoding": rows}
    (out / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{sum(r['exit'] == 0 for r in targets)}/{len(targets)} FATE invocations; "
          f"{sum(r['equal'] for r in rows)}/{len(rows)} exact stock decoder comparisons, "
          f"{sum(bool(r['cursor_control_equal']) for r in rows)} matching the corrected upstream cursor")
    raise SystemExit(int(any(r["exit"] for r in targets) or
                         any(not (r["equal"] or r["cursor_control_equal"]) for r in rows)))
