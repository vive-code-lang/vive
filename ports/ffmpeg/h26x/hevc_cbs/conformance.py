"""Rewrite the HEVC conformance collection and decode edited streams against upstream FATE."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shlex
import subprocess

PREFIX = "hevc-conformance-"


def rewrite(program, path):
    cmd = [program, "-hide_banner", "-nostdin", "-v", "error", "-xerror", "-f", "hevc", "-i", path,
           "-map", "0:v:0", "-c:v", "copy", "-bsf:v", "hevc_metadata=aud=insert", "-f", "hevc", "pipe:1"]
    p = subprocess.run(cmd, capture_output=True)
    messages = re.sub(rb" @ 0x[0-9a-fA-F]+", b"", p.stderr)
    return p.returncode, p.stdout, messages


def fate_commands(build, samples, tests):
    targets = ["fate-" + name for name in tests]
    run = subprocess.run(["make", "-snk", "V=1", "CONFIG_LARGE_TESTS=yes", "SAMPLES=" + str(samples), *targets],
                         cwd=build, check=True, capture_output=True, text=True)
    commands = {}
    for line in run.stdout.splitlines():
        if "fate-run.sh fate-" + PREFIX in line:
            command = shlex.split(line)
            commands[command[1].removeprefix("fate-")] = command
    if set(commands) != set(tests):
        raise ValueError(f"missing upstream FATE recipes: {sorted(set(tests)-commands.keys())}")
    return commands


def run(stock, checked, samples, out):
    original = samples / "hevc-conformance"
    rewritten = out / "samples" / original.name
    rewritten.mkdir(parents=True, exist_ok=True)
    inputs = sorted([*original.glob("*.bit"), *original.glob("*.bin")])
    refs = {p.name for p in (stock / "src/tests/ref/fate").glob(PREFIX + "*")}
    missing = refs - {PREFIX + p.stem for p in inputs}
    if missing:
        raise FileNotFoundError(f"missing HEVC conformance samples for {sorted(missing)}")

    def exercise(path):
        status, encoded, diagnostic = rewrite(stock / "ffmpeg", path)
        other, output, messages = rewrite(checked / "ffmpeg", path)
        if (status, encoded, diagnostic) != (other, output, messages):
            (out / (path.name + ".stock")).write_bytes(encoded)
            (out / (path.name + ".checked")).write_bytes(output)
            raise ValueError(f"{path.name} differs: exits {status}/{other}, output {len(encoded)}/{len(output)}, "
                             f"diagnostics {diagnostic[:300]!r}/{messages[:300]!r}")
        if encoded and status == 0:
            (rewritten / path.name).write_bytes(encoded)
        return {"file": path.name, "exit": status, "bytes": len(encoded), "diagnostic": diagnostic.decode(errors="replace")}

    with ThreadPoolExecutor() as workers:
        rows = list(workers.map(exercise, inputs))
    accepted = {PREFIX + Path(row["file"]).stem for row in rows if row["exit"] == 0 and row["bytes"]}
    tests = sorted(accepted & refs)
    commands = fate_commands(checked, rewritten.parent, tests)
    original_commands = fate_commands(checked, samples, sorted(refs))
    for name in ("edited", "stock-control", "original-control"):
        (out / name / "tests/data/fate").mkdir(parents=True, exist_ok=True)

    def observe(name, cmd, loc):
        p = subprocess.run(cmd, cwd=out / loc, capture_output=True)
        report = out / loc / "tests/data/fate" / (name + ".rep")
        if not report.is_file():
            raise RuntimeError(f"{name} produced no FATE report: {p.stderr[-600:]!r}")
        return p.returncode == 0 and report.read_text().split(":", 2)[1] == "0"

    def decode_original(name):
        return name, observe(name, original_commands[name], "original-control")

    with ThreadPoolExecutor() as workers:
        original_frames = dict(workers.map(decode_original, sorted(refs)))

    def decode(name):
        cmd = commands[name]
        if observe(name, cmd, "edited"):
            return name, "matched"
        control = list(cmd)
        control[4] = str(stock)
        if observe(name, control, "stock-control"):
            raise ValueError(f"{name} decoded differently through the Surface build")
        return name, "native rewrite differs from FATE"

    with ThreadPoolExecutor() as workers:
        decoded = dict(workers.map(decode, tests))
    summary = {"inputs": rows, "original_frame_references": original_frames, "edited_frame_references": decoded,
               "matched_encoded_bytes": sum(r["bytes"] for r in rows)}
    (out / "conformance.json").write_text(json.dumps(summary, indent=2) + "\n")
    rejected = [r["file"] for r in rows if r["exit"] or not r["bytes"]]
    print(f"{len(rows)} registered metadata rewrites match stock status, bytes and errors; "
          f"{len(accepted)} nonempty successful streams, {summary['matched_encoded_bytes']} bytes")
    print(f"{sum(original_frames.values())}/{len(refs)} original streams matched upstream decoded pictures")
    print(f"{sum(v == 'matched' for v in decoded.values())}/{len(refs)} edited streams matched upstream decoded pictures")
    if rejected:
        print("Both builds refused or emitted empty output for", ", ".join(rejected))
    for name, reason in decoded.items():
        if reason != "matched":
            print(name, reason)
    failed_originals = [name for name, passed in original_frames.items() if not passed]
    if failed_originals:
        raise ValueError(f"original decoded references failed: {failed_originals}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for n in ("stock", "checked", "samples", "out"):
        p.add_argument(n, type=Path)
    a = p.parse_args()
    run(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.out.resolve())
