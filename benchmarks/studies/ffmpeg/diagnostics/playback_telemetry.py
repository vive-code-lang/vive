"""Grade the original FFplay presentation telemetry and optionally replay the retained Mac actors."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
from types import SimpleNamespace
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "ports/ffmpeg/play"))
from check import capture, pcm_prefix, samples
from control_check import event_controls, public_clocks
from video_check import video_checks

QUALIFIERS = {
    "m5-release": "qualification.json", "m5-sanitized": "sanitize.json",
    "linux-release": "linux-x86_64/qualification.json", "linux-sanitized": "linux-x86_64/sanitize.json",
    "m5-checked-color": "checked-color/qualification.json", "m5-checked-color-sanitized": "checked-color/sanitize.json",
}
MAC_ACTORS = {
    "m5-release": ("pipe-release", "selected-tests", "selected.json"),
    "m5-sanitized": ("pipe-san", "selected-san-tests", "selected-san.json"),
    "m5-checked-color": ("checked-color/release", "checked-color/release-tests", "checked-color/release.json"),
    "m5-checked-color-sanitized": ("checked-color/sanitize", "checked-color/sanitize-tests", "checked-color/sanitize.json"),
}


def leading_silence_fields(value):
    if isinstance(value, list):
        return sum(leading_silence_fields(item) for item in value)
    if isinstance(value, dict):
        return int("initial_silence_frames" in value) + sum(leading_silence_fields(item) for item in value.values())
    return 0


def grade_history(results):
    qualifiers = {}
    for name, file in QUALIFIERS.items():
        data = json.loads((results / file).read_text())
        counts = Counter()
        for row in data["video"]:
            pts = row["expected_pts"]
            counts["expected_pts"] += len(pts)
            for arm in ("stock", "vive"):
                offsets = row[arm + "_texture_offsets_us"]
                if len(offsets) != len(pts) or offsets and (offsets[0] or offsets != sorted(offsets)):
                    raise ValueError(f"{file} has inconsistent upload offsets for {row['name']}/{arm}")
                if len(pts) >= 3:
                    rate, scale = row["fps"]
                    expected = (pts[-1] - pts[0]) * scale / rate * 1e6
                    if abs(offsets[-1] - expected) >= max(130000, expected * .35):
                        raise ValueError(f"{file} failed the original cadence grade for {row['name']}/{arm}")
                counts[arm + "_texture_offsets_us"] += len(offsets)
        for arm in ("stock", "vive"):
            events = data["event_controls"][arm]
            if events["pause"]["nonzero_inside"] or events["default_at_eof"]["remained_open_until_quit_us"] <= events["default_at_eof"]["nominal_audio_us"]:
                raise ValueError(f"{file} failed its pause or EOF history for {arm}")
            for field in ("paused_us", "remained_open_until_quit_us", "nominal_audio_us"):
                counts[field] += 1
        clocks = data["public_clocks"]
        for field in ("vive_audio_clock_seconds", "stock_master_clock_seconds"):
            counts[field] = len(clocks[field])
        counts["initial_silence_frames"] = leading_silence_fields(data)
        counts["quit_after_ms"] = sum("quit_after_ms" in data[key] for key in ("stalled_audio_quit", "stalled_video_quit"))
        qualifiers[name] = {"source": file, "physical_oracle_cases": len(data["video"]), "fields": dict(counts)}
    timing = json.loads((results / "timing.json").read_text())
    return {"qualification": qualifiers, "counts": dict(sum((Counter(v["fields"]) for v in qualifiers.values()), Counter())),
            "process_study": {"source": "timing.json", "cohorts": len(timing["cohorts"]),
                              "timed_children": sum(not row["warmup"] for row in timing["rows"]),
                              "warmup_children": sum(row["warmup"] for row in timing["rows"])}}


def replay(cache, artifacts, results):
    stock = cache / "stock/ffplay"
    reports = {}
    for role, (executable, tests, source_receipt) in MAC_ACTORS.items():
        directory = artifacts / role
        directory.mkdir(parents=True)
        shutil.copyfile(cache / tests / "pcm16-8000-1-file.wav", directory / "pcm16-8000-1-file.wav")
        args = SimpleNamespace(stock=stock, vive=cache / executable / "vive-ffplay", sdl_prefix=cache / "sdl",
                               shim=cache / tests / "capture.dylib")
        retained = json.loads((cache / source_receipt).read_text())
        published = json.loads((results / QUALIFIERS[role]).read_text())
        if any(retained[k] != published[k] for k in ("video", "event_controls")):
            raise ValueError(f"The retained {role} qualifier differs from its published actor history")
        report = {"program": executable + "/vive-ffplay", "executable_bytes": args.vive.stat().st_size,
                  "original_receipt": source_receipt, "video": video_checks(args, directory, only=("rational-rate",)),
                  "public_clocks": public_clocks(args, directory)}
        if role == "m5-release":
            report["event_controls"] = event_controls(args, directory)
            _, expected = samples(8000, 1, 4096, 2)
            audio = cache / "selected-tests/pcm16-8000-1-file.wav"
            pcm = {}
            for arm, actor in (("stock", stock), ("vive", args.vive)):
                process, physical, callbacks, device, _ = capture(actor, arm == "stock", audio, None, "wav", [],
                                                      args.sdl_prefix, args.shim, directory / ("audio-" + arm))
                if process.returncode:
                    raise RuntimeError(process.stderr.decode())
                pcm[arm] = dict(pcm_prefix(physical, expected, 2, 4096 if arm == "stock" else 0),
                                sdl_device=device, callbacks=sum(row.startswith("callback ") for row in callbacks))
            report["physical_pcm"] = pcm
        reports[role] = report
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, help="original ffplay-workload directory with retained Mac players and SDL shims")
    parser.add_argument("--artifacts", type=Path, help="new directory for physical textures, rendered screens and PCM")
    parser.add_argument("--output", type=Path, help="write the field census and fresh functional observations")
    args = parser.parse_args()
    results = ROOT / "ports/ffmpeg/play/results"
    report = {"kind": "headless playback conformance telemetry", **grade_history(results)}
    if args.cache:
        if args.artifacts is None:
            parser.error("--cache needs --artifacts to retain the original pixel and PCM witnesses")
        report["fresh"] = replay(args.cache.resolve(), args.artifacts.resolve(), results)
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
        print(json.dumps({"output": str(args.output), "counts": report["counts"], "fresh_roles": len(report.get("fresh", {}))}))
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
