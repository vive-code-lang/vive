#!/usr/bin/env python3
"""Clock the original three registered JPEG-LS decoders and complete FFmpeg commands."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[2])]
import build
import history
from model import cache_path
from benchmarks.studies.ffmpeg.video.media import CHARLS, FATE


def media(directory):
    directory.mkdir(parents=True, exist_ok=True)
    for name in history.STREAMS:
        target = directory / name
        if target.is_file():
            continue
        url = ("https://fate-suite.ffmpeg.org/" + FATE[name] if name in FATE else
               "https://raw.githubusercontent.com/team-charls/charls/2.4.2/" + CHARLS[name])
        with tempfile.TemporaryDirectory(dir=directory) as temporary:
            download = Path(temporary) / name
            subprocess.run(["curl", "-fLsS", "--retry", "2", "--connect-timeout", "12",
                            "--max-time", "90", url, "-o", download], check=True)
            download.replace(target)
    return {name: directory / name for name in history.STREAMS}


def verify_frames(sdks, inputs, work):
    outputs = {}
    for name, stream in inputs.items():
        reference = None
        for role, sdk in sdks.items():
            command = [sdk / "ffmpeg", "-nostdin", "-v", "error", "-threads", "1", "-flags", "+bitexact",
                       "-idct", "simple", "-i", stream, "-map", "0:v:0", "-fps_mode", "passthrough",
                       "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
            pixels = subprocess.check_output(command)
            if len(pixels) != history.STREAMS[name][1] or reference is not None and pixels != reference:
                raise ValueError((role, name, "complete decoded frame"))
            reference = pixels
            path = work / "frames" / role / (name + ".raw")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(pixels)
        outputs[name] = {"input_bytes": stream.stat().st_size, "decoded_bytes": len(reference),
                         "identical_roles": list(sdks)}
    return outputs


def measure(args, operator, sdks, inputs, work):
    work.mkdir(parents=True, exist_ok=True)
    frames = verify_frames(sdks, inputs, work)
    per_order = 6 if args.full else 1
    command = [sys.executable, operator / build.OPERATORS / "bench.py", "--work", work,
               "--cpu", str(args.cpu), "--per-order", str(per_order)]
    for role in history.ROLES:
        command.extend(("--" + role, sdks[role]))
    for name, film in inputs.items():
        command.extend(("--input", film, str(history.STREAMS[name][0])))
    with (work / "producer.log").open("w") as log:
        subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=True)
    cells = json.loads((work / "timing.json").read_bytes())
    return {"grade": history.grade(cells, per_order), "full_frames": frames, "raw": cells,
            "producer_command": list(map(str, command)), "cpu": args.cpu, "sibling": cells[0]["sibling"],
            "setup_witness_children": 3 * len(cells), "preflight_commands": 3 * len(inputs)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--history", action="store_true", help="regrade the 292 original offers")
    modes.add_argument("--stage-only", action="store_true", help="restore the original issuer and port sources")
    modes.add_argument("--emit-only", action="store_true", help="issue both registered local headers")
    parser.add_argument("--full", action="store_true", help="admit all 36 original triads per stream and scope")
    parser.add_argument("--repo", type=Path, default=build.ROOT)
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE"))
    parser.add_argument("--media", type=Path, help="flat directory containing the four FATE/CharLS inputs")
    parser.add_argument("--sdk-root", type=Path, help="prepared stock-default, contexts-default and contexts-root SDKs")
    parser.add_argument("--archive", type=Path, help="original FFmpeg n8.1.1 source tarball")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--native", type=Path, help="already built 499b83af nativeC")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--work", type=Path, help="retain original clients, full decoded frames and trial tape")
    parser.add_argument("--original-tape", type=Path, help="compare the public source tables to the October JSON")
    parser.add_argument("--out", type=Path, help="write the full JSON observation")
    args = parser.parse_args()
    if args.history:
        result = {"historical": history.history(args.repo, args.original_tape)}
    else:
        cache = cache_path(args.cache) / "historical/reservation-products/jpegls-placement"
        operator = build.source(args.repo, cache, "operator")
        core = build.source(args.repo, cache, "issuer") / "core"
        result = {"sources": {k: {f: v[f] for f in ("original", "base", "restored_files")}
                              for k, v in build.INPUTS.items()}}
        if not args.stage_only:
            if platform.system() != "Linux":
                parser.error("the original FFmpeg programs and CPU clocks require Linux")
            if args.sdk_root is None or args.emit_only:
                links = build.emit(cache, operator, core, args.lake, args.native)
                result["issued_headers"] = {role: str(path) for role, path in links.items()}
            if not args.emit_only:
                if args.cpu is None:
                    args.cpu = min(os.sched_getaffinity(0))
                if args.sdk_root:
                    names = ("stock-default", "contexts-default", "contexts-root")
                    sdks = {role: args.sdk_root.resolve() / name for role, name in zip(history.ROLES, names)}
                else:
                    sdks = build.sdks(cache, args.archive, args.jobs)
                inputs = media((args.media or cache / "media").resolve())
                with tempfile.TemporaryDirectory(prefix="vive-jpegls-placement-") as temporary:
                    result["live"] = measure(args, operator, sdks, inputs, (args.work or Path(temporary)).resolve())
    report = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(report)
    else:
        print(report, end="")


if __name__ == "__main__":
    main()

