"""Compare the stock and Surface-backed FFplay commands on the SDL dummy device."""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace

PLAY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PLAY))
from check import HEADER, capture, pcm_prefix, samples, shim_env, wave_file
from control_check import event_controls
from video_check import video_checks


def decoded_audio(args, directory):
    raw, expected = samples(8000, 1, 4096, 2)
    wave = directory / "input.wav"
    wave.write_bytes(wave_file(8000, 1, 2, raw))
    cases = {}
    for name, seek in (("file", 0), ("pipe", 0), ("file-seek", 512)):
        traces = []
        for arm, program in (("stock", args.stock), ("vive", args.vive)):
            piped = name == "pipe"
            run, output, _, device, _ = capture(
                program, True, "-" if piped else str(wave), wave.read_bytes() if piped else None,
                "wav", ["-ss", "0.064"] if seek else [], args.sdl_prefix, args.shim,
                directory / f"pcm-{arm}-{name}",
            )
            frames = HEADER.findall(run.stderr)
            assert run.returncode == 0 and not run.stdout and device and frames, (name, arm, run.stderr)
            assert int(frames[0][0]) == seek and sum(int(n) for _, _, n, _ in frames) == 4096 - seek
            # SDL can close with decoded samples still in the device queue.
            assert pcm_prefix(output, expected[seek * 2:], 2, 1024)["matched_frames"] > 0
            traces.append([(int(pts), int(n), checksum.decode()) for pts, _, n, checksum in frames])
        assert traces[0] == traces[1], name
        cases[name] = traces[0]
    return cases


def option_errors(args, directory):
    wave = str(directory / "input.wav")
    cases = {"clock": ["-sync", "unrecognized", wave], "display": ["-showmode", "unrecognized", wave],
             "codec": ["-codec:z", "rawvideo", wave], "format": ["-f", "unrecognized", wave],
             "second-input": [wave, wave]}
    statuses = {}
    for name, options in cases.items():
        rows = []
        for program in (args.stock, args.vive):
            r = subprocess.run([program, "-hide_banner", "-nostats", "-autoexit", *options],
                               capture_output=True, env=shim_env(args.sdl_prefix))
            rows.append((r.returncode, r.stdout, r.stderr))
        assert rows[0] == rows[1] and rows[0][0] != 0, (name, rows)
        statuses[name] = rows[0][0]
    return statuses


def subtitle_overlays(args, directory):
    clip = args.subtitle
    if clip is None:
        sys.path.insert(0, str(PLAY.parents[2]))
        media = import_module("benchmarks.studies.ffmpeg.reservation_products.filters.ffplay-callbacks.media")
        fixture = SimpleNamespace(exe=lambda products, role: args.stock.with_name("ffmpeg"))
        clip = media.inputs(fixture, SimpleNamespace(inputs={}), directory, "registered", {"@subtitle"})["@subtitle"]

    def displays(program, dest, subtitles):
        for suffix in (".tsv", ".screen"):
            Path(str(dest) + suffix).unlink(missing_ok=True)
        env = shim_env(args.sdl_prefix, args.shim, dest) | {"VIVE_PLAY_READBACK": "1"}
        subprocess.run([program, "-nostats", "-hide_banner", "-v", "error", "-autoexit", "-noframedrop",
                        "-threads", "1", "-filter_threads", "1", "-x", "193", "-y", "109",
                        "-sync", "video", "-showmode", "video", *([] if subtitles else ["-sn"]),
                        "-t", "2.6", clip], capture_output=True, env=env, check=True)
        rows = Path(str(dest) + ".tsv").read_text().splitlines()
        pixels = Path(str(dest) + ".screen").read_bytes()
        offset = 0
        frames = []
        for row in rows:
            if row.startswith("present "):
                width, height = map(int, row.split()[-2:])
                size = width * height * 4
                frame = pixels[offset:offset + size]
                assert len(frame) == size
                offset += size
                # An SDL expose event may redraw the currently visible image.
                if not frames or frames[-1] != frame:
                    frames.append(frame)
        assert offset == len(pixels) and frames
        return frames

    images = {}
    for enabled in (False, True):
        a = displays(args.stock, directory / f"pgs-stock-{enabled}", enabled)
        b = displays(args.vive, directory / f"pgs-vive-{enabled}", enabled)
        assert a == b, ("subtitle texture", enabled, len(a), len(b))
        images[enabled] = a
    assert len(images[False]) == len(images[True]) and images[False] != images[True]
    return {"presented_frames": len(images[True]), "rgba_bytes": sum(map(len, images[True])),
            "changed_by_subtitles": sum(a != b for a, b in zip(images[False], images[True]))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True, help="combined FFmpeg stock/vive build root")
    parser.add_argument("--sdl-prefix", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--subtitle", type=Path, help="reuse the synthetic PGS movie from the FFplay study")
    args = parser.parse_args()
    args.sdl_prefix = args.sdl_prefix.resolve()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    args.stock = args.build.resolve() / "stock/ffplay"
    args.vive = args.build.resolve() / "vive/ffplay"
    darwin = sys.platform == "darwin"
    args.shim = work / ("capture.dylib" if darwin else "capture.so")
    lib = args.sdl_prefix / "lib"
    subprocess.run([args.cc, "-O2", "-dynamiclib" if darwin else "-shared", "-fPIC",
                    "-I", args.sdl_prefix / "include/SDL2", PLAY / "capture.c", "-L", lib,
                    "-lSDL2", *([] if darwin else ["-ldl"]), f"-Wl,-rpath,{lib}", "-o", args.shim],
                   check=True)
    numbers = work / "numerics"
    subprocess.run([args.cc, "-O2", "-std=c11", "-frounding-math", "-ffp-contract=off",
                    PLAY / "registered/numerics.c", args.build.resolve() / "link/libvive_ffplay_playback.a",
                    "-lm", "-o", numbers], check=True)
    result = {"numerics": subprocess.check_output([numbers], text=True).strip(),
              "decoded_audio": decoded_audio(args, work), "option_status": option_errors(args, work),
              "video": video_checks(args, work, only=("color", "odd-full-range", "rational-rate", "seek", "inclusive")),
              "controls": event_controls(args, work), "subtitle_overlay": subtitle_overlays(args, work)}
    (work / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(result['decoded_audio'])} audio, {len(result['option_status'])} option errors, "
          f"{len(result['video'])} video, {len(result['controls']['stock'])} interactive controls")


if __name__ == "__main__":
    main()
