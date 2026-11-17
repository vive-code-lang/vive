"""Compare real FFplay device negotiations and every byte pushed to its audio queue."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from play.upstream.observer import observed_player
from play.upstream.reader.check import fixture


def inject(source):
    start = "static int opt_add_vfilter("
    queue = "static void frame_queue_push(FrameQueue *f)\n{"
    main = "int main(int argc, char **argv)\n{"
    for marker in (start, queue, main):
        assert source.count(marker) == 1, marker
    source = source.replace(start, (HERE / "tests/observe.h").read_text() + "\n" + start)
    source = source.replace(queue, queue + "\n    observe_audio_frame(&f->queue[f->windex]);")
    return source.replace(main, main + """
    if (getenv("VIVE_AUDIO_FORMATS")) {
        int64_t channels[] = {0, 1, 2, 6, INT64_MAX};
        for (int a = -2; a < AV_SAMPLE_FMT_NB + 2; a++)
            for (int b = -2; b < AV_SAMPLE_FMT_NB + 2; b++)
                for (int i = 0; i < FF_ARRAY_ELEMS(channels); i++)
                    for (int j = 0; j < FF_ARRAY_ELEMS(channels); j++)
                        putchar('0' + !!cmp_audio_fmts(a, channels[i], b, channels[j]));
        return 0;
    }
""")


def run(exe, media, case, env, work):
    label, options, channels, reject, obtained, expected = case
    frames = work / (label + ".frames")
    attempts = work / (label + ".attempts")
    frames.unlink(missing_ok=True)
    attempts.unlink(missing_ok=True)
    env = env | {"VIVE_AUDIO_FRAMES": str(frames), "VIVE_AUDIO_ATTEMPTS": str(attempts),
                 "VIVE_AUDIO_REJECT": str(reject)}
    if channels is not None:
        env["SDL_AUDIO_CHANNELS"] = str(channels)
    if label in ("no-pts", "negative-pts", "no-position"):
        env["VIVE_AUDIO_FRAME_FIELDS"] = label
    if obtained:
        env["VIVE_AUDIO_OBTAINED"] = obtained
    args = [exe, "-hide_banner", "-autoexit", "-nodisp", "-nostats", "-sn", *options, media]
    result = subprocess.run(args, env=env, capture_output=True, timeout=15)
    messages = (b"SDL_OpenAudio (", b"Invalid sample rate", b"SDL advised", b"No more combinations",
                b"av_samples_get_buffer_size failed", b"No such filter")
    errors = []
    for line in result.stderr.splitlines():
        if any(term in line for term in messages):
            if line.startswith(b"[AVFilterGraph @ "):
                line = line.partition(b"] ")[2]
            errors.append(line.decode(errors="replace"))
    tries = [list(map(int, line.split())) for line in attempts.read_text().splitlines()] if attempts.exists() else []
    payload = frames.read_bytes() if frames.exists() else b""
    offset = total = count = 0
    header = struct.Struct("=9q")
    while offset < len(payload):
        *_, samples, size = header.unpack_from(payload, offset)
        assert samples > 0 and size >= samples, (label, samples, size)
        count += 1
        total += samples
        offset += header.size + size
    assert offset == len(payload)
    assert bool(payload) == expected, (label, tries, result.stderr[-1200:])
    return {"exit": result.returncode, "attempts": tries, "frames": count, "samples": total, "errors": errors}, payload


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "encoder", "sdl-prefix", "out"):
        parser.add_argument("--" + arg, required=True, type=Path)
    args = parser.parse_args()
    work = args.out.resolve()
    work.mkdir(parents=True, exist_ok=True)
    media = fixture(args.encoder.resolve(), work)
    env = {key: value for key, value in os.environ.items() if key != "SDL_AUDIO_CHANNELS"}
    env.update(SDL_VIDEODRIVER="dummy", SDL_AUDIODRIVER="dummy", SDL_RENDER_DRIVER="software")
    for key in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
        env[key] = str(args.sdl_prefix.resolve() / "lib") + os.pathsep + env.get(key, "")
    with ThreadPoolExecutor() as pool:
        binaries = list(pool.map(lambda pair: observed_player(pair[1], work / pair[0], inject),
                                 (("stock", args.stock), ("vive", args.vive))))
    matrices = [subprocess.check_output([exe], env=env | {"VIVE_AUDIO_FORMATS": "1"}) for exe in binaries]
    assert matrices[0] == matrices[1] and set(matrices[0]) == {48, 49}
    resample = ["-af", "aresample=96000,volume=0.5"]
    cases = [
        ("first", ["-ast", "a:0"], None, 0, "", True),
        ("second", ["-ast", "a:1"], None, 0, "", True),
        ("filtered", ["-af", "aformat=sample_fmts=fltp,volume=0.5,aresample=44100"], None, 0, "", True),
        ("seek", ["-ss", "0.2", "-ast", "a:1"], 2, 0, "", True),
        ("channel-retry", resample, 6, 2, "", True),
        ("rate-retry", resample, 2, 3, "", True),
        ("exhaust", resample, 2, 100, "", False),
        ("invalid-count", [], 0, 0, "", False),
        ("invalid-format", [], None, 0, "format", False),
        ("invalid-obtained-channels", [], None, 0, "channels", False),
        ("invalid-obtained-rate", [], None, 0, "rate", False),
        ("stereo-device", [], None, 0, "stereo", True),
        ("other-device-rate", [], None, 0, "frequency", True),
        ("no-pts", [], None, 0, "", True),
        ("negative-pts", [], None, 0, "", True),
        ("no-position", [], None, 0, "", True),
        ("invalid-filter", ["-af", "absent_filter"], None, 0, "", False),
    ]
    evidence = {"format_comparisons": len(matrices[0]), "cases": {}}
    with ThreadPoolExecutor() as pool:
        pending = [(case, [pool.submit(run, exe, media, case, env, exe.parent) for exe in binaries]) for case in cases]
        for case, futures in pending:
            stock, vive = (f.result() for f in futures)
            assert stock[0] == vive[0], (case[0], stock[0], vive[0])
            assert stock[1] == vive[1], (case[0], "audio queue differs")
            evidence["cases"][case[0]] = vive[0]
    results = evidence["cases"]
    assert [row[0] for row in results["channel-retry"]["attempts"]] == [6, 4, 2]
    assert [row[:2] for row in results["rate-retry"]["attempts"]] == [[2, 96000], [1, 96000], [2, 48000], [1, 48000]]
    assert results["first"]["samples"] == results["second"]["samples"] == 8000
    assert (binaries[0].parent / "first.frames").read_bytes() != (binaries[0].parent / "second.frames").read_bytes()
    assert results["filtered"]["samples"] > results["first"]["samples"]
    header = struct.Struct("=9q")
    def first_frame(label):
        return header.unpack_from((binaries[0].parent / (label + ".frames")).read_bytes())
    assert first_frame("stereo-device")[4] == 2 and first_frame("other-device-rate")[5] == 11025
    assert first_frame("no-pts")[2] == 0x7ff8000000000000 and first_frame("negative-pts")[2] < 0
    assert first_frame("no-position")[1] == -1
    report = work / "qualification.json"
    report.write_text(json.dumps(evidence, indent=2) + "\n")
    print(f"{len(cases)} FFplay audio runs and {len(matrices[0])} format comparisons matched")


if __name__ == "__main__":
    main()
