"""Compare two-stream Matroska recoding against stock and the authored PCM samples."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import wave

PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT))
from encode.check import arguments, make_clip
from recode.stock_check import FPS, WIDTH, HEIGHT
from remux.check import compare_output, decoded, frames, good, packets, probe, same, timeline

# Pictures, PCM samples, audio offset in milliseconds, audio first in the input.
CASES = {"audio_first_eof": (29, 5489, 0, False),
         "video_first_eof": (4, 20113, 0, False),
         "offset_audio": (12, 12547, 73, True)}


def make_input(ffmpeg, work, name, pictures, samples, offset, audio_first):
    clip = make_clip(work, name, WIDTH, HEIGHT, FPS, pictures, "motion")
    video = work / (name + "-video.mkv")
    good([ffmpeg, "-v", "error", "-y", *arguments(clip.path, video, threads=1)])
    pcm = b"".join(struct.pack("<h", (i * 7919 + i // 17) % 65536 - 32768) for i in range(samples))
    wav = work / (name + ".wav")
    with wave.open(str(wav), "wb") as w:
        w.setparams((1, 2, 48000, samples, "NONE", ""))
        w.writeframes(pcm)
    maps = ["1:a:0", "0:v:0"] if audio_first else ["0:v:0", "1:a:0"]
    source = work / (name + "-input.mkv")
    good([ffmpeg, "-v", "error", "-y", "-i", video, "-itsoffset", f"{offset / 1000:.3f}",
          "-i", wav, "-map", maps[0], "-map", maps[1], "-c", "copy", "-f", "matroska", source])
    return source, pcm


def command(exe, source, output):
    return [exe, "-v", "error", "-y", "-threads:v", "1", "-f", "matroska", "-i", source,
            "-map", "0:v:0", "-map", "0:a:0", "-c:v", "mpeg4", "-bf", "2", "-g", "12",
            "-q:v", "3", "-threads:v", "1", "-c:a", "copy", "-f", "matroska", output]


def check_profile(stock, ffprobe, app, work):
    first = work / "audio_first_eof-input.mkv"
    other = work / "offset_audio-input.mkv"
    multi = work / "two-audio.mkv"
    good([stock, "-v", "error", "-y", "-i", first, "-i", other, "-map", "0:v", "-map", "0:a",
          "-map", "1:a", "-c", "copy", multi])
    ref, out = work / "two-audio-stock.mkv", work / "two-audio-vive.mkv"
    good(command(stock, multi, ref))
    good(command(app, multi, out))
    compare_output("first of two audio streams", probe(ffprobe, out), probe(ffprobe, ref))
    same("only selected audio is copied", decoded(stock, out, "a", ""), decoded(stock, first, "a", ""))

    invalid = work / "wrong-first.mkv"
    good([stock, "-v", "error", "-y", "-i", multi, "-map", "0:v", "-map", "0:a:0", "-map", "0:a:1",
          "-c", "copy", "-c:a:0", "pcm_s16le", "-ar:a:0", "32000", invalid])
    streams = probe(ffprobe, invalid)["streams"]
    same("wrong first audio and supported second", [s["sample_rate"] for s in streams[1:]], ["32000", "48000"])
    for source in (invalid, work / "audio_first_eof-video.mkv"):
        dest = work / (source.stem + "-refused.mkv")
        dest.write_bytes(b"previous destination")
        refused = subprocess.run(command(app, source, dest), capture_output=True, timeout=10)
        (work / (source.stem + "-refused.log")).write_bytes(refused.stderr)
        same("missing or unsupported first audio refuses", refused.returncode, 1)
        same("refused before destination acquisition", dest.read_bytes(), b"previous destination")


def run(stock, ffprobe, app, work):
    work.mkdir(parents=True, exist_ok=True)
    result = {}
    for name, (count, samples, offset, first) in CASES.items():
        source, pcm = make_input(stock, work, name, count, samples, offset, first)
        src = probe(ffprobe, source)
        audio_in = next(s["index"] for s in src["streams"] if s["codec_type"] == "audio")
        reference = work / (name + "-stock.mkv")
        good(command(stock, source, reference))
        ref = probe(ffprobe, reference)
        same(name + " stream order", [s["codec_name"] for s in ref["streams"]], ["mpeg4", "pcm_s16le"])
        audio = packets(ref, 1)
        same(name + " copied audio payload and clock", [(p["pts"], p["duration"], p["data"]) for p in audio],
             [(p["pts"], p["duration"], p["data"]) for p in packets(src, audio_in)])
        same(name + " authored PCM", decoded(stock, reference, "a", ""), pcm)
        display = frames(ffprobe, reference)
        same(name + " displayed pictures", len(display), count)
        raw = probe(ffprobe, reference, nofill=True)
        if app:
            out = work / (name + "-vive.mkv")
            good(command(app, source, out))
            compare_output(name, probe(ffprobe, out), ref)
            compare_output(name + " unfilled clocks", probe(ffprobe, out, nofill=True), raw)
            same(name + " displayed clocks and picture types",
                 [(f["best_effort_timestamp"], f["pict_type"]) for f in frames(ffprobe, out)],
                 [(f["best_effort_timestamp"], f["pict_type"]) for f in display])
            same(name + " displayed pixels", decoded(stock, out, "v", "yuv420p"),
                 decoded(stock, reference, "v", "yuv420p"))
            same(name + " decoded PCM", decoded(stock, out, "a", ""), pcm)
        result[name] = {"pictures": count, "samples": samples, "audio_offset_ms": offset,
                        "audio_input_index": audio_in, "packets": timeline(ref),
                        "unfilled_packets": timeline(raw), "checked_app": bool(app)}
    if app:
        check_profile(stock, ffprobe, app, work)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build", type=Path, required=True)
    parser.add_argument("--app", type=Path)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    report = run(args.stock_build / "ffmpeg", args.stock_build / "ffprobe", args.app, args.work)
    (args.work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    for case, r in report.items():
        print(case, r["pictures"], r["samples"], len(r["packets"]), "candidate" if args.app else "stock")
