"""Compare registered whisper transcription with real whisper.cpp models and JFK audio."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
import wave

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avfilter.linked_tests import linked_tests

RATE = 16_000
START = 20_000


@dataclass
class Result:
    status: int
    audio: bytes
    metadata: bytes
    transcript: bytes
    log: bytes


def audio_sample(path):
    with wave.open(str(path), "rb") as source:
        if (source.getnchannels(), source.getframerate(), source.getsampwidth()) != (1, RATE, 2):
            raise ValueError("expected the whisper.cpp 16 kHz mono PCM16 JFK recording")
        samples = source.readframes(source.getnframes())
    return b"".join(struct.pack("<f", x / 32768) for x, in struct.iter_unpack("<h", samples))


def read(path):
    return path.read_bytes() if path.is_file() else b""


def render(exe, source, folder, settings, packet, fmt, *, destination="file", auto=True,
           channels=1, rate=RATE, origin=START):
    folder.mkdir(exist_ok=True)
    audio, meta, words = (folder / name for name in ("audio.f32", "metadata", "transcript"))
    for path in (audio, meta, words):
        path.unlink(missing_ok=True)
    opts = {"use_gpu": 0, "language": "en", **settings, "format": fmt}
    if destination != "none":
        opts["destination"] = words if destination == "file" else destination
    options = ":".join(f"{key}='{value}'" for key, value in opts.items())
    graph = (f"asetnsamples=n={packet}:p=0,asetpts=PTS{origin:+d},whisper={options},"
             f"ametadata=mode=print:file='{meta}'")
    args = [exe, "-nostdin", "-hide_banner", "-loglevel", "info", "-y", "-copyts",
            "-filter_threads", "4", "-f", "f32le", "-ar", str(rate), "-ac", str(channels), "-i", source]
    if not auto:
        args.append("-noauto_conversion_filters")
    run = subprocess.run([*args, "-af", graph, "-c:a", "pcm_f32le", "-f", "f32le", audio],
                         capture_output=True)
    return Result(run.returncode, read(audio), read(meta), run.stdout if destination == "-" else read(words),
                  run.stderr)


def same(label, a, b):
    if a != b:
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"{label}: sizes {len(a)}/{len(b)}, first difference at {i}: "
                         f"{a[i:i+24]!r} vs {b[i:i+24]!r}")


def pair(name, stock, candidate, source, work, options, n, fmt, **args):
    with ThreadPoolExecutor() as pool:
        runs = [pool.submit(render, exe, source, work / sub, options, n, fmt, **args)
                for exe, sub in ((stock, "stock"), (candidate, "checked"))]
        a, b = (job.result() for job in runs)
    if a.status or b.status:
        raise ValueError(f"{name}: exit {a.status}/{b.status}: {a.log[-900:]!r} / {b.log[-900:]!r}")
    same(name + " PCM", a.audio, b.audio)
    same(name + " frame metadata", a.metadata, b.metadata)
    same(name + " transcript", a.transcript, b.transcript)
    return a


def events(data):
    metadata = []
    for line in data.decode().splitlines():
        if line.startswith("frame:"):
            m = re.match(r"frame:\s*(\d+)\s+pts:\s*(-?\d+)", line)
            if not m:
                raise ValueError(f"unexpected metadata frame: {line}")
            metadata.append({"frame": int(m[1]), "pts": int(m[2])})
        elif line.startswith("lavfi.whisper."):
            name, value = line[len("lavfi.whisper."):].split("=", 1)
            metadata[-1][name] = float(value) if name == "duration" else value
    return metadata


def srt_segments(data):
    def ms(s):
        h, m, s, frac = map(int, re.split("[:,]", s))
        return ((h * 60 + m) * 60 + s) * 1000 + frac
    out = []
    for i, item in enumerate(data.decode().strip().split("\n\n")):
        index, interval, words = item.split("\n", 2)
        if int(index) != i:
            raise ValueError(f"unexpected SRT cue index {index}")
        begin, end = interval.split(" --> ")
        out.append(dict(start=ms(begin), end=ms(end), text=words))
    return out


def check(stock, candidate, model, speech, work, *, vad_model=None, without=None):
    jfk = audio_sample(speech)
    n = len(jfk) // 4
    if n != 11 * RATE:
        raise ValueError(f"expected the 11-second JFK recording distributed with whisper.cpp, got {n} samples")
    source = work / "input.f32"
    source.write_bytes(jfk)
    base = {"model": model, "queue": 20}
    whole = {}
    srt_origin = -40000
    for fmt, packet, destination in (("text", 4000, "file"), ("JSON", 3179, "file"), ("sRt", 7000, "-")):
        origin = srt_origin if fmt == "sRt" else START
        row = pair(fmt, stock, candidate, source, work, base, packet, fmt, destination=destination, origin=origin)
        same(fmt + " original and EOF sample", row.audio, jfk + bytes(4))
        tagged = events(row.metadata)
        if len(tagged) != 1 or (tagged[0]["pts"], tagged[0]["duration"]) != (origin+n, 11.0):
            raise ValueError(f"{fmt}: expected EOF metadata for 11 seconds: {tagged}")
        whole[fmt.lower()] = row
    texts = whole["text"].transcript.decode().splitlines()
    words = " ".join(texts).lower()
    if "fellow americans" not in words or "ask not" not in words or words.count("country") < 2:
        raise ValueError(f"expected the JFK recording, got: {words!r}")
    segments = [json.loads(line) for line in whole["json"].transcript.splitlines()]
    srt = srt_segments(whole["srt"].transcript)
    for cue in srt:
        for key in ("start", "end"):
            cue[key] += (START - srt_origin) * 1000 // RATE
    if ([s["text"] for s in segments] != texts or segments != srt
            or any(s["start"] < START * 1000 // RATE or s["end"] < s["start"] for s in segments)):
        raise ValueError(f"transcript timestamps/text disagree across formats: {segments}")
    if any(events(row.metadata)[0]["text"] != "".join(texts) for row in whole.values()):
        raise ValueError("frame text differs from the actual segment text")

    # Two full 5.5 s queues; the input frame that completes each queue carries
    # its metadata. No synthetic EOF sample is needed.
    exact = pair("exact queues", stock, candidate, source, work, {**base, "queue": 5.5},
                 8000, "text", destination="none")
    same("exact queues pass-through", jfk, exact.audio)
    selected = events(exact.metadata)
    if [(r["pts"] - START, r["duration"]) for r in selected] != [(80000, 5.5), (168000, 5.5)]:
        raise ValueError(f"unexpected exact queue boundaries: {selected}")

    # Three 13,007-sample packets fit a 48k queue. An odd sample count also
    # exercises the conversion of a binary32 duration to six decimal places.
    packet = 13007
    partial = pair("crossing queues", stock, candidate, source, work, {**base, "queue": 3, "max_len": 12},
                   packet, "json")
    same("crossing queues pass-through", partial.audio, jfk + bytes(4))
    tags = events(partial.metadata)
    group = 3 * packet
    expected = {i: group for i in range(group, n, group)} | {n: n % group}
    for t in tags:
        count = expected.get(t["pts"] - START, -1)
        seconds, = struct.unpack("<f", struct.pack("<f", count / RATE))
        if t["duration"] != float(f"{seconds:.6f}"):
            raise ValueError(f"unexpected overflow/EOF metadata {t}")
    if not tags:
        raise ValueError(f"unexpected overflow/EOF metadata {tags}")
    parts = [json.loads(line) for line in partial.transcript.splitlines()]
    if len(parts) <= 1 or any(s["text"] in ("[", "BLANK", "_", "AUDIO", "]", "[BLANK_AUDIO]") for s in parts):
        raise ValueError(f"invalid token-limited segment sequence {parts}")

    source.write_bytes(bytes(RATE * 2 * 4))
    silence = pair("silence", stock, candidate, source, work, {**base, "max_len": 3}, 1731, "text")
    same("silence and tail", silence.audio, source.read_bytes() + bytes(4))
    if b"[BLANK_AUDIO]" in silence.transcript or b"[BLANK_AUDIO]" in silence.metadata:
        raise ValueError("blank audio marker escaped into transcript")
    source.write_bytes(b"")
    empty = pair("empty", stock, candidate, source, work, base, 1600, "json")
    if empty.audio or empty.transcript or empty.metadata:
        raise ValueError("an empty source emitted audio or a transcription")

    if vad_model is not None:
        data = jfk + bytes(RATE * 2 * 4)
        source.write_bytes(data)
        # A partial transcription advances the residual queue's millisecond
        # clock. At this origin binary32 no longer represents every integer ms.
        origin = 20_000_003 * 16
        row = pair("Silero VAD", stock, candidate, source, work,
                   {**base, "vad_model": vad_model, "vad_min_speech_duration": 0.2,
                    "vad_min_silence_duration": 0.25}, 8000, "json", origin=origin)
        if row.audio not in (data, data + bytes(4)):
            raise ValueError("VAD changed the input audio")
        live = [t for t in events(row.metadata) if t["pts"] < origin + len(data)//4]
        if not live or not row.transcript or b"VAD detected" not in row.log:
            raise ValueError(f"no speech endpoint before EOF with 13 seconds in a 20-second queue: {live}")
        print(f"Silero produced {len(live)} live frame transcriptions", flush=True)

    source.write_bytes(jfk)
    missing = work / "missing" / "file"
    # A missing optional VAD leaves the regular transcriber available.
    failed_vad = pair("missing VAD", stock, candidate, source, work,
                      {**base, "vad_model": missing}, 4000, "text")
    same("missing VAD fallback", whole["text"].transcript, failed_vad.transcript)
    same("missing VAD metadata", whole["text"].metadata, failed_vad.metadata)
    for name, params, args in (("no model", {}, {}), ("missing model", {"model": missing}, {}),
                               ("bad queue", {**base, "queue": 0.001}, {}),
                               ("destination", base, {"destination": missing}),
                               ("format", base, {"rate": 8000, "channels": 2, "auto": False})):
        a, b = [render(exe, source, work / sub, params, 1600, "text", **args)
                for exe, sub in ((stock, "stock"), (candidate, "checked"))]
        if a.status <= 0 or b.status != a.status or a.audio or b.audio:
            raise ValueError(f"{name}: unexpected refusal {a.status}/{b.status}")
    if without is not None:
        run = render(without, source, work / "absent", base, 1600, "text")
        if run.status <= 0 or run.audio or b"No such filter" not in run.log:
            raise ValueError(f"expected missing whisper registration: exit {run.status}, {run.log[-480:]!r}")
    print(f"JFK transcribed in three formats ({len(texts)} segments), {len(tags)} partial queue tags, "
          "exact queues, silence and EOF verified; five refusals matched", flush=True)


def checked_edges(stock, candidate, model, speech, work):
    # Stock writes past the audio queue when a single AVFrame exceeds its
    # capacity. Feed stock frames of exactly one queue as the independent
    # source of every transcript, then send the same audio in eight-second
    # frames through the checked filter.
    source = work / "oversized.f32"
    data = audio_sample(speech)
    source.write_bytes(data)
    opts = {"model": model, "queue": 4}
    safe = render(stock, source, work / "safe-queue", opts, 4*RATE, "json")
    wide = render(candidate, source, work / "wide-queue", opts, 8*RATE, "json")
    if safe.status or wide.status:
        raise ValueError(f"oversized packet: stock safe {safe.status}, checked {wide.status}: {wide.log[-480:]!r}")
    same("oversized audio", wide.audio, data + bytes(4))
    same("oversized transcript", safe.transcript, wide.transcript)
    expected, actual = events(safe.metadata), events(wide.metadata)
    if (len(expected) != 3 or [x["frame"] for x in actual] != [0, 2] or actual[0]["pts"] != START
            or actual[1]["pts"] != START + len(data)//4
            or [(x["text"], x["duration"]) for x in actual] != [(x["text"], x["duration"]) for x in expected[1:]]):
        raise ValueError(f"oversized packet lost its last successful annotation: {expected!r}/{actual!r}")
    print("Oversized 8-second frame preserved both 4-second transcripts and the final 3-second tail", flush=True)
    client, = linked_tests(candidate.resolve().parent, work, [HERE / "tests/terminal.c"])
    subprocess.run([client, model], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--model", required=True, type=Path)
    parser.add_argument("--speech", required=True, type=Path)
    parser.add_argument("--vad-model", type=Path)
    parser.add_argument("--without", type=Path, help="FFmpeg build configured without whisper.cpp")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock, args.candidate, args.model, args.speech, Path(tmp),
              vad_model=args.vad_model, without=args.without)
        checked_edges(args.stock, args.candidate, args.model, args.speech, Path(tmp))
