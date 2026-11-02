#!/usr/bin/env python3
"""Clock the complete registered WavPack encoder and decoder commands."""
import argparse
import json
import os
from pathlib import Path
import platform
from statistics import median
import tempfile
import wave

from run import equal_files, execute, inspect

BASE = ["-nostdin", "-nostats", "-hide_banner", "-v", "error", "-fflags", "+bitexact", "-threads", "1"]
EXTENTS = {"stereo17s": 5965376, "num_channels/mono_16bit_int.wv": 4595168,
           "lossy/4.0_24-bit.wv": 18380672, "lossy/2.0_32-bit_float.wv": 9190336,
           "special/false_stereo.wv": 8707464, "special/zero_lsbs.wv": 8681088}
DECODERS = ("baseline", "range", "view", "channel", "flags")
ORIGINS = ("git", "official")


def encode(source, loops):
    return [*BASE, "-stream_loop", str(loops - 1), "-i", source, "-map", "0:a:0", "-map_metadata", "-1",
            "-flags:a", "+bitexact", "-threads", "1", "-c:a", "wavpack", "-f", "wv"]


def decode(source, fmt, bounded=False):
    return [*BASE, "-i", source, "-map", "0:a:0", *(["-frames:a", "1"] if bounded else []),
            "-threads", "1", "-flags:a", "+bitexact", "-c:a", "pcm_" + fmt, "-f", fmt]


def run_case(name, arms, opts, work, samples, warmups, reference=None, extent=None):
    expected = work / "stock.out"
    for arm, exe in arms.items():
        target = work / (arm + ".out")
        _, errors = execute(exe, opts, target, "pipe:1")
        if errors or not target.stat().st_size or (extent is not None and target.stat().st_size != extent):
            raise ValueError(f"{name}/{arm} output extent or diagnostics differ from the original: {errors}")
        if arm == "stock" and reference and not equal_files(target, reference):
            raise ValueError(f"{name} stock disagrees with the input PCM")
        if arm != "stock" and not equal_files(target, expected):
            raise ValueError(f"{name}/{arm} differs from stock")
    labels = list(arms)
    warm, rows = [], []
    for i in range(warmups + samples if samples else 0):
        offset = i % len(labels)
        order = labels[offset:] + labels[:offset]
        for arm in (order if i % 2 == 0 else reversed(order)):
            counters, errors = execute(arms[arm], opts, Path(os.devnull), "pipe:1")
            if errors:
                raise ValueError(f"{name}/{arm} timed diagnostics: {errors}")
            (warm if i < warmups else rows).append({"round": i if i < warmups else i-warmups, "arm": arm, **counters})
    return {"name": name, "output_bytes": expected.stat().st_size, "options": list(map(str, opts)),
            "warmups": warm, "samples": rows, "median_ns": {arm: {key: median(r[key] for r in rows if r['arm']==arm)
            for key in ("wall_ns", "child_cpu_ns")} for arm in labels} if rows else {}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=("decode", "contextual"))
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_AUDIO_PRODUCTS"))
    parser.add_argument("--original", action="store_true", help="decode every frame or loop the full 745,672-sample PCM")
    parser.add_argument("--all-ports", action="store_true", help="include each intervening registered decoder revision")
    parser.add_argument("--origin", choices=ORIGINS, action="append")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--warmups", type=int, default=1)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if not args.cache: parser.error("supply --cache or VIVE_AUDIO_PRODUCTS")
    if args.samples < 1 or args.warmups < 0: parser.error("invalid sample or warmup count")
    if args.cpu is not None: os.sched_setaffinity(0, {args.cpu})
    base = args.cache.resolve() / "wavpack"
    media = base / "media"
    wav = media / "chorusnoise.wav"
    loops = 8 if args.original or args.study == "decode" else 1
    products, rows = {}, []
    samples = 0 if args.check_only else args.samples
    with tempfile.TemporaryDirectory(prefix="vive-wavpack-products-") as tmp:
        work = Path(tmp)
        with wave.open(str(wav), "rb") as reader:
            if (reader.getnchannels(), reader.getsampwidth(), reader.getframerate(), reader.getnframes()) != (2,2,44100,93209):
                raise ValueError("the encoder requires the original FATE stereo chorusnoise fixture")
            pcm = work / "input.s16le"
            pcm.write_bytes(reader.readframes(reader.getnframes()) * loops)
        for origin in args.origin or ORIGINS:
            stock = base / "stock" / origin / "ffmpeg"
            coded = work / (origin + ".wv")
            _, errors = execute(stock, encode(wav, loops), coded, "pipe:1")
            if errors or (loops == 8 and coded.stat().st_size != 2498751):
                raise ValueError(f"{origin} stock encoder differs from the original 17-second stream")
            if args.study == "contextual":
                for revision in ("8cd", "0e829"):
                    arms = {"stock": stock, **{tag: base/"encode"/revision/tag/origin/"ffmpeg" for tag in ("2b90", "807e")}}
                    prefix = origin + "/" + revision
                    products[prefix] = {tag: inspect(exe, tag, "--enable-libvive-wavpack-encode") for tag, exe in arms.items()}
                    rows.append(run_case(prefix+"/encode", arms, encode(wav,loops), work, samples, args.warmups, coded))
                    rows.append(run_case(prefix+"/decode", arms, decode(coded,"s16le"), work, samples, args.warmups, pcm))
            else:
                tags = DECODERS if args.all_ports else ("baseline", "flags")
                arms = {"stock": stock, **{tag: base/"decode"/tag/origin/"ffmpeg" for tag in tags}}
                products[origin] = {tag: inspect(exe, tag, "--enable-libvive-wavpack-decode") for tag, exe in arms.items()}
                for name, extent in EXTENTS.items():
                    src = coded if name == "stereo17s" else media/"wavpack"/name
                    rows.append(run_case(origin+"/"+name, arms, decode(src,"s32le",not args.original), work,
                                         samples, args.warmups, extent=extent if args.original else None))
    report = {"study": args.study, "original_geometry": args.original, "host": platform.platform(), "cpu": args.cpu,
              "products": products, "rows": rows}
    result = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
