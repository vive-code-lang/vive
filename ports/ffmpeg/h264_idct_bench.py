"""Qualify real H.264 residuals, then time registered callbacks and complete decoders."""
import argparse
import datetime
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE / "upstream"), str(HERE)]
from build import PIN
from h264_idct_build import OUT
from h264_idct_check import decode, dispatch_symbols, trace_binary
from qoi_upstream_check import link_line

PROFILES = (("baseline", "baseline", "yuv420p", 23), ("high", "high", "yuv420p", 31),
            ("high10", "high10", "yuv420p10le", 24))
WIDTH, HEIGHT, FRAMES = 320, 192, 48
CASES = ("full", "dc", *(p[0] for p in PROFILES))


def text(*args, **kwargs):
    return subprocess.check_output(args, text=True, **kwargs).strip()


def client(build, dest, cc, *, source=None, link_objects=()):
    obj = dest.with_suffix(".o")
    subprocess.run([cc, "-O3", "-std=c11", "-I", build, "-I", build / "src",
                    "-c", source or HERE / "h264_idct_bench.c", "-o", obj], check=True)
    cmd = [arg for arg in link_line(build) if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    i = cmd.index("ffmpeg_g")
    cmd[i:i+1] = [str(dest), str(obj), *map(str, link_objects)]
    subprocess.run(cmd, cwd=build, check=True)


def selected(exe):
    symbols = {}
    for line in text("nm", "-n", exe).splitlines():
        fields = line.split()
        if len(fields) == 3:
            address, _, name = fields
            symbols[int(address, 16)] = name.lstrip("_")
    base = next(k for k, v in symbols.items() if v == "ff_h264dsp_init")
    return {bits: [symbols[base + int(full)], symbols[base + int(dc)]]
            for bits, full, dc in (line.split() for line in text(exe, "describe").splitlines())}


def source_pixels():
    video = bytearray()
    for frame in range(FRAMES):
        for y in range(HEIGHT):
            for x in range(WIDTH):
                if (x // 32) % 2 == 0:
                    v = ((x * 7) ^ (y * 11) ^ (frame * 3))
                else:
                    v = ((x // 8) * 91 if (y // 8) % 2 else (y // 8) * 91 + (x % 8) * 30)
                    v += (y % 4) * 3 + frame
                video.append(v & 255)
        video.extend(bytes([64 + frame]) * (WIDTH * HEIGHT // 4))
        video.extend(bytes([190 - frame]) * (WIDTH * HEIGHT // 4))
    return video


def encoder_args(profile, fmt, crf, path):
    args = ["-v", "error", "-y", "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", f"{WIDTH}x{HEIGHT}",
            "-r", "24", "-i", "pipe:0", "-c:v", "libx264", "-profile:v", profile,
            "-pix_fmt", fmt, "-crf", str(crf), "-x264-params", "threads=1:scenecut=0:keyint=12",
            "-f", "h264", path.name]
    return args


def qualify(args):
    work, out = args.work, args.build
    work.mkdir(parents=True, exist_ok=True)
    stock, vive = out / "stock", out / "vive"
    targets = {"stock": stock, "vive": vive}
    for mode, build in targets.items():
        client(build, work / ("bench-" + mode), args.cc)
    chosen = {m: selected(work / ("bench-" + m)) for m in targets}
    assert chosen["stock"]["8"] == ["ff_h264_idct_add_neon", "ff_h264_idct_dc_add_neon"], chosen
    assert chosen["vive"]["8"] == ["vive_idct_add8", "vive_idct_dc_add8"], chosen
    # Historical timing builds leave High 10 on stock; the expanded build
    # installs two checked High 10 leaves. Always report the actual dispatch.
    assert chosen["vive"]["10"] in (chosen["stock"]["10"], ["vive_full4_10", "vive_dc4_10"])
    references = {m: dispatch_symbols(path) for m, path in targets.items()}
    raw = source_pixels() if args.encoder else None
    corpus = work / "residuals.bin"
    streams = {}
    with tempfile.TemporaryDirectory(dir=work) as temp, corpus.open("wb") as merged:
        trace = trace_binary(Path(temp), vive, args.cc)
        for label, profile, fmt, crf in PROFILES:
            path = work / (label + ".h264")
            opts = encoder_args(profile, fmt, crf, path)
            if args.encoder:
                subprocess.run([args.encoder, *opts], input=raw, cwd=work, check=True)
            else:
                shutil.copyfile(args.fixtures / path.name, path)
            records = work / (label + ".trace")
            records.write_bytes(b"")
            reference = decode(stock / "ffmpeg", path, fmt)
            actual = decode(trace, path, fmt, {**os.environ, "VIVE_IDCT_CAPTURE_FILE": str(records)})
            assert reference == actual == decode(vive / "ffmpeg", path, fmt)
            expected_bytes = FRAMES * WIDTH * HEIGHT * 3 // 2 * (2 if label == "high10" else 1)
            assert len(actual) == expected_bytes
            data = records.read_bytes()
            assert len(data) % 101 == 0
            kinds = data[::101]
            counts = [kinds.count(i) for i in (0, 1)]
            assert sum(counts) == len(kinds)
            if label == "high10":
                assert counts == [0, 0]
            else:
                assert min(counts) > 0
            strides = sorted({int.from_bytes(data[i+1:i+5], "little", signed=True)
                              for i in range(0, len(data), 101)})
            warm = [text(work / ("bench-" + m), "decode", path, "0").split() for m in targets]
            assert warm[0] == warm[1] and int(warm[0][1]) == FRAMES
            streams[label] = dict(full=counts[0], dc=counts[1], strides=strides, encoded_bytes=path.stat().st_size,
                                  raw_bytes=len(actual), frame_sample=int(warm[0][2]), encoder_args=opts)
            merged.write(data)
    for dc, group in enumerate(("full", "dc")):
        n = sum(row[group] for row in streams.values())
        for m, c in (("stock", 0), ("stock", 1), ("vive", 0)):
            assert int(text(work / ("bench-" + m), "kernel", corpus, str(dc), str(c), "0")) == n
    info = dict(host=text("sysctl", "-n", "machdep.cpu.brand_string"), os=platform.platform(),
                compiler=text(args.cc, "--version").splitlines()[0],
                encoder=(text(args.encoder, "-version").splitlines()[0] if args.encoder else "retained streams"),
                ffmpeg_commit=PIN,
                transform_commit=args.transform_revision, signed_core_commit="43dbca2", height=HEIGHT, width=WIDTH,
                frames_per_decode=FRAMES, dispatch=chosen, h264dsp_references=references, streams=streams)
    (work / "qualified.json").write_text(json.dumps(info, indent=2) + "\n")
    print(json.dumps(info, indent=2))


def sample(work, case, arm, batches, repeats):
    exe = work / ("bench-vive" if arm == "vive" else "bench-stock")
    if case in ("full", "dc"):
        out = text(exe, "kernel", work / "residuals.bin", str(int(case == "dc")), str(int(arm == "c")), str(batches))
        ns, count = map(int, out.split())
        return dict(ns=ns, blocks=count)
    ns, frames, sample_sum = map(int, text(exe, "decode", work / (case + ".h264"), str(repeats)).split())
    assert frames == FRAMES * repeats
    return dict(ns=ns, frames=frames, frame_sample=sample_sum)


def distribution(values):
    quart = statistics.quantiles(values, n=4, method="inclusive")
    return dict(median=statistics.median(values), q1=quart[0], q3=quart[2], min=min(values), max=max(values))


def summarize(rows):
    result = {}
    for case in CASES:
        subset = [r for r in rows if r["case"] == case]
        kernel = case in ("full", "dc")
        arms = ("c", "stock", "vive") if kernel else ("stock", "vive")
        ns_per = {a: [r["arms"][a]["ns"] / r["arms"][a]["blocks" if kernel else "frames"] for r in subset]
                  for a in arms}
        result[case] = dict(per_item_ns={a: distribution(v) for a, v in ns_per.items()},
                            throughput_per_second={a: distribution([1e9 / n for n in v]) for a, v in ns_per.items()},
                            paired_vive_over={a: distribution([v / ref for v, ref in zip(ns_per["vive"], ns_per[a])])
                                              for a in arms if a != "vive"})
    return result


def measure(args):
    assert args.rounds >= 6 and args.rounds % 6 == 0
    q = json.loads((args.work / "qualified.json").read_text())
    rng = random.Random(264)
    rows = []
    permutations = [("c","stock","vive"), ("stock","vive","c"), ("vive","c","stock"),
                    ("vive","stock","c"), ("stock","c","vive"), ("c","vive","stock")]
    start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    for r in range(args.rounds):
        cases = list(CASES)
        rng.shuffle(cases)
        for case in cases:
            if case in ("full", "dc"):
                order = permutations[(r + int(case == "dc")) % 6]
            else:
                order = ("stock","vive") if (r + CASES.index(case)) % 2 == 0 else ("vive","stock")
            arms = {a: sample(args.work, case, a, args.batches, args.repeats) for a in order}
            if case not in ("full", "dc"):
                expected = q["streams"][case]["frame_sample"] * args.repeats
                assert arms["stock"]["frame_sample"] == arms["vive"]["frame_sample"] == expected
            rows.append(dict(round=r + 1, case=case, order=order, arms=arms))
            # Keep every completed observation if an external interruption ends the interval.
            (args.work / "progress.json").write_text(json.dumps(rows) + "\n")
    result = dict(qualified=q, started_utc=start, ended_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  rounds=args.rounds, batches=args.batches, batch_size=128, decoder_repeats=args.repeats,
                  summary=summarize(rows), pairs=rows)
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result["summary"], indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("qualify", "measure"))
    p.add_argument("--build", type=Path, default=OUT)
    p.add_argument("--work", type=Path, default=OUT / "bench")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--encoder", type=Path)
    p.add_argument("--fixtures", type=Path, default=HERE / "results/h264-idct/streams",
                   help="retained streams used when no fixture encoder is supplied")
    p.add_argument("--transform-revision", help="source revision of the linked checked library, if known")
    p.add_argument("--rounds", type=int, default=12)
    p.add_argument("--batches", type=int, default=16384, help="timed 128-block batches per callback sample")
    p.add_argument("--repeats", type=int, default=24, help="48-frame decodes per decoder sample")
    p.add_argument("--json", type=Path, default=HERE / "results/h264-idct/m5max.json")
    args = p.parse_args()
    args.build, args.work = args.build.resolve(), args.work.resolve()
    if args.action == "qualify":
        if args.encoder:
            args.encoder = args.encoder.resolve()
        qualify(args)
    else:
        measure(args)
