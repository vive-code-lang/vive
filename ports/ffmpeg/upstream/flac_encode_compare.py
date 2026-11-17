"""Replay the historical PCM16 planner comparison with its original registered FFmpeg build."""
import argparse
import ctypes as C
import io
import json
import os
from pathlib import Path
import platform
import random
import shlex
import shutil
import statistics
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from flac_encode_build import CACHE, REPO
from flac_encode_check import CASES, independent, packet_api, profile_input, stock_decode, succeeded
from flac_upstream_check import RELEASE, REVISION

BASE = "c9dd996663799e97a09eec5ce938ba0c182aa668"
SELECTED = "af16365297bd40a10cc24cfee380168a0bf027d6"
OUT = CACHE / "vive-flac-encode"
PATCH = HERE.parent / "results/flac-encode/left-bound.patch"
MODES = ("stock", "original", "left_only", "stereo_intervals")
SEED = 20261026


def clients(builds, native, cc, tmp):
    sources = ("core/std/bit_writer.vive", "core/std/bit_reader.vive", "core/std/byte_io.vive",
               "ports/ffmpeg/flac_encode.vive", "ports/ffmpeg/flac_encode_subframe.vive",
               "ports/ffmpeg/flac_framing.vive")
    for name, revision in (("original", BASE), ("stereo_intervals", SELECTED)):
        paths = sources
        if revision == SELECTED:
            paths += ("core/runtime", "ports/ffmpeg/upstream/flac_encode_vive.h")
        data = subprocess.check_output(["git", "archive", revision, *paths], cwd=REPO)
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            archive.extractall(tmp / name, filter="data")
    selected = tmp / "stereo_intervals"
    header = selected / "ports/ffmpeg/upstream/flac_encode_vive.h"
    runtime = selected / "core/runtime"
    original = tmp / "original"
    left = tmp / "left_only"
    shutil.copytree(original, left)
    subprocess.run(["git", "apply", PATCH], cwd=left, check=True,
                   env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tmp)})
    programs = {}
    for name in MODES:
        build = builds / ("stock" if name == "stock" else "vive")
        config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                      if "=" in line and not line.startswith("#"))
        libs = [token for lib in ("avcodec", "avutil") for token in shlex.split(config["EXTRALIBS-" + lib])]
        assert libs.count("-lvive_flac_encode") == (name != "stock")
        if name != "stock":
            root = tmp / name
            source, obj = tmp / f"{name}.c", tmp / f"{name}.o"
            with source.open("wb") as out:
                subprocess.run([native, "export", root / "ports/ffmpeg/flac_encode.vive",
                                "flac_encode_frame", "vive_flac_encode_frame"], stdout=out, check=True)
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-include", header, "-c", source, "-o", obj], check=True)
            libs[libs.index("-lvive_flac_encode")] = obj
        programs[name] = tmp / ("api-" + name)
        subprocess.run([cc, "-std=c11", "-O3", "-I", build, "-I", (build / "src").resolve(),
                        HERE / "flac_encode_api.c", build / "libavcodec/libavcodec.a",
                        build / "libavutil/libavutil.a", *libs, "-o", programs[name]], check=True)
    return programs


def fixtures(programs, ffmpeg, tmp):
    inputs = {}
    for ch, block in CASES:
        pcm = profile_input(ch, 8 * block, "texture")
        raw = tmp / f"input-{ch}-{block}.raw"
        raw.write_bytes(pcm)
        inputs[ch, block] = raw
        streams = {}
        for name, api in programs.items():
            output = tmp / f"{name}-{ch}-{block}.flac"
            succeeded(packet_api(api, raw, ch, 44100, block, 1, output))
            streams[name] = output.read_bytes()
            assert stock_decode(ffmpeg, streams[name]) == pcm
            independent(streams[name], pcm, ch, 44100)
        assert streams["original"] == streams["left_only"] == streams["stereo_intervals"]
    return inputs


def capacity_checks(cc, tmp):
    sources = []
    word = C.c_uint64
    sentinel = 0x112233456789
    for name in ("original", "stereo_intervals"):
        lib = tmp / f"{name}.so"
        subprocess.run([cc, "-shared", tmp / f"{name}.o", "-o", lib], check=True)
        function = C.CDLL(str(lib)).vive_flac_encode_frame
        function.argtypes = [C.c_void_p, C.c_size_t, C.c_void_p, C.c_size_t, word, word, word,
                             word, C.POINTER(word), C.POINTER(word)]
        function.restype = C.c_bool
        sources.append(function)

    def encode(function, pcm, cap, dims):
        src, dst = C.create_string_buffer(pcm), C.create_string_buffer(b"\xac" * (cap + 4))
        used, written = word(sentinel), word(sentinel)
        success = function(src, len(pcm), C.byref(dst, 2), cap, *dims, C.byref(used), C.byref(written))
        data = dst.raw[2:cap+2]
        assert src.raw[:-1] == pcm and dst.raw[:2] == dst.raw[cap+2:cap+4] == b"\xac" * 2
        if success:
            assert used.value == 2 * dims[0] * dims[2] and written.value <= cap
            assert data[written.value:] == b"\xac" * (cap - written.value)
        else:
            assert used.value == written.value == sentinel and data == b"\xac" * cap
        return success, used.value, written.value, data

    rng = random.Random(51807)
    counts, refusals = 0, 0
    for trial in range(450):
        ch = 1 + trial % 2
        lengths = (1, 2, 3, 7, 16, 32, 127, 128, 255, 256, 257, 511, 1024, 4096)
        n = lengths[trial % len(lengths)] if trial < 112 else rng.randrange(1, 800)
        rate = rng.choice((1, 11025, 44100, 48000, 96000, 111000, 95140, 111111))
        number = rng.choice((0, 127, 128, 2047, 2048, 65536, 2**21, 2**31-1))
        dims = ch, rate, n, number
        shape = trial % 6
        center, step = rng.randrange(-20000, 20000), rng.choice((1, 5, 17))
        pcm = bytearray()
        for i in range(n):
            if shape == 0:
                x = 1300
            elif shape == 1:
                x = rng.randrange(-32768, 32768)
            elif shape == 2:
                x = (i * 37) % 30000 - 15000
            elif shape == 3:
                x = (i * i * 3) % 50000 - 25000
            elif shape == 4:
                x = rng.randrange(-8, 9)
            else:
                x = max(-32768, min(32767, center + (i // 7 % 5) * step))
            if shape in (0, 2):
                y = x
            elif shape in (1, 4):
                y = max(-32768, min(32767, x + rng.randrange(-4, 5)))
            else:
                y = rng.randrange(-32768, 32768)
            pcm.extend(struct.pack("<h", x) if ch == 1 else struct.pack("<hh", x, y))
        pcm = bytes(pcm)
        roomy = len(pcm) + 20
        ok, _, size, _ = encode(sources[0], pcm, roomy, dims)
        assert ok
        capacities = {0, size-1, size, size+1, size+7, roomy}
        if trial < 32:
            capacities.update(range(min(size+1, 130)))
        for cap in sorted(capacities):
            src = pcm + b"extended" if cap % 2 else pcm
            first = encode(sources[0], src, cap, dims)
            assert first == encode(sources[1], src, cap, dims) and first[0] == (cap >= size)
            counts += 1
            refusals += not first[0]
    return dict(seed=51807, pcm_blocks=450, capacity_comparisons=counts, untouched_refusals=refusals)


def measure(programs, inputs, pairs, target):
    rng = random.Random(SEED)
    rows = []
    for pair in range(pairs):
        cohorts = list(CASES)
        rng.shuffle(cohorts)
        for ch, block in cohorts:
            modes = list(MODES)
            rng.shuffle(modes)
            cycles = max(1, target // (8 * block))
            outputs = {}
            for name in modes:
                result = packet_api(programs[name], inputs[ch, block], ch, 44100, block, cycles, "-")
                ns, ticks, frames, samples, size, digest = map(int, succeeded(result).split())
                assert (frames, samples) == (8 * cycles, 8 * block * cycles)
                outputs[name] = dict(ns=ns, ticks=ticks, size=size, digest=digest)
            assert len({(outputs[name]["size"], outputs[name]["digest"]) for name in MODES[1:]}) == 1
            rows.append(dict(pair=pair, ch=ch, block=block, order=modes, outputs=outputs))
    return rows


def report(rows, pairs, target, cc):
    summaries = []
    for ch, block in CASES:
        cohort = [row["outputs"] for row in rows if (row["ch"], row["block"]) == (ch, block)]
        assert len(cohort) == pairs
        comparisons = {}
        for name in MODES:
            ratios = {}
            for baseline in ("original", "stock"):
                for field in ("ns", "ticks", "size"):
                    data = [o[name][field] / o[baseline][field] for o in cohort if o[baseline][field]]
                    if data:
                        q1, _, q3 = statistics.quantiles(data, method="inclusive")
                        ratios[field + "/" + baseline] = [statistics.median(data), q1, q3]
            comparisons[name] = ratios
        summaries.append(dict(ch=ch, block=block, summary=comparisons))
    cpu = platform.processor()
    if sys.platform == "darwin":
        cpu = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    return dict(ffmpeg_release=RELEASE, ffmpeg_revision=REVISION, os=platform.system()+" "+platform.release(),
                arch=platform.machine(), cpu=cpu,
                compiler=subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
                original_revision=BASE, left_control="results/flac-encode/left-bound.patch",
                selected_revision=SELECTED,
                seed=SEED, input_seed=3421, pairs=pairs, target=target, warmup_corpus_passes=1,
                observations=rows, summaries=summaries,
                ratio_order=["median", "25th percentile", "75th percentile"],
                counters={"ns":"CLOCK_MONOTONIC", "ticks":"process ri_cycles on macOS; 0 where unavailable",
                          "size":"encoded packet payload bytes", "digest":"sum of the packets' CRC16 footers"})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build-root", type=Path, default=OUT,
                   help="stock and Vive FFmpeg trees built at the original PCM16 comparison revision")
    p.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC",
                   help=f"nativeC built from the historical compiler at {SELECTED}")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--pairs", type=int, default=16)
    p.add_argument("--samples", type=int, default=131072)
    p.add_argument("--report", type=Path)
    p.add_argument("--check-only", action="store_true", help="rebuild and verify streams and capacities without timing")
    args = p.parse_args()
    if args.pairs < 2 or args.samples < 1:
        p.error("use at least two pairs and one sample")
    if not args.check_only and args.report is None:
        p.error("--report is required for a timing run")
    with tempfile.TemporaryDirectory(prefix="vive-flac-encode-") as tmp:
        tmp = Path(tmp)
        programs = clients(args.build_root.resolve(), args.native_c.resolve(), args.cc, tmp)
        inputs = fixtures(programs, args.build_root.resolve() / "stock/ffmpeg", tmp)
        checked = capacity_checks(args.cc, tmp)
        if args.check_only:
            print(json.dumps(checked))
            return
        rows = measure(programs, inputs, args.pairs, args.samples)
        result = report(rows, args.pairs, args.samples, args.cc)
        result["capacity_checks"] = checked
        args.report.write_text(json.dumps(result, indent=1) + "\n")


if __name__ == "__main__":
    main()
