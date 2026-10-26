"""Compare registered FFmpeg FLAC decoders on the same encoded AVPackets.

Run flac_build.py --mode both first. Then run this script with --report PATH.
The checked baseline uses the subframe and CRC sources from --baseline-revision.
Both checked bodies use the current frame/ABI wrapper and the same FFmpeg objects.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import random
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from flac_build import HERE, OUT, REPO
from flac_upstream_check import CASES, api, fixture, observed
from reference import RELEASE, REVISION


def clients(builds, native, cc, base, tmp):
    historical = tmp / "baseline"
    for relative in ("core/std/bit_reader.vive", "core/std/byte_io.vive",
                     "ports/ffmpeg/flac_framing.vive", "ports/ffmpeg/flac_subframe.vive"):
        path = historical / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(subprocess.check_output(["git", "show", f"{base}:{relative}"], cwd=REPO))
    shutil.copyfile(HERE.parent / "flac.vive", historical / "ports/ffmpeg/flac.vive")

    programs = {}
    for name in ("stock", "baseline", "optimized"):
        build = builds / ("stock" if name == "stock" else "vive")
        if name != "optimized":
            symbols = subprocess.check_output(["nm", "-u", build / "libavcodec/flacdec.o"], text=True)
            assert ("vive_flac_frame" in symbols) == (name != "stock")
        checked = None
        if name != "stock":
            root = historical if name == "baseline" else REPO
            source = tmp / f"{name}.c"
            checked = tmp / f"{name}.o"
            with source.open("wb") as out:
                subprocess.run([native, "export", root / "ports/ffmpeg/flac.vive",
                                "flac_frame", "vive_flac_frame"], stdout=out, check=True)
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", REPO / "core/runtime",
                            "-include", HERE / "flac_vive.h", "-c", source, "-o", checked], check=True)
        config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                      if "=" in line and not line.startswith("#"))
        libs = [token for lib in ("avcodec", "avutil") for token in shlex.split(config["EXTRALIBS-" + lib])]
        assert libs.count("-lvive_flac") == (checked is not None)
        if checked:
            libs[libs.index("-lvive_flac")] = checked
        programs[name] = tmp / ("api-" + name)
        subprocess.run([cc, "-std=c11", "-O3", "-I", build, "-I", (build / "src").resolve(),
                        HERE / "flac_api.c", build / "libavcodec/libavcodec.a",
                        build / "libavutil/libavutil.a", *libs, "-o", programs[name]], check=True)
    programs["strict_stock"] = programs["stock"]
    return programs


def measure(programs, items, pairs, work, tmp):
    seed = 20261026
    rng = random.Random(seed)
    modes = ("stock", "strict_stock", "baseline", "optimized")
    def decode(name, item, dest, cycles=1):
        env = {"VIVE_FLAC_STRICT": "1"} if name == "strict_stock" else {}
        return observed(api(programs[name], item.batch, item.info, "s16", dest, cycles, **env))
    for item in items:
        for mode in modes:
            pcm = tmp / "output.s16le"
            decode(mode, item, pcm)
            assert pcm.read_bytes() == item.pcm

    rows = []
    for pair in range(pairs):
        cohort_order = list(items)
        rng.shuffle(cohort_order)
        for item in cohort_order:
            order = list(modes)
            rng.shuffle(order)
            cycles = max(1, work // (item.block * len(item.frames)))
            times, receipt = {}, None
            for name in order:
                elapsed, *got = decode(name, item, "-", cycles)
                assert got[:2] == [cycles * len(item.frames), cycles * len(item.frames) * item.block]
                assert receipt is None or got == receipt
                receipt = got
                times[name] = elapsed
            rows.append(dict(pair=pair, channels=item.channels, frame_samples=item.block,
                             order=order, cycles=cycles, receipt=receipt, nanoseconds=times))
    summary = []
    for item in items:
        cohort = [row["nanoseconds"] for row in rows if
                  (row["channels"], row["frame_samples"]) == (item.channels, item.block)]
        ratios = {}
        for numerator, denominator in (("baseline", "stock"), ("optimized", "stock"),
                                       ("optimized", "strict_stock"), ("optimized", "baseline")):
            samples = [values[numerator] / values[denominator] for values in cohort]
            q1, _, q3 = statistics.quantiles(samples, method="inclusive")
            ratios[f"{numerator}/{denominator}"] = dict(median=statistics.median(samples),
                q25=q1, q75=q3, lower_time_pairs=sum(x < 1 for x in samples))
        summary.append(dict(channels=item.channels, frame_samples=item.block, paired_ratios=ratios,
                            median_ms={name: statistics.median(row[name] for row in cohort) / 1e6 for name in modes}))
    return dict(order_seed=seed, pairs=pairs, target_samples_per_channel_per_observation=work,
                output_format="packed S16", encoder_seed=3421, frames_per_batch=8,
                summary=summary, observations=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-root", type=Path, default=OUT)
    parser.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--baseline-revision", default="55dce98")
    parser.add_argument("--pairs", type=int, default=12)
    parser.add_argument("--work", type=int, default=1048576)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    if args.pairs < 2 or args.work < 1:
        parser.error("use at least two pairs and a positive sample count")
    base = subprocess.check_output(["git", "rev-parse", args.baseline_revision + "^{commit}"], cwd=REPO, text=True).strip()
    builds = args.build_root.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-flac-compare-") as directory:
        tmp = Path(directory)
        programs = clients(builds, args.native_c.resolve(), args.cc, base, tmp)
        cases = [fixture(builds / "stock", tmp, *case) for case in CASES]
        result = measure(programs, cases, args.pairs, args.work, tmp)
    result.update(ffmpeg_release=RELEASE, ffmpeg_revision=REVISION, baseline_codec_revision=base,
                  abi="two named scalar outputs, pcmBytes and consumedBytes",
                  method="Single-threaded registered AVCodec send/receive with identical pre-encoded packets; "
                         "complete PCM checked before timing. The default stock decoder omits frame CRC16. "
                         "strict_stock enables AV_EF_CRCCHECK and AV_EF_EXPLODE. Vive always validates frame CRC16.",
                  platform=f"{platform.system()} {platform.release()} {platform.machine()}",
                  cpu=(subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
                       if platform.system() == "Darwin" else platform.processor()),
                  compiler=subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0])
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result["summary"], indent=2))


if __name__ == "__main__":
    main()
