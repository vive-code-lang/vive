#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the three historical libavutil back-pointer arms in complete MSZH decode commands."""
import argparse
import itertools
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
from run import execute, summarize

PORT = "ports/ffmpeg/avutil/backptr"
SOURCE_REV = "c726ceaf3642c74742bd6357ca84a007c53e4e0a"
FFMPEG_REV = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
ARMS = ("stock", "first", "selected")
CONFIG = ("--disable-everything", "--disable-autodetect", "--disable-debug", "--disable-doc",
          "--disable-network", "--disable-ffplay", "--disable-ffprobe", "--enable-ffmpeg",
          "--enable-protocol=file,pipe", "--enable-demuxer=avi", "--enable-muxer=avi,rawvideo,null",
          "--enable-decoder=mszh", "--enable-encoder=rawvideo,wrapped_avframe",
          "--enable-filter=buffer,buffersink,format", "--enable-static", "--disable-shared")


def original(path):
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{SOURCE_REV}:{PORT}/{path}"])


def build_stock(args, cache):
    stock = (args.stock_build or cache / "stock").resolve()
    if args.stock_build:
        source = (stock / "src").resolve()
    else:
        source = args.ffmpeg_source.resolve()
        stock.mkdir(parents=True, exist_ok=True)
    if (source / "RELEASE").read_text().strip() != "8.1.1":
        raise ValueError("the registered MSZH study needs FFmpeg 8.1.1")
    if not args.stock_build and not (stock / "ffmpeg_g").is_file():
        with (cache / "stock-build.log").open("w") as log:
            subprocess.run([source / "configure", "--cc=" + args.cc, *CONFIG], cwd=stock,
                           stdout=log, stderr=subprocess.STDOUT, check=True)
            subprocess.run(["make", "-j" + str(args.jobs), "ffmpeg"], cwd=stock,
                           stdout=log, stderr=subprocess.STDOUT, check=True)
    return stock


def stage_arm(cache, label):
    tree = cache / "source" / label
    path = tree / PORT
    path.mkdir(parents=True, exist_ok=True)
    std = tree / "core/std"
    std.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ROOT / "core/std/byte_io.vive", std / "byte_io.vive")
    for name in ("build.py", "ffmpeg.patch", "vive_backptr.h", "media.c", "observe.c"):
        (path / name).write_bytes(original(name))
    source = "results/first.vive" if label == "first" else "backptr.vive"
    (path / "backptr.vive").write_bytes(original(source))
    return path


def author_media(cache, stock, source, cc):
    flags = cache / "media-flags.mk"
    flags.write_text("include ffbuild/config.mak\nlibs:\n\t@printf '%s\\n' "
                     "'$(LDFLAGS) $(EXTRALIBS-avformat) $(EXTRALIBS-avcodec) "
                     "$(EXTRALIBS-swresample) $(EXTRALIBS-avutil)'\n")
    extra = shlex.split(subprocess.check_output(["make", "-s", "-f", flags, "libs"], cwd=stock, text=True))
    archives = [stock / name / (name + ".a") for name in ("libavformat", "libavcodec", "libswresample", "libavutil")]
    author = cache / "author"
    subprocess.run([cc, "-O2", "-I", stock, "-I", stock / "src", source / "media.c", *archives, *extra,
                    "-o", author], check=True)
    subprocess.run([author, cache / "normal.avi", cache / "expected.bgr"], check=True)


def decode(program, clip, loops, raw=False):
    command = [program, "-nostdin", "-v", "error", "-stream_loop", str(loops), "-threads", "1",
               "-i", clip, "-an"]
    return command + (["-pix_fmt", "bgr24", "-f", "rawvideo", "-"] if raw else ["-f", "null", "-"])


def prepare(args, cache):
    cache.mkdir(parents=True, exist_ok=True)
    stock = build_stock(args, cache)
    arms = {"stock": str(stock / "ffmpeg_g")}
    compiler = args.compiler.resolve()
    for label in ARMS[1:]:
        source = stage_arm(cache, label)
        recipe = [sys.executable, source / "build.py", "--native-c", compiler, "--cc", args.cc,
                  "--stock-build", stock]
        subprocess.run([*recipe, "--out", cache / label], check=True)
        arms[label] = str(cache / label / "ffmpeg")
    author_media(cache, stock, source, args.cc)
    observed = None
    if sys.platform.startswith("linux"):
        observer = cache / "observe.o"
        subprocess.run([args.cc, "-O2", "-c", source / "observe.c", "-o", observer], check=True)
        subprocess.run([*recipe, "--out", cache / "observed", "--observer", observer], check=True)
        result = subprocess.run(decode(cache / "observed/ffmpeg", cache / "normal.avi", 0, raw=True),
                                capture_output=True, check=True)
        marker = "backptr observed: back=1,2,3,4,larger 48,48,48,48,192; bytes=48688"
        if marker not in result.stderr.decode() or result.stdout != (cache / "expected.bgr").read_bytes():
            raise ValueError("registered MSZH back-pointer callback counts or decoded pixels differ")
        observed = {"distances_1_2_3_4_larger": [48, 48, 48, 48, 192], "calls": 384, "bytes": 48688}
    receipt = {"historical_source_revision": SOURCE_REV, "ffmpeg_revision": FFMPEG_REV,
               "compiler": str(compiler), "compiler_revision": args.compiler_revision,
               "stock_build": str(stock), "arms": arms, "observed_32_frames": observed}
    (cache / "products.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return receipt


def replay(cache, products, rounds):
    clip = cache / "normal.avi"
    frame_oracle = (cache / "expected.bgr").read_bytes()
    if len(frame_oracle) != 49152:
        raise ValueError("expected 32 independent BGR24 frame oracles")
    arms = products["arms"]
    cases = []
    with tempfile.TemporaryDirectory(prefix="vive-mszh-") as work:
        sink = Path(work) / "null-output"
        for frames, loops in ((32, 0), (256, 7)):
            expected = frame_oracle * (loops + 1)
            for arm in ARMS:
                if subprocess.check_output(decode(arms[arm], clip, loops, raw=True)) != expected:
                    raise ValueError(f"{arm} decoded different pixels for {frames} MSZH frames")
            samples, warmups = [], []
            orders = list(itertools.permutations(ARMS))
            for block in range(-2 if rounds else 0, rounds):
                for position, arm in enumerate(orders[block % len(orders)]):
                    command = decode(arms[arm], clip, loops)
                    observation = execute(command, sink)
                    observation.update(round=block, position=position, arm=arm,
                                       executable_bytes=Path(arms[arm]).stat().st_size)
                    (warmups if block < 0 else samples).append(observation)
            cases.append({"case": f"decode-{frames}", "frames": frames, "qualified_bgr_bytes": len(expected),
                          "argv_after_program": [str(a) for a in decode("", clip, loops)[1:]],
                          "warmups": warmups, "samples": samples,
                          "summary": summarize(samples, "stock", frames) if samples else {}})
    return {"study": "ffmpeg-command-mszh-backptr", "input_bytes": clip.stat().st_size,
            "cpu_affinity": sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
            "products": products, "cases": cases}


def main():
    common = Path(subprocess.check_output(["git", "-C", ROOT, "rev-parse", "--path-format=absolute",
                                          "--git-common-dir"], text=True).strip()).parent
    ffmpeg_cache = common / ".research-cache/ffmpeg"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=os.getenv("VIVE_MSZH_PRODUCTS", ffmpeg_cache / "historical/mszh-backptr"))
    parser.add_argument("--prepare", action="store_true", help="build the matched FFmpeg products and author the AVI")
    parser.add_argument("--compiler", type=Path, default=os.getenv("NATIVE_C", common / "core/.lake/build/bin/nativeC"))
    parser.add_argument("--compiler-revision", help="record the checked Core issuer's Git revision")
    parser.add_argument("--ffmpeg-source", type=Path, default=os.getenv("VIVE_FFMPEG_SOURCE", ffmpeg_cache / "full-media-current/src-stock"))
    parser.add_argument("--stock-build", type=Path, help="reuse a configured FFmpeg 8.1.1 MSZH/AVI/rawvideo/null build")
    parser.add_argument("--cc", default=os.getenv("CC", "clang"))
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--rounds", type=int, default=6, help="timed three-arm blocks per frame count; zero only checks pixels")
    parser.add_argument("--cpu", type=int, help="pin Linux timing to one logical CPU")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.rounds < 0:
        parser.error("rounds must be nonnegative")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    cache = args.cache.resolve()
    receipt = cache / "products.json"
    if args.prepare or not receipt.is_file():
        products = prepare(args, cache)
    else:
        products = json.loads(receipt.read_text())
    report = products if args.prepare else replay(cache, products, args.rounds)
    data = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
