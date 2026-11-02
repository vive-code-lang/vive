# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build and run the three real parser registrations on both original FFmpeg source distributions."""
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
ARMS = ("stock", "prior", "selected")
CODECS = ("mp3", "adpcm_adx", "h264", "png", "qoi", "mlp", "mpeg2video")
ORIGINS = ("official", "git")
SDK_OPTIONS = ["--disable-everything", "--disable-autodetect", "--disable-network", "--disable-doc", "--disable-debug",
               "--enable-static", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe", "--enable-zlib",
               "--enable-parser=adx,h264,mpegaudio,png,qoi,mlp,mpegvideo",
               "--enable-demuxer=adx,h264,mp3,png_pipe,qoi_pipe,mlp,mpegvideo,image2,ppm_pipe,wav,mpegps",
               "--enable-muxer=data,image2pipe,mlp,mpeg2video", "--enable-filter=scale,aresample,aformat,format",
               "--enable-decoder=adpcm_adx,h264,mp3,mp3float,png,qoi,mlp,mpeg2video,ppm,pcm_s16le",
               "--enable-encoder=png,qoi,mlp"]


def apply(tree, patch):
    subprocess.run(["git", "apply", "--whitespace=nowarn", patch], cwd=tree,
                   env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(tree.parent)), check=True)


def sdk(study, args, origin):
    if origin + "-stock" in args.tools:
        return args.tools[origin + "-stock"]
    root = study.output(args.cache) / "sdk" / origin
    build, src = root / "build", root / "source"
    if (build / "ffprobe").is_file():
        return build
    build.mkdir(parents=True, exist_ok=True)
    src.mkdir(exist_ok=True)
    archive = (args.archive if origin == "git" else
               args.tools.get("official-archive", args.cache / "ffmpeg-8.1.1.tar.xz"))
    if not archive.is_file():
        url = ("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + study.manifest["ffmpeg_revision"] if origin == "git"
               else "https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz")
        archive.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url) as reply, archive.open("wb") as output:
            shutil.copyfileobj(reply, output)
    subprocess.run(["tar", "-xf", archive, "--strip-components=1", "-C", src], check=True)
    with (root / "build.log").open("w") as log:
        subprocess.run([src / "configure", *SDK_OPTIONS, "--cc=" + args.cc], cwd=build,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
        subprocess.run(["make", "-j" + str(args.jobs), "ffmpeg", "ffprobe"], cwd=build,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    return build


def provider(source, core, output, cc):
    sys.path.insert(0, str(source / "ports/ffmpeg"))
    os.environ["VIVE_STDLIB"] = str(source / "core/std")
    from parser_combine.build import library
    library(output, core / ".lake/build/bin/nativeC", cc, core / "runtime")


def link(stock, library, destination, program, client=None, flags=()):
    target = program + "_g"
    recipes = subprocess.check_output(["make", "-snW", "libavcodec/libavcodec.a", "V=1", target], cwd=stock, text=True)
    command, = (shlex.split(line) for line in recipes.splitlines() if " -o " + target + " " in line)
    command[command.index(target)] = str(destination)
    command[command.index("-lavcodec")] = str(library)
    if client:
        obj = destination.with_suffix(".o")
        subprocess.run([command[0], "-O2", "-I", stock, "-I", stock / "src", *flags, "-c", client, "-o", obj], check=True)
        command = [arg for arg in command if not (arg.startswith("fftools/") and arg.endswith(".o"))]
        command.insert(command.index(str(destination)) + 1, str(obj))
        if "-DOBSERVE" in flags:
            command += ["-Wl,--wrap=ff_combine_frame", "-Wl,--wrap=av_fast_realloc"]
    subprocess.run(command, cwd=stock, check=True)


def actors(study, args, core, stock, origin, sources, timer):
    output = study.output(args.cache)
    upstream = (stock / "src").resolve()
    for arm in ARMS:
        directory = output / origin / arm
        directory.mkdir(parents=True, exist_ok=True)
        original = stock / "libavcodec/libavcodec.a"
        library = original
        if arm != "stock":
            tree = directory / "upstream"
            for path in ("configure", "libavcodec/parser.c"):
                dest = tree / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(upstream / path, dest)
            apply(tree, sources[arm] / "ports/ffmpeg/parser_combine/ffmpeg.patch")
            inc = output / ("provider-" + arm)
            unit = directory / "parser.o"
            subprocess.run([args.cc, "-std=c17", "-O3", "-fPIC", "-DHAVE_AV_CONFIG_H", "-I", stock, "-I", upstream,
                            "-I", upstream / "libavcodec", "-I", inc, "-DCONFIG_LIBVIVE_PARSER_COMBINE=1",
                            "-c", tree / "libavcodec/parser.c", "-o", unit], check=True)
            library = directory / "libavcodec.a"
            shutil.copyfile(original, library)
            subprocess.run(["ar", "rcs", library, unit, *sorted(inc.glob("*.o"))], check=True)
            symbols = subprocess.check_output(["nm", "-u", unit], text=True).split()
            if ("vive_parser_append" in symbols) != (arm == "prior"):
                raise ValueError(f"{arm} does not have the historical append call boundary")
        link(stock, library, directory / "clock", "ffprobe", timer)
        link(stock, library, directory / "observed", "ffprobe", sources["selected"] / "ports/ffmpeg/parser_combine/registered.c",
             ["-DOBSERVE"])
        link(stock, library, directory / "installed", "ffprobe", HERE / "installed.c")
        for program in ("ffprobe", "ffmpeg"):
            link(stock, library, directory / program, program)


def build(study, args):
    out = study.output(args.cache)
    out.mkdir(parents=True, exist_ok=True)
    core = args.tools.get("issuer-core", study.source(args.sources, "issuer") / "core")
    if not (core / ".lake/build/bin/nativeC").is_file():
        subprocess.run([args.tools.get("lake", "lake"), "build", "nativeC"], cwd=core, check=True)
    source = study.source(args.sources, "port")
    prior = out / "prior-source"
    shutil.copytree(source, prior, dirs_exist_ok=True)
    apply(prior, HERE / "prior.patch")
    sources = {"selected": source, "prior": prior}
    for name, role in sources.items():
        subprocess.run([sys.executable, HERE / "driver.py", "provider", role, core, out / ("provider-" + name), args.cc],
                       check=True)
    timer_tree = out / "timer-source"
    shutil.copytree(source, timer_tree, dirs_exist_ok=True)
    apply(timer_tree, HERE / "clock.patch")
    stocks = {}
    for origin in ORIGINS:
        stocks[origin] = sdk(study, args, origin)
        actors(study, args, core, stocks[origin], origin, sources, timer_tree / "ports/ffmpeg/parser_combine/registered.c")
    from .media import prepare
    prepare(out / "media", args.tools.get("generator", stocks["git"] / "ffmpeg"), args.inputs)
    receipt = {"source": study.manifest["sources"]["port"]["revision"], "prior_source": study.manifest["prior_source"],
               "compiler_source": "ff4078534545975636b19739b790edbaad074970", "upstream": study.manifest["ffmpeg_revision"],
               "cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
               "origins": list(stocks)}
    (out / "build.json").write_text(json.dumps(receipt, indent=2) + "\n")


def parse_clock(path):
    lines = path.read_text().splitlines()
    work = dict(item.split("=") for item in lines[0].split()[1:])
    clocks = dict(line.split("=") for line in lines[1:])
    return {"operation_ns": int(clocks["elapsed_ns"]), "process_cpu_ns": int(clocks["cpu_ns"]),
            "frames": int(work["frames"]), "payload_bytes": int(work["bytes"]), "av_parser_calls": int(work["api"])}


def qualified(path):
    return {"parser_payload_bytes": path.stat().st_size}


def jobs(study, products, work):
    from model import Job
    root = study.output(products.cache)
    counts = json.loads((HERE / "original-repeats.json").read_text())
    jobs = []
    for origin in ORIGINS:
        for codec in CODECS:
            path = products.inputs.get(codec, root / "media" / codec)
            for mode, chunk in (("fragmented", 0), ("contiguous", 1 << 30)):
                count = counts[origin][codec + "/" + mode] if os.environ.get("VIVE_PARSER_ORIGINAL_REPEATS") == "1" else 4
                timing, qualification = {}, {}
                for arm in ARMS:
                    directory = root / origin / arm
                    clock = products.exe(arm, (directory / "clock").relative_to(products.cache))
                    timing[arm] = [clock, codec, path, chunk, 131072, count, 0, "-"]
                    qualification[arm] = [sys.executable, HERE / "qualify.py", directory, codec, mode, path]
                jobs.append(Job(origin + "-" + codec + "-" + mode, timing, qualified, count, "parse and flush",
                                inner_timer=parse_clock, qualification=qualification))
    return jobs


if __name__ == "__main__":
    if sys.argv[1] != "provider":
        raise SystemExit("use reservation_products/prepare.py to build the registered actors")
    provider(*map(Path, sys.argv[2:5]), sys.argv[5])
