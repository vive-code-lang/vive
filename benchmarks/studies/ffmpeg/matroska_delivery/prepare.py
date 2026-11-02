"""Build the registered Matroska providers and public FFmpeg clients outside the timing loop."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RETAINED = HERE / "retained"
sys.path.insert(0, str(ROOT / "ports/ffmpeg/upstream"))
from avclient import client_link

FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
CONFIG = ("--disable-everything --disable-autodetect --disable-doc --disable-debug --disable-ffplay "
          "--enable-ffmpeg --enable-ffprobe --enable-protocol=file,pipe "
          "--enable-demuxer=matroska,pcm_s16le,rawvideo,srt,webvtt "
          "--enable-muxer=matroska,pcm_s16le,data,rawvideo,srt,webvtt,webm "
          "--enable-decoder=pcm_s16le,flac,rawvideo,ffv1,subrip,webvtt,wavpack "
          "--enable-encoder=pcm_s16le,flac,rawvideo,ffv1,subrip,webvtt,wavpack "
          "--enable-filter=aformat,aresample,anull,format,scale --enable-version3").split()
FEATURES = {
    "blocks": ("MKVBLOCKS", "mkv_laces/blocks.vive", ["mkv_block_laces"]),
    "delivery": ("MKVDELIVERY", "mkv_fifo/queue.vive", ["mkv_queue_push", "mkv_queue_pop", "mkv_queue_clear"]),
    "frames": ("MKVFRAME", "mkv_frame/acquire.vive", ["mkv_frame_buffer"]),
}
PROFILES = {"laces": ["blocks"], "fifo": ["delivery"], "fifo-copy": ["delivery"], "fifo-poll": ["delivery"],
            "fifo-both": ["delivery"], "frames": ["delivery", "frames"]}


def command(args, cwd=None):
    return subprocess.check_output([str(x) for x in args], cwd=cwd, text=True)


def recipe(stock, target, newer):
    rows = command(["make", "-snW", newer, "V=1", target], stock).splitlines()
    line, = (s for s in rows if f" -o {target} " in s)
    return shlex.split(line)


def set_option(cmd, opt, value):
    cmd[cmd.index(opt) + 1] = str(value)


def emit(core, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    native = core / ".lake/build/bin/nativeC"
    storage_import = "import storage" in (core / "std/bit_reader_le.vive").read_text().splitlines()
    objects = {}
    for feature, (_, relative, exports) in FEATURES.items():
        source = ROOT / "benchmarks/cases/ports/ffmpeg/formats" / relative
        entry = source
        if storage_import:
            entry = out / (feature + ".vive")
            entry.write_text("import storage\nimport " + os.path.relpath(source, out) + "\n")
        objects[feature] = []
        for name in exports:
            c, obj = out / (name + ".c"), out / (name + ".o")
            cmd = [native, "export", entry, name, "vive_" + name]
            if feature != "blocks":
                cmd.extend(["--trust-foreign-module", source])
            with c.open("w") as f:
                subprocess.run(cmd, stdout=f, check=True)
            command([cc, "-O3", "-fPIC", "-I" + str(core / "runtime"), "-c", c, "-o", obj])
            objects[feature].append(obj)
    return objects


def fifo_trial(out, profile):
    header = (RETAINED / "mkv_delivery_adapter.h").read_text()
    if profile in ("fifo-copy", "fifo-both"):
        header = header.replace("av_packet_move_ref((AVPacket *)(uintptr_t)dst, &p->pkt);",
                                "*(AVPacket *)(uintptr_t)dst = p->pkt;")
    if profile in ("fifo-poll", "fifo-both"):
        header = header.replace("uint64_t first, last, found;",
                                "uint64_t first, last, found;\n    if (!q->head)\n        return 0;")
    (out / "mkv_delivery_adapter.h").write_text(header)


def prepare_arm(stock, cache, compile_recipe, client_recipe, ffmpeg_recipe, ffprobe_recipe, label, profile, objects):
    name = "stock" if profile == "stock" else label + "-" + profile
    out = cache / name
    out.mkdir(parents=True, exist_ok=True)
    features = PROFILES.get(profile, [])
    imported = [o for f in features for o in objects[f]]
    original = (stock / "src").resolve()
    if profile.startswith("fifo-"):
        fifo_trial(out, profile)

    def demuxer(observed):
        build = out / ("observe" if observed else "timed")
        folder = build / "libavformat"
        folder.mkdir(parents=True, exist_ok=True)
        source = folder / "matroskadec.c"
        shutil.copyfile(original / "libavformat/matroskadec.c", source)
        patches = (["delivery"] if observed and "delivery" not in features else []) + features
        for f in patches:
            subprocess.run(["git", "apply", "--whitespace=nowarn", RETAINED / (f + ".patch")], cwd=build,
                           env={**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}, check=True)
        if observed:
            marker = "/*\n * Put one packet in an application-supplied AVPacket struct."
            text = source.read_text()
            start = text.index(marker)
            source.write_text(text[:start] + '#include "queue_metrics.h"\n\n' + text[start:])
        cmd = compile_recipe.copy()
        # FFmpeg assertions retain __FILE__. Keep diagnostic strings and linked code layout comparable.
        cmd[1:1] = [f"-ffile-prefix-map={out}=matroska-delivery/{profile}",
                    "-I" + str(out), "-I" + str(RETAINED), "-I" + str(HERE),
                    "-I" + str(original / "libavformat"), *[f"-DCONFIG_LIBVIVE_{value[0]}={int(f in features)}" for f, value in FEATURES.items()]]
        cmd[next(i for i, word in enumerate(cmd) if word.endswith("/matroskadec.c"))] = str(source)
        obj = build / "matroskadec.o"
        for opt, path in (("-MF", build / "matroskadec.d"), ("-MT", obj), ("-o", obj)):
            set_option(cmd, opt, path)
        command(cmd, stock)
        archive = build / "libavformat.a"
        shutil.copyfile(stock / "libavformat/libavformat.a", archive)
        command(["ar", "rcs", archive, obj])
        refs = sorted(row.split()[-1] for row in command(["nm", "-u", obj]).splitlines() if "vive_mkv_" in row)
        expected = sorted("vive_" + e for f in features for e in FEATURES[f][2])
        if refs != expected:
            raise ValueError(f"{name} registered imports {refs}, expected {expected}")
        return archive, refs

    def link(base, dest, archive, source=None):
        cmd = base.copy()
        set_option(cmd, "-o", out / dest)
        pos = cmd.index("-lavformat")
        cmd[pos:pos + 1] = [str(archive), *map(str, imported)]
        if source:
            cmd[1:1] = ["-I" + str(stock), "-I" + str(original), str(source)]
        command(cmd, stock)

    if profile == "stock":
        archive, refs = stock / "libavformat/libavformat.a", []
    else:
        archive, refs = demuxer(False)
    for exe, filename in (("drain", "drain.c"), ("hold", "lifetime.c"), ("buffers", "buffer_probe.c")):
        link(client_recipe, exe, archive, RETAINED / filename)
    if profile in ("stock", "fifo", "frames"):
        link(ffmpeg_recipe, "ffmpeg", archive)
        link(ffprobe_recipe, "ffprobe", archive)
    observed, _ = demuxer(True)
    link(client_recipe, "queue", observed, HERE / "queue_probe.c")
    return name, refs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", required=True, type=Path, help="destination for prepared public clients")
    parser.add_argument("--ffmpeg-source", type=Path, help="FFmpeg checkout at " + FFMPEG)
    parser.add_argument("--stock-build", type=Path, help="reuse an already configured FFmpeg 8.1.1 build")
    parser.add_argument("--core", action="append", nargs=3, metavar=("LABEL", "CORE_TREE", "GIT_REVISION"),
                        help="built Core tree and compiler revision. Repeat for before/after.")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    # The standalone build controls its own job count, including the dry-run link recipes.
    os.environ.pop("MAKEFLAGS", None)
    cache = args.cache.resolve()
    stock = args.stock_build.resolve() if args.stock_build else cache / "ffmpeg-build"
    if not args.stock_build:
        if not args.ffmpeg_source:
            parser.error("supply --ffmpeg-source or --stock-build")
        stock.mkdir(parents=True, exist_ok=True)
        if not (stock / "config.h").exists():
            subprocess.run([args.ffmpeg_source.resolve() / "configure", *CONFIG, "--cc=" + args.cc], cwd=stock, check=True)
        subprocess.run(["make", f"-j{args.jobs}", "ffmpeg", "ffprobe"], cwd=stock, check=True)
    cores = args.core or [("current", ROOT / "core", command(["git", "rev-parse", "HEAD"], ROOT).strip())]
    cache.mkdir(parents=True, exist_ok=True)
    compiled = {label: emit(Path(path).resolve(), cache / ("exports-" + label), args.cc) for label, path, _ in cores}
    recipes = (recipe(stock, "libavformat/matroskadec.o", "src/libavformat/matroskadec.c"), client_link(stock),
               recipe(stock, "ffmpeg_g", "libavformat/libavformat.a"), recipe(stock, "ffprobe_g", "libavformat/libavformat.a"))
    jobs = [("stock", "stock", {}), *[(label, p, compiled[label]) for label, _, _ in cores for p in PROFILES]]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        arms = dict(pool.map(lambda job: prepare_arm(stock, cache, *recipes, *job), jobs))
    version = command([stock / "ffprobe", "-version"]).splitlines()
    report = {"ffmpeg_revision": FFMPEG, "version": version[0],
              "configuration": next(line.removeprefix("configuration: ") for line in version if line.startswith("configuration: ")),
              "compiler": command([args.cc, "--version"]).splitlines()[0], "core_revisions": {c[0]: c[2] for c in cores},
              "registered_imports": arms}
    (cache / "build.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(arms)} registered Matroska products in {cache}")


if __name__ == "__main__":
    main()
