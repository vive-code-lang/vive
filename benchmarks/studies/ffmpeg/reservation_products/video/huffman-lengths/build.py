"""Relink the original native frame driver and its two measured variants."""
import json
from pathlib import Path
import os
import shutil
import subprocess
from time import perf_counter_ns

from reservation_products.frame_sdk import stock
from reservation_products.sdk import command, compile_unit, link_tool
from .markers import FUNCTIONS, instrument

HERE = Path(__file__).resolve().parent


def frame_source(upstream, directory):
    overlay = directory / "source"
    codec = overlay / "libavcodec"
    codec.mkdir(parents=True, exist_ok=True)
    for name in ("huffman.c", "huffyuv.c", "huffyuvenc.c", "huffyuvdec.c", "huffyuv.h"):
        shutil.copyfile(upstream / "libavcodec" / name, codec / name)
    command(["git", "apply", "--whitespace=nowarn", HERE / "frame.patch"], overlay,
            directory / "build.log", os.environ | {"GIT_CEILING_DIRECTORIES": str(directory)})
    return overlay


def frame_product(build, upstream, matched, directory, cc, mode):
    directory.mkdir(parents=True, exist_ok=True)
    overlay = directory / "source"
    shutil.copytree(matched, overlay, dirs_exist_ok=True)
    log = directory / "build.log"
    components = ["huffyuv", "huffyuvdec", "huffyuvenc"]
    objects = []
    if mode != "plain":
        components.append("huffman")
        for unit in FUNCTIONS:
            source = overlay / "libavcodec" / (unit + ".c")
            source.write_text(instrument(unit, source.read_text(), mode))
        timer = directory / "hf_measure.o"
        command([cc, "-std=c17", "-O3", "-c", HERE / "hf_measure.c", "-o", timer], directory, log)
        objects.append(timer)
    for name in components:
        obj = directory / (name + ".o")
        flags = ["-I" + str(HERE), "-I" + str(overlay / "libavcodec")]
        compile_unit(build, upstream, overlay, "libavcodec/" + name, obj, flags, log)
        objects.append(obj)
    link_tool(build, "ffmpeg", directory / "ffmpeg", objects, [], log, symbols=True)


def leaf(study, args, directory):
    source = study.source(args.sources, "planner") / "ports/ffmpeg/huffman_lengths/lengths.vive"
    core = args.core or study.source(args.sources, "issuer") / "core"
    native = args.native_c or core / ".lake/build/bin/nativeC"
    generated = directory / "generated"
    generated.mkdir(exist_ok=True)
    subprocess.run([native, "export-many", source, generated, "avcodec_huffman_lengths",
                    "vive_avcodec_huffman_lengths", "--inline-private"], cwd=core, check=True)
    c_file = generated / "vive_avcodec_huffman_lengths.c"
    command([args.cc, "-std=c17", "-O3", "-I", core / "runtime", c_file, HERE / "leaf.c",
             "-o", directory / "planner"], directory, directory / "build.log")


def prepare(study, args):
    for origin in args.arm or ("git", "official"):
        start = perf_counter_ns()
        archive = args.archive if origin == "git" else args.tools["official-archive"]
        upstream, build = stock(args.cache, origin, archive, args.cc, args.jobs)
        root = study.output(args.cache) / origin
        root.mkdir(parents=True, exist_ok=True)
        matched = frame_source(upstream, root)
        for mode in ("plain", "whole", "sections", "capture"):
            frame_product(build, upstream, matched, root / mode, args.cc, mode)
        leaf(study, args, root)
        (root / "registered.json").write_text(json.dumps({
            "origin": origin, "upstream": study.manifest["ffmpeg_revision"],
            "frame_driver": "ebf14b62e256f90189ccb181a09a9480941f70b7",
            "native_length_symbol": "ff_huff_gen_len_table", "checked_planner": "34f7462a8b731617df93b7176b4d419c9c9dcc27",
            "core_issuer": "29176212", "build_elapsed_ns": perf_counter_ns() - start,
        }, indent=2) + "\n")
