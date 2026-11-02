# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Relink the two original MOV index registrations against one FFmpeg stock SDK."""
import json
import os
from pathlib import Path
import shutil
import subprocess

from build_mp3 import link, recipe, stock_sdk

HERE = Path(__file__).resolve().parent
PROCS = {"mov_unpack_sizes": "sizes", "mov_stts_run": "run_clock", "mov_ctts_run": "ctts_run",
         "mov_sync_sample": "sync_sample", "mov_packet_flags": "packet_flags", "mov_mp3_parser": "mp3_packet",
         "mov_handbrake_version": "handbrake", "mov_audio_group": "audio_group"}
HISTORICAL_ISSUER = "4014c3e5bee51015278037a0c2a3f4847c706443"


def build(args, issuer, ffmpeg):
    stock = stock_sdk(args)
    source = args.sources / "mov-index"
    port = source / "ports/ffmpeg/mov/registered"
    target = args.cache / "historical/mov-index"
    target.mkdir(parents=True, exist_ok=True)
    objects = []
    for proc, stem in PROCS.items():
        generated = target / (stem + ".c")
        with generated.open("w") as out:
            subprocess.run([args.native_c, "export", port / (stem + ".vive"), proc, "vive_" + proc], stdout=out, check=True)
        obj = generated.with_suffix(".o")
        subprocess.run([args.cc, "-O2", "-fPIC", "-I", args.native_c.parents[3] / "runtime", "-c", generated, "-o", obj],
                       check=True)
        objects.append(obj)
    stock_library = stock / "libavformat/libavformat.a"
    original = (stock / "src/libavformat/mov.c").resolve()
    for arm in ("stock", "chunk", "packet"):
        directory = target / arm
        host = directory / "libavformat/mov.c"
        host.parent.mkdir(parents=True, exist_ok=True)
        library = stock_library
        if arm != "stock":
            shutil.copyfile(original, host)
            env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(directory.parent))
            patches = ["ffmpeg.patch"] + (["audio_group_per_packet.patch"] if arm == "packet" else [])
            for patch in patches:
                subprocess.run(["git", "apply", "--whitespace=nowarn", "--include=libavformat/mov.c", port / patch],
                               cwd=directory, env=env, check=True)
            command = recipe(stock, original, "libavformat/mov.o")
            unit = directory / "mov.o"
            command[command.index("-o") + 1] = str(unit)
            if "-MF" in command:
                command[command.index("-MF") + 1] = str(directory / "mov.d")
            command[-1] = str(host)
            subprocess.run([*command, "-I", original.parent, "-I", port, "-DCONFIG_LIBVIVE_MOV=1"], cwd=stock, check=True)
            library = directory / "libavformat.a"
            shutil.copyfile(stock_library, library)
            subprocess.run(["ar", "rcs", library, unit, *objects], check=True)
        link(stock, library, directory / "timer", "ffprobe", port / "audio_index_bench.c")
        link(stock, library, directory / "witness", "ffprobe", HERE / "mov_witness.c")
    result = {"upstream": ffmpeg, "registered_source": (source / "revision").read_text().strip(),
              "historical_issuer": HISTORICAL_ISSUER, "public_issuer_source": issuer, "stock_build": str(stock),
              "c_compiler": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]}
    (target / "build.json").write_text(json.dumps(result, indent=2) + "\n")
