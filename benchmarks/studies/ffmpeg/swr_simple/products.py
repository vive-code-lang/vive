#!/usr/bin/env python3
"""Rebuild the three original sample-format paths into one FFmpeg executable."""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
INPUTS = HERE / "inputs"
PINS = json.loads((INPUTS / "sources.json").read_text())
PORT = Path("ports/ffmpeg/avutil/samplefmt")
ISSUERS = {"historical": PINS["issuer"], "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
           "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
UNITS = {
    "format.vive": ("sample_info", "sample_alt", "sample_name_offset", "sample_find", "sample_format_text",
                    "sample_layout", "sample_fill"),
    "samples.vive": ("sample_alloc", "sample_alloc_array", "sample_copy", "sample_silence"),
    "bytes.vive": ("sample_disjoint", "sample_within", "sample_paint", "sample_initialize"),
}
FILL = ("sample_paint", "sample_initialize")

sys.path.insert(0, str(HERE.parent))
from wave_pipeline.prepare import CONFIGURE
sys.path.insert(0, str(HERE.parents[1] / "avutil"))
import registered


def apply(folder, patch):
    subprocess.run(["git", "apply", "--whitespace=nowarn", patch], cwd=folder,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(folder.parent)}, check=True)


def stage(repo, cache):
    earlier = cache / "sources/prior"
    selected = cache / "sources/simple"
    if not (selected / "revision").is_file():
        for name, source in PINS["files"].items():
            dest = earlier / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(subprocess.check_output(["git", "-C", repo, "show",
                             source["public_revision"] + ":" + source["public_path"]]))
        apply(earlier, INPUTS / "prior.patch")
        shutil.copytree(earlier, selected, dirs_exist_ok=True)
        apply(selected, INPUTS / "simple.patch")
        (earlier / "revision").write_text(PINS["samplefmt"] + "\n")
        (selected / "revision").write_text(PINS["simple_byte_ranges"] + "\n")
    return earlier, selected


def issuer(args):
    if args.native_c:
        return args.native_c.absolute()
    if args.compiler != "historical":
        from benchmarks.studies.stdlib.utf8_marked.prepare import issuer as frozen_issuer
        return frozen_issuer(args, ISSUERS[args.compiler]) / ".lake/build/bin/nativeC"
    stage_tool = HERE.parent / "pcm_codecs/issuers/stage.py"
    root = args.cache / "issuers"
    name = PINS["issuer"][:9]
    core = root / name / "core"
    binary = core / ".lake/build/bin/nativeC"
    if not binary.is_file():
        subprocess.run([sys.executable, stage_tool, "--repo", args.repo, "--output", root, name], check=True)
        subprocess.run(["lake", "build", "nativeC"], cwd=core, check=True)
    return binary


def stock(args):
    if args.stock_build:
        return args.stock_build.resolve()
    source = registered.source(args)
    sdk = args.cache / "stock"
    sdk.mkdir(parents=True, exist_ok=True)
    if not (sdk / "ffbuild/config.mak").is_file():
        subprocess.run([source / "configure", *CONFIGURE], cwd=sdk, check=True)
    subprocess.run(["make", "-j" + str(args.jobs), "ffmpeg_g"], cwd=sdk, check=True)
    return sdk


def recipe(sdk, source, target):
    lines = subprocess.check_output(["make", "-sn", "-j1", "-W", source, "V=1", target],
                                    cwd=sdk, env={**os.environ, "MAKEFLAGS": ""}, text=True)
    return next(shlex.split(line) for line in lines.splitlines() if " -o " + target + " " in line)


def emit(tree, name, exports, native, runtime, dest):
    dest.mkdir(parents=True, exist_ok=True)
    module = tree / PORT / name
    trust = ["--trust-foreign-module", module] if name == "samples.vive" else []
    objects = []
    for symbol in exports:
        c = dest / (symbol + ".c")
        obj = c.with_suffix(".o")
        with c.open("wb") as sink:
            subprocess.run([native, "export", module, symbol, "vive_" + symbol, *trust],
                           stdout=sink, check=True)
        subprocess.run(["gcc", "-std=c11", "-O2", "-fPIC", "-I", runtime, "-c", c, "-o", obj], check=True)
        objects.append(obj)
    return objects


def checked_library(source, sdk, dest):
    upstream = (sdk / "src").resolve()
    original = upstream / "libavutil/samplefmt.c"
    overlay = dest / "src"
    patched = overlay / "libavutil/samplefmt.c"
    patched.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(original, patched)
    patch = source / PORT / "ffmpeg.patch"
    subprocess.run(["git", "apply", "--include=libavutil/samplefmt.c", patch], cwd=overlay,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(overlay.parent)}, check=True)
    (dest / "config.h").write_text((sdk / "config.h").read_text() + "\n#define CONFIG_LIBVIVE_SAMPLEFMT 1\n")
    for name in ("vive_samplefmt.h", "samplefmt_vive.h"):
        shutil.copyfile(source / PORT / name, dest / name)
    command = recipe(sdk, original, "libavutil/samplefmt.o")
    for i, arg in enumerate(command):
        if arg.endswith("/samplefmt.c"):
            command[i] = patched
        elif arg.endswith("/samplefmt.d"):
            command[i] = dest / "samplefmt.d"
    obj = dest / "samplefmt.o"
    command[command.index("-o") + 1] = obj
    command[1:1] = ["-I", dest, "-I", upstream / "libavutil"]
    subprocess.run(command, cwd=sdk, check=True)
    lib = dest / "libavutil.a"
    shutil.copyfile(sdk / "libavutil/libavutil.a", lib)
    subprocess.run(["ar", "rcs", lib, obj], check=True)
    return lib


def build(args):
    args.cache.mkdir(parents=True, exist_ok=True)
    dest = args.cache / ("product" if args.compiler == "historical" else "product-" + args.compiler)
    receipt = dest / "build.json"
    with registered.lock(args.cache / "product.lock"):
        if receipt.is_file():
            return json.loads(receipt.read_text())
        earlier, selected = stage(args.repo, args.cache)
        if args.compiler == "after":
            unified = args.cache / "sources/unified"
            for source in (earlier, selected):
                target = unified / source.name
                shutil.copytree(source, target, dirs_exist_ok=True)
                for path in target.rglob("*.vive"):
                    path.write_text(path.read_text().replace("import storage\n", ""))
            earlier, selected = unified / earlier.name, unified / selected.name
        start = time.monotonic_ns()
        native = issuer(args)
        issuer_ns = time.monotonic_ns() - start
        start = time.monotonic_ns()
        sdk = stock(args)
        stock_ns = time.monotonic_ns() - start
        start = time.monotonic_ns()
        runtime = native.parents[3] / "runtime"
        old = dest / "prior"
        candidate = dest / "simple"
        objects = [obj for name, exports in UNITS.items() for obj in emit(earlier, name, exports, native, runtime, old)]
        archive = old / "libvive_samplefmt.a"
        subprocess.run(["ar", "rcs", archive, *objects], check=True)
        lib = checked_library(earlier, sdk, old)
        new = []
        for obj in emit(selected, "bytes.vive", FILL, native, runtime, candidate):
            name = "vive_" + obj.stem
            renamed = dest / (obj.stem + ".o")
            subprocess.run(["objcopy", "--redefine-sym", name + "=simple_" + name, obj, renamed], check=True)
            new.append(renamed)
        public = [line.split()[0] for line in (INPUTS / "native-renames").read_text().splitlines()]
        renamed_stock = dest / "native-samplefmt.o"
        subprocess.run(["objcopy", "--redefine-syms", INPUTS / "native-renames",
                        sdk / "libavutil/samplefmt.o", renamed_stock], check=True)
        dispatcher = dest / "samplefmt-dispatch.o"
        fill = dest / "fill-dispatch.o"
        subprocess.run(["gcc", "-std=c11", "-O2", "-I", sdk, "-I", sdk / "src", "-c",
                        INPUTS / "attribution/dispatch.c", "-o", dispatcher], check=True)
        subprocess.run(["gcc", "-std=c11", "-O2", "-c", INPUTS / "fill/dispatch.c", "-o", fill], check=True)
        link = recipe(sdk, "libavutil/libavutil.a", "ffmpeg_g")
        image = dest / "ffmpeg"
        link[link.index("ffmpeg_g")] = image
        link[link.index("-lavutil")] = lib
        names = [*public, *("vive_" + name for name in FILL)]
        link[1:1] = [fill, *new, dispatcher, renamed_stock, *("-Wl,--wrap=" + name for name in names)]
        subprocess.run([*link, archive], cwd=sdk, check=True)
        donor = sdk / "ffmpeg_g"
        result = {"compiler": args.compiler, "issuer": ISSUERS[args.compiler], "samplefmt": PINS["samplefmt"], "prior": PINS["prior_byte_ranges"],
                  "simple": PINS["simple_byte_ranges"], "stock_revision": PINS["stock"], "stock": str(donor),
                  "image": str(image), "stock_bytes": donor.stat().st_size, "image_bytes": image.stat().st_size,
                  "native_c": str(native), "checked_exports": len(objects), "alternate_exports": len(new),
                  "issuer_seconds": issuer_ns / 1e9, "stock_seconds": stock_ns / 1e9,
                  "provider_and_link_seconds": (time.monotonic_ns() - start) / 1e9,
                  "ffmpeg_command": list(map(str, [*link, archive]))}
        receipt.write_text(json.dumps(result, indent=2) + "\n")
    return result


def options(parser):
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=lambda s: Path(s).resolve(),
                        default=Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "vive-bench/swr-simple")
    parser.add_argument("--stock-build", type=Path, help="complete upstream FFmpeg 8.1.1 SDK")
    parser.add_argument("--ffmpeg-source", dest="source", type=Path, help="upstream source for a cold full SDK")
    parser.add_argument("--compiler", choices=ISSUERS, default="historical")
    parser.add_argument("--native-c", type=Path, help="matching already built issuer for the chosen edition")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--jobs", "-j", type=int, default=4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    if args.sources_only:
        stage(args.repo, args.cache)
        if args.compiler == "historical":
            subprocess.run([sys.executable, HERE.parent / "pcm_codecs/issuers/stage.py", "--repo", args.repo,
                            "--output", args.cache / "issuers", PINS["issuer"][:9]], check=True)
        else:
            from benchmarks.studies.stdlib.utf8_marked.prepare import archive
            tree = args.cache / "issuer-source" / ISSUERS[args.compiler]
            if not tree.is_dir():
                archive(args.repo, ISSUERS[args.compiler], ["core"], tree)
    else:
        print(json.dumps(build(args), indent=2))
