#!/usr/bin/env python3
"""Build the original G.711 AVCodec products from their public Core and FFmpeg revisions."""
import argparse
import importlib.util
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
from prepare import stage_snapshot
from reservation_products.prepare import issuer_lock

PINS = json.loads((HERE / "source.json").read_text())
ROLES = ("stock", "arithmetic", "table", "map", "checked")
PROCEDURES = ("decode_mulaw", "decode_alaw", "encode_mulaw", "encode_alaw")
SDK_DIRS = {"arithmetic": "vive-substitution", "table": "vive-substitution-table", "map": "vive-substitution-map"}
M5_DIRS = {"arithmetic": "codec-bench-m5max-20261026", "table": "codec-bench-m5max-tabulated-20261026",
           "map": "codec-bench-m5max-map-20261026"}


def module(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def write_receipt(actor, data):
    with tempfile.NamedTemporaryFile(mode="w", dir=actor, delete=False) as pending:
        pending.write(json.dumps(data, indent=2) + "\n")
    Path(pending.name).replace(actor / "build.json")


def stage(repo, cache, role):
    revision = PINS["map" if role == "stock" else role]
    roots = ["ports/ffmpeg/codec_bench.c", "ports/ffmpeg/codec_bench.py", "ports/ffmpeg/fixtures.py", "ports/ffmpeg/reference.py",
             "ports/ffmpeg/g711.vive", "ports/ffmpeg/upstream/build.py",
             "ports/ffmpeg/upstream/vive-g711.patch", "ports/ffmpeg/upstream/vive_g711.h",
             "ports/ffmpeg/upstream/vive_pcm.h"]
    if role != "stock":
        roots += ["core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/lakefile.toml",
                  "core/lake-manifest.json", "core/lean-toolchain", "core/runtime", "core/std"]
    files = subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", "--name-only", revision, *roots], text=True).splitlines()
    return stage_snapshot(repo, cache / "sources", role, revision, {"revision": revision, "files": files})


def build(args, role, archive):
    out = args.cache.resolve() / "g711-codec"
    actor = out / "actors" / role
    actor.mkdir(parents=True, exist_ok=True)
    source = stage(args.repo, out, role)
    port = source / "ports/ffmpeg"
    lib = None
    extents = {}
    if role != "stock":
        core = source / "core"
        native = core / ".lake/build/bin/nativeC"
        if not native.is_file():
            subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
        units = actor / "exports"
        units.mkdir(exist_ok=True)
        objects = []
        for procedure in PROCEDURES:
            c = units / (procedure + ".c")
            obj = units / (procedure + ".o")
            c.write_bytes(subprocess.check_output([native, "export", port / "g711.vive", procedure,
                                                   "vive_" + procedure], cwd=core))
            subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-I", core / "runtime", "-c", c, "-o", obj], check=True)
            extents[procedure] = {"generated_c": c.stat().st_size, "object": obj.stat().st_size}
            objects.append(obj)
        lib = units / "libvive_g711.a"
        subprocess.run(["ar", "rcs", lib, *objects], check=True)
    sdk = out / "sdk" / role
    builder = module(port / "upstream/build.py")
    builder.CONFIG.append("--cc=" + args.cc)
    program = builder.build(sdk, archive, lib, args.jobs)
    mode = "stock" if role == "stock" else "vive"
    sys.path.insert(0, str(port))
    resident = module(port / "codec_bench.py").link(sdk, actor, mode, [args.cc])
    with tempfile.TemporaryDirectory(dir=actor) as staging:
        executable = Path(staging) / "ffmpeg"
        shutil.copy2(program, executable)
        executable.replace(actor / "ffmpeg")
    resident.replace(actor / "resident")
    receipt = {"source": PINS["map" if role == "stock" else role], "ffmpeg": PINS["ffmpeg"], "role": role,
               "compiler": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
               "exports": extents, "resident_bytes": (actor / "resident").stat().st_size, "ffmpeg_bytes": program.stat().st_size}
    write_receipt(actor, receipt)
    return actor


def original_cache(cache, original):
    root = cache.resolve() / "g711-codec/actors"
    stock = original / M5_DIRS["arithmetic"] / "codec-bench-stock"
    for role, name in M5_DIRS.items():
        if (original / name / "codec-bench-stock").read_bytes() != stock.read_bytes():
            raise ValueError(f"{role} historical stock resident differs")
    for role in ("stock", *M5_DIRS):
        actor = root / role
        actor.mkdir(parents=True, exist_ok=True)
        historic = "arithmetic" if role == "stock" else role
        mode = "stock" if role == "stock" else "vive"
        resident = original / M5_DIRS[historic] / ("codec-bench-" + mode)
        executable = original / SDK_DIRS[historic] / mode / "ffmpeg"
        with tempfile.TemporaryDirectory(dir=actor) as staging:
            for src, name in ((resident, "resident"), (executable, "ffmpeg")):
                link = Path(staging) / name
                link.symlink_to(src.resolve())
                link.replace(actor / name)
        write_receipt(actor, {"role": role, "source": PINS[historic], "ffmpeg": PINS["ffmpeg"],
                              "original_m5_resident": str(resident), "resident_bytes": resident.stat().st_size,
                              "ffmpeg_bytes": executable.stat().st_size})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_FFMPEG_CACHE", tempfile.gettempdir())))
    parser.add_argument("--archive", type=Path, help="FFmpeg codeload archive at the original commit")
    parser.add_argument("--roles", nargs="+", choices=ROLES, default=ROLES)
    parser.add_argument("--original-m5-cache", type=Path, help="adopt the three original matched actor directories")
    parser.add_argument("--cc", default="clang" if platform.system() == "Darwin" else "clang-18")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.original_m5_cache:
        original_cache(args.cache, args.original_m5_cache)
        return
    cache = args.cache.resolve() / "g711-codec"
    archive = args.archive or cache / "n8.1.1.tar.gz"
    if args.archive is None:
        with issuer_lock(cache / "build-locks" / "ffmpeg-source"):
            if not archive.is_file():
                with tempfile.TemporaryDirectory(dir=cache) as staging:
                    download = Path(staging) / archive.name
                    url = "https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + PINS["ffmpeg"]
                    with urllib.request.urlopen(url) as stream, download.open("wb") as target:
                        shutil.copyfileobj(stream, target)
                    download.replace(archive)
    cc_version = subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]
    for role in args.roles:
        with issuer_lock(cache / "build-locks" / role):
            receipt = cache / "actors" / role / "build.json"
            if receipt.is_file():
                previous = json.loads(receipt.read_text())
                pin = PINS["map" if role == "stock" else role]
                if previous.get("compiler") == cc_version and previous["source"] == pin and previous["ffmpeg"] == PINS["ffmpeg"]:
                    continue
            build(args, role, archive.resolve())


if __name__ == "__main__":
    main()
