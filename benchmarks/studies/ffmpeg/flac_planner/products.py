#!/usr/bin/env python3
"""Build the four registered FLAC planner clients from their original public Git sources."""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
from prepare import stage_snapshot
from reservation_products.prepare import issuer_lock

ORIGINAL = "c9dd996663799e97a09eec5ce938ba0c182aa668"
SELECTED = "af16365297bd40a10cc24cfee380168a0bf027d6"
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
ROLES = ("stock", "original", "left_only", "stereo_intervals")
PORT = [
    "core/std/bit_writer.vive", "core/std/bit_reader.vive", "core/std/byte_io.vive",
    "ports/ffmpeg/flac_encode.vive", "ports/ffmpeg/flac_encode_subframe.vive",
    "ports/ffmpeg/flac_framing.vive",
]
UPSTREAM = [
    "build.py", "flac_build.py", "flac_encode_build.py", "flac_encode_check.py",
    "flac_encode_compare.py", "flac_encode_api.c", "flac_encode.patch",
    "flac_encode_adapter.h", "flac_encode_vive.h", "flac_upstream_check.py",
    "qoi_upstream_check.py", "qoi_build.py",
]
CHECKED_FILES = [
    *PORT, "core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/runtime",
    "core/lakefile.toml", "core/lake-manifest.json", "core/lean-toolchain", "core/std/structural_keys.vive",
    "ports/ffmpeg/reference.py", "ports/ffmpeg/flac_check.py",
    "ports/ffmpeg/results/flac-encode/left-bound.patch",
    "ports/ffmpeg/results/flac-encode/planner.json",
    *["ports/ffmpeg/upstream/" + name for name in UPSTREAM],
]


def directory(cache):
    return cache.resolve() / "historical" / "flac-planner"


def sources(repo, root):
    location = root / "sources"
    selected = location / "stereo_intervals"
    marker = selected / "revision"
    if not marker.is_file() or marker.read_text().strip() != SELECTED:
        files = subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", "--name-only",
                                         SELECTED, *CHECKED_FILES], text=True).splitlines()
        selected = stage_snapshot(repo, location, "stereo_intervals", SELECTED,
                                  {"revision": SELECTED, "files": files})
    original = stage_snapshot(repo, location, "original", ORIGINAL, {"revision": ORIGINAL, "files": PORT})
    patch = selected / "ports/ffmpeg/results/flac-encode/left-bound.patch"
    left = stage_snapshot(repo, location, "left_only", ORIGINAL, {"revision": ORIGINAL + "+left-bound@" + SELECTED, "files": PORT}, patch=patch)
    return {"original": original, "left_only": left, "stereo_intervals": selected}


def link_client(cc, sdk, upstream, role, objects, output):
    config = dict(line.split("=", 1) for line in (sdk / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    libs = [token for lib in ("avcodec", "avutil") for token in shlex.split(config["EXTRALIBS-" + lib])]
    if role != "stock":
        libs[libs.index("-lvive_flac_encode")] = str(objects / (role + ".o"))
    subprocess.run([cc, "-std=c11", "-O3", "-I", sdk, "-I", (sdk / "src").resolve(),
                    upstream / "flac_encode_api.c", sdk / "libavcodec/libavcodec.a",
                    sdk / "libavutil/libavutil.a", *libs, "-o", output], check=True)


def build(args, root, actors, roles):
    selected = roles["stereo_intervals"]
    core = selected / "core"
    native = core / ".lake/build/bin/nativeC"
    if not native.is_file():
        subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    upstream = selected / "ports/ffmpeg/upstream"
    sys.path.insert(0, str(upstream))
    import flac_encode_build

    for role, source in roles.items():
        c_file = actors / (role + ".c")
        with c_file.open("wb") as out:
            subprocess.run([native, "export", source / "ports/ffmpeg/flac_encode.vive",
                            "flac_encode_frame", "vive_flac_encode_frame"], stdout=out, check=True)
        subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-I", core / "runtime",
                        "-include", upstream / "flac_encode_vive.h", "-c", c_file,
                        "-o", actors / (role + ".o")], check=True)
    lib = actors / "libvive_flac_encode.a"
    subprocess.run(["ar", "rcs", lib, actors / "stereo_intervals.o"], check=True)
    archive = args.archive
    if archive is None:
        archive = root / "ffmpeg-8.1.1.tar.gz"
        if not archive.is_file():
            with tempfile.NamedTemporaryFile(dir=root, delete=False) as pending:
                urllib.request.urlretrieve("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + FFMPEG,
                                           pending.name)
            Path(pending.name).replace(archive)
    sdk = root / "sdk"
    for mode in ("stock", "vive"):
        flac_encode_build.build(sdk, archive.resolve(), mode, native, args.cc, args.jobs, selected,
                                lib if mode == "vive" else None)
    for role in ROLES:
        linked = sdk / ("stock" if role == "stock" else "vive")
        link_client(args.cc, linked, upstream, role, actors, actors / ("api-" + role))
    shutil.copy2(sdk / "stock/ffmpeg", actors / "stock-ffmpeg")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_FFMPEG_CACHE", tempfile.gettempdir())))
    parser.add_argument("--archive", type=Path, help="FFmpeg codeload tar.gz for the recorded release commit")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--original-m5-cache", type=Path, help="adopt the preserved original four Mac clients")
    args = parser.parse_args()
    root = directory(args.cache)
    root.mkdir(parents=True, exist_ok=True)
    with issuer_lock(root / "locks" / "products"):
        roles = sources(args.repo.resolve(), root)
        if args.stage_only:
            return
        actors = root / "actors"
        actors.mkdir(exist_ok=True)
        if args.original_m5_cache:
            original = args.original_m5_cache.resolve() / "flac-encode-perf/release/portable"
            for role in ROLES:
                shutil.copy2(original / ("api-" + role), actors / ("api-" + role))
                if role != "stock":
                    for ext in (".c", ".o"):
                        shutil.copy2(original / (role + ext), actors / (role + ext))
            shutil.copy2(args.original_m5_cache / "vive-flac-encode/stock/ffmpeg", actors / "stock-ffmpeg")
            provider = "original retained M5 clients"
            historical = roles["stereo_intervals"] / "ports/ffmpeg/results/flac-encode/planner.json"
            compiler = json.loads(historical.read_text())["compiler"]
        else:
            build(args, root, actors, roles)
            provider = "original public source build"
            compiler = subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]
        receipt = {"provider": provider, "ffmpeg_revision": FFMPEG, "original_revision": ORIGINAL,
                   "selected_revision": SELECTED, "left_patch": "ports/ffmpeg/results/flac-encode/left-bound.patch",
                   "compiler": compiler,
                   "roles": {role: {"client_bytes": (actors / ("api-" + role)).stat().st_size} for role in ROLES}}
        (actors / "products.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
