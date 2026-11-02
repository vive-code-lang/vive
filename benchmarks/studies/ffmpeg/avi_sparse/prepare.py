"""Prepare the registered FFmpeg sparse writer, standalone AVI command and combined public command."""
import argparse
import fcntl
import importlib.util
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.build import build_compiler
from benchmarks.studies.ffmpeg.format_footprints.prepare import archive_for, extract

SOURCE = "6026dac2b19fe0fdc0f434d86907b5203c670a94"
STANDALONE_CORE = "07ba3363cd5da14675a82a273c0977d19c17fa09"
PUBLIC = "390be08dcfbfaff0109f0c05039d974d006053a9"
PUBLIC_CORE = "fc5d5d5307b5efda65744ae73528238c06740a34"
PUBLIC_HOOKS = "babc3a51a4e6151085c54ae27523cb03b9d30867"
RECORD = "29203fb2a41c28d49b8166a80324b22363a9a0ba"
PORT = "ports/ffmpeg/"
CORE_FILES = ["core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/lakefile.toml",
              "core/lake-manifest.json", "core/lean-toolchain", "core/std", "core/runtime"]
STOCK_CONFIG = ["--disable-autodetect", "--disable-doc", "--disable-debug", "--disable-ffplay",
                "--cc=cc", "--enable-version3", "--enable-zlib"]


def stage(repo, cache):
    cache.mkdir(parents=True, exist_ok=True)
    marker = cache / "sources.ready"
    if not marker.exists():
        public, standalone, issuer = cache / "public", cache / "standalone", cache / "public-issuer"
        public.mkdir(exist_ok=True)
        standalone.mkdir(exist_ok=True)
        issuer.mkdir(exist_ok=True)
        # The integrated command's base is public. Its central build script and
        # dispatcher, including the selected AVI hooks, also reached public Git.
        extract(repo, PUBLIC, ["core/runtime", "core/std", PORT.rstrip("/")], public)
        extract(repo, PUBLIC_HOOKS, [PORT + "build.py", PORT + "main.c"], public)
        extract(repo, STANDALONE_CORE, CORE_FILES, standalone)
        extract(repo, SOURCE, [PORT.rstrip("/")], standalone)
        extract(repo, RECORD, [PORT + "avi/check.py", PORT + "avi/stock_oracle.c"], standalone)
        extract(repo, PUBLIC_CORE, CORE_FILES, issuer)
        marker.write_text("\n".join((PUBLIC, PUBLIC_HOOKS, PUBLIC_CORE, STANDALONE_CORE, SOURCE, RECORD)) + "\n")
    return cache


def operator(source):
    path = source / "standalone/ports/ffmpeg/avi/check.py"
    spec = importlib.util.spec_from_file_location("historical_avi_check", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def stock_sdk(args, cache):
    if args.stock_build:
        return args.stock_build.resolve()
    build = cache / "stock"
    if (build / "ffprobe").is_file():
        return build
    upstream = cache / "ffmpeg-source"
    upstream.mkdir(exist_ok=True)
    if not (upstream / "configure").is_file():
        subprocess.run(["tar", "-xf", archive_for(args), "--strip-components=1", "-C", upstream], check=True)
    build.mkdir(exist_ok=True)
    subprocess.run([upstream / "configure", *STOCK_CONFIG], cwd=build, check=True)
    subprocess.run(["make", "-j", str(args.jobs), "ffmpeg", "ffprobe"], cwd=build, check=True)
    return build


def products(args):
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        source = stage(args.repo, cache / "source")
        check = operator(source)
        if args.original_cache:
            original = args.original_cache.resolve()
            return check, {"stock": original / "vive-media-img2dec-close-builtin/stock",
                           "standalone": original / "avi-port/final/vive-avi",
                           "public": original / "root-app-390be08d/standalone/vive-ffmpeg",
                           "oracle": original / "avi-port/root-public/stock-avi-oracle"}
        stock = stock_sdk(args, cache)
        output = cache / "products"
        output.mkdir(exist_ok=True)
        paths = {"stock": stock, "standalone": output / "standalone/vive-avi",
                 "public": output / "public/vive-ffmpeg", "oracle": output / "stock-avi-oracle"}
        if args.stock_oracle:
            paths["oracle"] = args.stock_oracle.resolve()
            if not paths["oracle"].is_file():
                raise FileNotFoundError(paths["oracle"])
        for role, path in (("standalone", paths["standalone"]), ("public", paths["public"])):
            if path.is_file():
                continue
            compiler_source = "public-issuer" if role == "public" else role
            core = getattr(args, role + "_issuer") or source / compiler_source / "core"
            native = build_compiler(core.resolve(), args.lake)
            port = source / role / PORT
            target = port / ("avi/build.py" if role == "standalone" else "build.py")
            argv = [sys.executable, "-I", "-S", "-B", target, "--out", path.parent, "--native-c", native]
            if role == "standalone":
                argv.extend(["--runtime", core / "runtime"])
            subprocess.run(argv, check=True, env=os.environ | {"CC": args.cc})
        if not paths["oracle"].is_file():
            check.compile_oracle(stock, output)
        return check, paths


def options(parser):
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/avi-sparse")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--stock-build", type=Path, help="the configured stock FFmpeg n8.1.1 build and static libraries")
    parser.add_argument("--stock-oracle", type=Path, help="existing registered sparse AVIO client for a retained stock SDK")
    parser.add_argument("--archive", type=Path, help="the pinned FFmpeg source tarball")
    parser.add_argument("--original-cache", type=Path, help="historical FFmpeg cache with the original M5 programs")
    parser.add_argument("--standalone-issuer", type=Path)
    parser.add_argument("--public-issuer", type=Path)
    parser.add_argument("--lake", default=os.environ.get("VIVE_BENCH_LAKE", "lake"))
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--jobs", type=int, default=4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    print(stage(args.repo, args.cache.resolve() / "source") if args.stage_only else products(args)[1])
