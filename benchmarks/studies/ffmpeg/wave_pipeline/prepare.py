#!/usr/bin/env python3
"""Build the original standalone WAVE command and its full FFmpeg control."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
from prepare import stage_snapshot

CONFIGURE = ["--disable-autodetect", "--disable-doc", "--disable-debug", "--cc=clang",
             "--enable-version3", "--enable-zlib", "--enable-sdl2", "--enable-ffplay",
             "--enable-filter=ashowinfo"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--native-c", type=Path, help="reuse the original 4081eca7f issuer")
    parser.add_argument("--stock", type=Path, help="reuse a complete matching FFmpeg 8.1.1 executable")
    parser.add_argument("--ffmpeg-source", type=Path, help="upstream n8.1.1 source at 239f2c733")
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    cache = args.cache.resolve()
    sources = {}
    for role in ("provider", "issuer"):
        pin = json.loads((HERE / (role + ".json")).read_text())
        sources[role] = stage_snapshot(args.repo, cache / "sources", role, pin["base"], pin,
                                       HERE / (role + ".patch"), with_ffmpeg=role == "provider")
    if args.sources_only:
        return
    if not args.stock and not args.ffmpeg_source:
        parser.error("provide the full stock executable or upstream FFmpeg source")
    core = sources["issuer"] / "core"
    native = args.native_c.resolve() if args.native_c else core / ".lake/build/bin/nativeC"
    started = time.monotonic_ns()
    if not args.native_c:
        subprocess.run(["lake", "build", "nativeC"], cwd=core, check=True)
    issuer_ns = time.monotonic_ns() - started if not args.native_c else None
    app = cache / "product"
    started = time.monotonic_ns()
    subprocess.run([sys.executable, sources["provider"] / "ports/ffmpeg/build.py", "--native-c", native,
                    "--cc", "clang", "--out", app], check=True)
    app_ns = time.monotonic_ns() - started
    stock_dir = cache / "stock"
    stock_dir.mkdir(exist_ok=True)
    stock = stock_dir / "ffmpeg"
    stock_ns = None
    if args.stock:
        if stock.resolve() != args.stock.resolve():
            stock.symlink_to(args.stock.resolve())
    else:
        started = time.monotonic_ns()
        subprocess.run([args.ffmpeg_source.resolve() / "configure", *CONFIGURE], cwd=stock_dir, check=True)
        subprocess.run(["make", "-j", str(args.jobs), "ffmpeg"], cwd=stock_dir, check=True)
        stock_ns = time.monotonic_ns() - started
    version = subprocess.check_output([stock, "-version"], text=True).splitlines()[:3]
    receipt = {"provider": (sources["provider"] / "revision").read_text().strip(),
               "issuer": (sources["issuer"] / "revision").read_text().strip(),
               "stock_version": version, "issuer_build_wall_ns": issuer_ns, "provider_build_wall_ns": app_ns,
               "stock_build_wall_ns": stock_ns, "program_bytes": {"stock": stock.stat().st_size,
               "vive": (app / "vive-ffmpeg").stat().st_size}}
    (cache / "build.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
