#!/usr/bin/env python3
"""Rebuild the original WavPack DSD port, resident receiver and vendor-coded media."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
from prepare import stage_snapshot


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, required=True)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--archive", type=Path, help="FFmpeg n8.1.1 source archive")
    p.add_argument("--vendor-archive", type=Path, help="original WavPack 5.9.0 upstream source tar.xz")
    p.add_argument("--vendor-bin", type=Path, help="existing WavPack 5.9.0 wavpack/wvunpack directory")
    p.add_argument("--dsd-wv", type=Path, help="upstream FATE wavpack/lossless/dsd.wv")
    p.add_argument("--sources-only", action="store_true")
    p.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    p.add_argument("-j", "--jobs", type=int, default=4)
    args = p.parse_args()
    cache = args.cache.resolve()
    inventory = json.loads((HERE/"ports/dsd-inventory.json").read_text())
    sources = {name: stage_snapshot(args.repo,cache/"sources",name,inventory['base'],snapshot,HERE/"ports"/(name+".patch"))
               for name,snapshot in inventory['profiles'].items()}
    issuer = json.loads((HERE/"ports/issuer-dsd.json").read_text())
    core = stage_snapshot(args.repo,cache/"sources","issuer-dsd",issuer['base'],issuer,HERE/"ports/issuer-dsd.patch",with_ffmpeg=False)/"core"
    if args.sources_only: return
    if not args.archive or not (args.vendor_archive or args.vendor_bin):
        p.error("building requires --archive and either --vendor-archive or --vendor-bin")
    if not (core/".lake/build/bin/nativeC").exists(): subprocess.run(["lake","build","nativeC"],cwd=core,check=True)
    root = cache/"dsd"
    products = root/"products"
    products.mkdir(parents=True,exist_ok=True)
    receipts = []
    for role,profile,arm in [("stock","dsd-selected","stock"),("envelope","dsd-envelope","vive"),("dsd","dsd-selected","vive")]:
        out = root/"build"/profile
        out.mkdir(parents=True,exist_ok=True)
        cmd=[sys.executable,sources[profile]/"ports/ffmpeg/wavpack/decoder/build.py", arm,"--out",out,
             "--archive",args.archive.resolve(),"--core",core,"--cc",args.cc,"-j",str(args.jobs)]
        start=time.monotonic_ns()
        with (out/(arm+".log")).open("w") as log: subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT,check=True)
        receipts.append({"role":role,"port":inventory['profiles'][profile]['revision'],"issuer":issuer['revision'] if arm=='vive' else None,
                         "build_wall_ns":time.monotonic_ns()-start,"ffmpeg_bytes":(out/arm/"ffmpeg").stat().st_size})
        if not (products/role).exists(): (products/role).symlink_to(out/arm,target_is_directory=True)
    (products/"build.json").write_text(json.dumps(receipts,indent=2)+"\n")
    vendor = args.vendor_bin.resolve() if args.vendor_bin else root/"vendor/bin"
    if not args.vendor_bin and not (vendor/"wvunpack").is_file():
        build = root/"vendor-build"
        build.mkdir(parents=True,exist_ok=True)
        subprocess.run(["tar","-xf",args.vendor_archive.resolve(),"-C",build],check=True)
        source = build/"wavpack-5.9.0"
        subprocess.run([source/"configure","--disable-shared","--enable-static","--prefix="+str(vendor.parent)],cwd=source,check=True)
        subprocess.run(["make","-j"+str(args.jobs),"install"],cwd=source,check=True)
    media = root/"media"
    media.mkdir(exist_ok=True)
    fate = args.dsd_wv.resolve() if args.dsd_wv else cache/"wavpack/media/wavpack/lossless/dsd.wv"
    subprocess.run([sys.executable,sources['dsd-receiver']/"ports/ffmpeg/wavpack/decoder/bench_inputs.py","--work",media,
                    "--original",fate,"--wavpack",vendor/"wavpack","--wvunpack",vendor/"wvunpack","--report",media/"inputs.json"],check=True)


if __name__ == "__main__": main()
