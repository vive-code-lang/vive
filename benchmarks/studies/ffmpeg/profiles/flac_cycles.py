#!/usr/bin/env python3
"""Reissue the original Darwin ri_cycles observer around registered FLAC frame encoding."""
import argparse
import gzip
import importlib.util
import io
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = "f32bd666d"
ISSUED_FRAME = "c9dd996663799e97a09eec5ce938ba0c182aa668"
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def historical_client(stage):
    upstream = stage / "ports/ffmpeg/upstream"
    if not (stage / "ports/ffmpeg/reference.py").is_file():
        archive = subprocess.check_output(["git", "-C", ROOT, "archive", SOURCE,
                                           "ports/ffmpeg", "core/runtime"])
        with tarfile.open(fileobj=io.BytesIO(archive)) as files:
            files.extractall(stage, filter="data")
    sys.path.insert(0, str(upstream))
    spec = importlib.util.spec_from_file_location("original_flac_profile", upstream / "flac_encode_check.py")
    client = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(client)
    return client


def primary_cache():
    common = subprocess.check_output(["git", "-C", ROOT, "rev-parse", "--path-format=absolute",
                                      "--git-common-dir"], text=True).strip()
    return Path(common).parent / ".research-cache/ffmpeg"


def prepare(products, stage, client, args):
    profiles = products / "profile"
    if (profiles / "api-stock").is_file() and (profiles / "api-vive").is_file():
        return
    products.mkdir(parents=True, exist_ok=True)
    upstream = stage / "ports/ffmpeg/upstream"
    archive = args.ffmpeg_archive or primary_cache() / "n8.1.1.tar.gz"
    if not archive.is_file():
        archive = products / "ffmpeg-8.1.1.tar.gz"
        if not archive.exists():
            urllib.request.urlretrieve(f"https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{FFMPEG}", archive)
    source = products / "flac_encode_frame.c"
    source.write_bytes(gzip.decompress((HERE / "original/flac_encode_frame.c.gz").read_bytes()))
    obj = products / "flac_encode_frame.o"
    library = products / "original-flac-frame.a"
    subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-I", stage / "core/runtime",
                    "-include", upstream / "flac_encode_vive.h", "-c", source, "-o", obj], check=True)
    subprocess.run(["ar", "rcs", library, obj], check=True)
    subprocess.run([sys.executable, upstream / "flac_encode_build.py", "--out", products,
                    "--archive", archive, "--library", library, "--cc", args.cc, "--jobs", str(args.jobs)], check=True)
    profiles.mkdir(exist_ok=True)
    client.clients(products, profiles, args.cc)


def check_frames(client, products, scratch, programs):
    rows = []
    decoder = products / "stock/ffmpeg"
    for channels, block in client.CASES:
        pcm = client.profile_input(channels, 8 * block, "texture")
        raw = scratch / f"input-{channels}-{block}.raw"
        raw.write_bytes(pcm)
        for arm, encoder in programs.items():
            target = scratch / f"{arm}-{channels}-{block}.flac"
            packet = client.packet_api(encoder, raw, channels, 44100, block, 1, target)
            elapsed, cycles, packets, samples, payload, digest = map(int, client.succeeded(packet).split())
            decoded = subprocess.check_output([decoder, "-v", "error", "-xerror", "-f", "flac", "-i", target,
                                               "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"])
            if decoded != pcm or packets != 8 or samples != 8 * block:
                raise ValueError(f"Decoded FLAC differs for {arm}/{channels}/{block}")
            rows.append({"arm": arm, "channels": channels, "frame_samples": block,
                         "decoded_bytes": len(decoded), "payload_bytes": payload, "sampled_crc": digest})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--products", type=Path, default=os.environ.get("VIVE_FLAC_CYCLE_PRODUCTS"))
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "vive-bench/flac-cycles")
    parser.add_argument("--ffmpeg-archive", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--full", action="store_true", help="use the original 12 pairs and 131,072 samples per channel")
    parser.add_argument("--check", action="store_true", help="verify the four complete PCM shapes on both encoders")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if platform.system() != "Darwin":
        parser.error("This observer requires Darwin proc_pid_rusage RUSAGE_INFO_V4")
    cache = args.cache.resolve()
    stage = cache / "source"
    client = historical_client(stage)
    saved = primary_cache() / "vive-flac-encode"
    products = (args.products or (saved if (saved / "profile/api-vive").is_file() else cache / "products")).resolve()
    prepare(products, stage, client, args)
    if args.prepare_only:
        print(products)
        return
    programs = {arm: products / "profile" / f"api-{arm}" for arm in ("stock", "vive")}
    with tempfile.TemporaryDirectory(prefix="vive-flac-cycles-") as temp:
        scratch = Path(temp)
        checks = check_frames(client, products, scratch, programs)
        results = {} if args.check else client.profile(programs, scratch, 12 if args.full else 3,
                                                       131072 if args.full else 32768)
    for row in results.get("observations", []):
        if any(value is None or value <= 0 for value in row["cpu_cycles"].values()):
            raise ValueError("Darwin did not provide CPU cycles for both registered FLAC encoders")
    report = {"source": SOURCE, "issued_frame": ISSUED_FRAME, "ffmpeg": FFMPEG,
              "machine": platform.machine(), "system": platform.system(),
              "cpu": subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip(),
              "mode": "check" if args.check else "original" if args.full else "bounded",
              "executables": {arm: {"api_bytes": path.stat().st_size,
                                     "ffmpeg_bytes": (products / arm / "ffmpeg").stat().st_size}
                              for arm, path in programs.items()}, "checks": checks, "profile": results}
    data = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
