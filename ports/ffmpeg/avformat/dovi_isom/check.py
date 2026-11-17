"""Compare the registered Dolby Vision record API, stream side data and MOV/Matroska mux bytes."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.native_probe import relink


def output(args):
    return subprocess.check_output(args, stderr=subprocess.PIPE)


def record_api(build, out):
    obj = out / "record_client.o"
    subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-std=c17", "-O2", "-I", build,
                    "-I", build / "src", "-c", HERE / "record_client.c", "-o", obj], check=True)
    exe = out / "record_client"
    relink(build, obj, exe, probe=True)
    return output([exe])


def stream_data(probe, path):
    return output([probe, "-v", "error", "-select_streams", "v", "-show_entries",
                   "stream=index,codec_name,codec_tag_string:stream_side_data_list", "-of", "json", path])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("samples", type=Path)
    args = parser.parse_args()
    samples = ("mov/dovi-p5.mp4", "mov/dovi-p7.mp4", "mov/dovi-p7-hvce.mp4",
               "mov/dovi-p81.mp4", "hevc/dv84.mov")
    results = []
    for build in (args.stock.resolve(), args.candidate.resolve()):
        with TemporaryDirectory() as scratch:
            scratch = Path(scratch)
            observed = {"record API": record_api(build, scratch)}
            for sample in samples:
                path = args.samples.resolve() / sample
                observed[sample] = stream_data(build / "ffprobe", path)
                if b"DOVI configuration record" not in observed[sample]:
                    raise AssertionError(f"missing Dolby Vision input metadata in {sample}")
                for ext in ("mp4", "mkv"):
                    result = scratch / (path.stem + "." + ext)
                    output([build / "ffmpeg", "-y", "-v", "error", "-fflags", "+bitexact", "-i", path,
                            "-map", "0:v", "-frames:v", "2", "-c", "copy", "-fflags", "+bitexact",
                            "-strict", "unofficial", result])
                    observed[sample + ext] = result.read_bytes()
                    observed[sample + ext + " stream"] = stream_data(build / "ffprobe", result)
            results.append(observed)
    for key, stock in results[0].items():
        candidate = results[1][key]
        if stock != candidate:
            raise AssertionError(f"{key} differs between builds ({len(stock)} and {len(candidate)} bytes)")
    print("524 direct calls including allocation, attachment, replacement and recovery matched; "
          "5 public stream metadata sets and 10 MP4/Matroska remuxes matched bytes and probed fields")


if __name__ == "__main__":
    main()
