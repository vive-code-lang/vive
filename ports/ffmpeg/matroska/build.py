"""Build the standalone packet probe from checked Core and the C standard library."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"
EXPORTS = ("mkv_open", "mkv_select", "mkv_track", "mkv_packet", "mkv_laces", "mkv_m4v_copy", "mkv_data_copy",
           "mkv_head_need", "mkv_open_prefix", "mkv_block", "mkv_pick", "mkv_stream_plan",
           "mkv_stream_time", "mkv_stream_end", "mkv_m4v_views", "mkv_data_views",
           "mkv_track_delay", "mkv_track_timing", "opus_packet", "mkv_laced_frames", "mkv_packet_detail", "mkv_block_detail", "mkv_lace_trim")


def build(out, native_c, runtime, sanitize=False):
    out.mkdir(parents=True, exist_ok=True)
    pairs = [arg for name in EXPORTS for arg in (name, "vive_" + name)]
    generated = []
    with tempfile.TemporaryDirectory(dir=out) as staging:
        subprocess.run([native_c, "export-many", HERE / "stream.vive", staging, *pairs], check=True)
        for name in EXPORTS:
            path = out / (name + ".c")
            (Path(staging) / ("vive_" + name + ".c")).replace(path)
            generated.append(path)
    exe = out / "mkv-probe"
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             "-fno-omit-frame-pointer"] if sanitize else []
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", *flags, "-I", runtime,
                    "-DVIVE_MKV_REFUSAL_TEST", HERE / "probe.c", HERE / "reader.c", HERE / "stream_reader.c", *generated, "-o", exe], check=True)
    return exe


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    print(build(a.out, a.native_c, a.runtime, a.sanitize))
