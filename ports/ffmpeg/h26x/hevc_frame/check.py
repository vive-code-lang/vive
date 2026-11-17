"""Check HEVC picture admission, failure effects, film grain and frame metadata against FFmpeg 8.1.1."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
STREAMS = ("hevc/alpha.mp4", "hevc/multiview.mov", "hevc/extradata-reload-multi-stsd.mov",
           "hevc/paramchange_yuv420p_yuv420p10.hevc", "hevc/paired_fields.hevc",
           "hevc/hdr_vivid_h265_sample.hevc", "hevc/dv84.mov", "hevc-conformance/RAP_A_docomo_4.bit")


def fault_cases(stock, checked, cc):
    source = stock / "src"
    decoder = (source / "libavcodec/hevc/hevcdec.c").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        first = decoder.index("static int hevc_frame_start(")
        last = decoder.index("static int verify_md5(", first)
        (folder / "stock_start.inc").write_text(decoder[first:last])
        exe = folder / "picture-start"
        subprocess.run([cc, "-O2", "-std=c17", "-I", folder, "-I", HERE, "-I", stock,
                        "-I", source, HERE / "tests/start_faults.c", checked.parent / "link/libvive_hevc_frame.a",
                        "-o", exe], check=True)
        subprocess.run([exe], check=True)


def grain_sample(stream):
    # HEVC prefix SEI type 19. One full-range luma intensity interval uses
    # model 0, scale 64, horizontal and vertical cutoffs 8, and persists.
    message = bytes.fromhex("000001 4e01 130a 00a00200ff0100100860 80")
    first_slice = next(m.start() for m in re.finditer(rb"\x00\x00(?:\x00)?\x01", stream)
                       if ((stream[m.end()] >> 1) & 63) < 32)
    return stream[:first_slice] + message + stream[first_slice:]


def grain(build, stream, export):
    flags = ["-export_side_data", "+film_grain"] if export else []
    return subprocess.check_output([build / "ffmpeg", "-v", "error", "-threads", "1", *flags,
                                    "-f", "hevc", "-i", "pipe:0", "-frames:v", "3",
                                    "-f", "rawvideo", "pipe:1"], input=stream)


def probe(build, source, *, data=None, flags=()):
    interval = ["-read_intervals", "%+#3"] if data is not None else []
    output = subprocess.check_output([build / "ffprobe", "-v", "error", *flags, "-select_streams", "v:0",
                                      "-show_frames", *interval, "-of", "json", source], input=data)
    return json.loads(output)["frames"]


def check(stock, checked, samples, cc):
    fault_cases(stock, checked, cc)
    for entry in STREAMS:
        path = samples / entry
        expected = probe(stock, path)
        if not expected or expected != probe(checked, path):
            raise RuntimeError(f"frame metadata mismatch for {entry}")
    original = (samples / "hevc-conformance/CONFWIN_A_Sony_1.bit").read_bytes()
    with_grain = grain_sample(original)
    pixels = grain(stock, original, False)
    applied = grain(stock, with_grain, False)
    if pixels == applied or grain(stock, with_grain, True) != pixels:
        raise RuntimeError("stock did not distinguish synthesized and exported H.274 film grain")
    if grain(checked, with_grain, False) != applied or grain(checked, with_grain, True) != pixels:
        raise RuntimeError("checked H.274 output differs from stock")
    flags = ("-export_side_data", "+film_grain", "-f", "hevc")
    metadata = probe(stock, "pipe:0", data=with_grain, flags=flags)
    if not any("grain" in info["side_data_type"].lower() for frame in metadata
               for info in frame.get("side_data_list", [])):
        raise RuntimeError("stock did not publish film grain parameters")
    if probe(checked, "pipe:0", data=with_grain, flags=flags) != metadata:
        raise RuntimeError("exported film grain metadata differs")
    changed = sum(a != b for a, b in zip(pixels, applied))
    print(f"{len(STREAMS)} frame metadata comparisons and H.274 apply/export matched ({changed} sample bytes changed)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("samples", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
