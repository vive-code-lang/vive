"""Compare native and Surface VVC resampling to the independent VVdeC decoder."""
import argparse
from functools import partial
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.vvc_resampling.geometry_check import check_geometry
from upstream.avcodec_client import compile_client


def texture(yuv, width, height, subsampling):
    sx, sy = subsampling
    frame = b"".join(bytes(16 + (x // 7 * 13 + y * 5 + plane * 33) % 224
                           for y in range(height >> (sy if plane else 0))
                           for x in range(width >> (sx if plane else 0)))
                     for plane in range(3))
    yuv.write_bytes(frame * 2)


def wide_seed(encoder, work, width=4608, max_width=None):
    height = 64
    yuv, bitstream = work / f"input-{width}.yuv", work / f"seed-{width}.bit"
    texture(yuv, width, height, (1, 1))
    settings = f"RPR=2 MaxPicSize={max_width}x{height}" if max_width else "RPR=1"
    refresh = ["--refreshtype", "idr_no_radl"] if max_width else []
    subprocess.run([encoder, "-i", yuv, "-s", f"{width}x{height}", "--frames", "2", "--preset", "faster",
                    "-q", "29", *refresh, "--additional", settings + " TMVPMode=0 SbTMVP=0", "-o", bitstream],
                   stdout=subprocess.DEVNULL, check=True)
    return bitstream


def chroma_seed(encoder, config, work, chroma):
    yuv, stream = work / f"input-{chroma}.yuv", work / f"seed-{chroma}.bit"
    texture(yuv, 128, 64, (int(chroma == 422), 0))
    subprocess.run([encoder, "-c", config, "-i", yuv, "-b", stream, "-o", os.devnull, "-wdt", "128",
                    "-hgt", "64", "-fr", "30", "-f", "2", f"--InputChromaFormat={chroma}",
                    f"--ChromaFormatIDC={chroma}", "--InputBitDepth=8", "--InternalBitDepth=10",
                    "--QP=29", "--RPR=1", "--TMVPMode=0", "--SbTMVP=0", "--PLT=0", "--Level=4"],
                   cwd=work, stdout=subprocess.DEVNULL, check=True)
    return stream


def windows(tool, source, dest, offsets, alternate=False):
    args = [v for idx, fields in offsets.items() for v in (idx, *fields)]
    with dest.open("wb") as out:
        subprocess.run([tool, "alternate" if alternate else "original", source, *map(str, args)],
                       stdout=out, check=True)
    return dest


def decode(ffmpeg, stream, mux, threads=None):
    options = ["-threads", str(threads)] if threads is not None else []
    return subprocess.run([ffmpeg, "-nostdin", "-v", "error", "-xerror", *options, "-f", "vvc", "-i", stream,
                           "-map", "0:v:0", "-noautoscale", "-fps_mode", "passthrough",
                           "-c:v", "rawvideo", "-f", mux, "pipe:1"], capture_output=True)


def stock_frames(ffmpeg, stream, pixels):
    run = decode(ffmpeg, stream, "framecrc")
    matches = []
    offset = 0
    for row in run.stdout.splitlines():
        if row[:1].isdigit():
            fields = row.split(b",")
            end = offset + int(fields[4])
            matches.append(end <= len(pixels) and zlib.adler32(pixels[offset:end], 0) == int(fields[5], 0))
            offset = end
    return run.returncode, matches, offset


def compare(stream, frames, original_matches, *, stock, native, checked, vvdec, vtm, work, workers=(None,)):
    raw = work / (stream.stem + ".vvdec.yuv")
    subprocess.run([vvdec, "--simd", "0", "-v", "1", "-b", stream, "-o", raw], check=True)
    model = work / (stream.stem + ".vtm.yuv")
    subprocess.run([vtm, "-b", stream, "-o", model, "--SEIDecodedPictureHash=0"],
                   stdout=subprocess.DEVNULL, check=True)
    pixels = raw.read_bytes()
    if not pixels or model.read_bytes() != pixels:
        raise ValueError(f"{stream.name}: VTM and VVdeC differ or returned no frames")
    for build in (native, checked):
        for threads in workers:
            run = decode(build / "ffmpeg", stream, "rawvideo", threads)
            run.check_returncode()
            if run.stdout != pixels:
                first = next((i for i, pair in enumerate(zip(pixels, run.stdout)) if pair[0] != pair[1]),
                             min(len(pixels), len(run.stdout)))
                raise ValueError(f"{stream.name}: {build} with {threads} threads differs from VVdeC at byte {first}")
    rc, matches, size = stock_frames(stock / "ffmpeg", stream, pixels)
    stock_ok = rc == 0 and len(matches) == frames and size == len(pixels) and all(matches)
    if stock_ok != original_matches:
        raise ValueError(f"{stream.name}: stock exit {rc}, matching frames {matches}")
    print(f"{stream.name}: {len(pixels):,} decoded bytes match VTM and VVdeC; stock FFmpeg exit {rc}, "
          f"{sum(matches)}/{frames} reference frames matched")
    return pixels


def run(stock, native, checked, link, samples, vvdec, vvenc, vtm, cc, *, workers=(None,)):
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        check_geometry(link, work, cc)
        tool = compile_client(native, HERE / "window_stream.c", work / "choose-window", cc=cc)
        official = samples / "vvc-conformance/RPR_A_4.bit"
        encoder = next((vtm / "bin").rglob("EncoderApp"))
        config = vtm / "cfg/encoder_lowdelay_P_vtm.cfg"
        test = partial(compare, stock=stock, native=native, checked=checked, vvdec=vvdec,
                       vtm=encoder.with_name("DecoderApp"), work=work, workers=workers)
        wide = wide_seed(vvenc, work)
        phases = windows(tool, official, work / "shifted-rpr.bit", {3: (-3, 3, 5, -5)})
        base = test(official, 4, True)
        shifted = test(phases, 4, False)
        if base == shifted:
            raise ValueError("RPR sample did not exercise the changed phase")
        before = test(wide, 2, True)
        for name, left in (("luma-width", -16380), ("pps-width", -32760)):
            stream = windows(tool, wide, work / (name + ".bit"),
                             {0: (left, 0, 0, 0), 1: (left - 20, 20, 0, 0)}, alternate=True)
            after = test(stream, 2, False)
            # The two source pictures contain the same spatial texture. One is inter coded.
            # A real change to its predicted samples must leave its intra reference intact.
            plane_size = 4608 * 64 * 2
            frame_size = plane_size * 3 // 2
            frames_equal = []
            for start in (0, frame_size):
                end = start
                planes = []
                for length in (plane_size, plane_size // 4, plane_size // 4):
                    planes.append(before[end:end+length] == after[end:end+length])
                    end += length
                frames_equal.append(planes)
            if sorted(frames_equal) != [[False] * 3, [True] * 3]:
                raise ValueError(f"{name}: expected exactly one changed Y, Cb and Cr picture")
        for chroma in (422, 444):
            source = chroma_seed(encoder, config, work, chroma)
            stream = windows(tool, source, work / f"rpr-{chroma}.bit", {1: (-2, 2, 3, -3)}, alternate=True)
            test(stream, 2, False)
        source = wide_seed(vvenc, work, 8192, 12288)
        stream = windows(tool, source, work / "rpr-8192.bit", {0: (0, -2048, 0, 0)}, alternate=True)
        test(stream, 2, False)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "native", "checked", "link", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--vvdec", default="vvdecapp")
    p.add_argument("--vvenc", default="vvencapp")
    p.add_argument("--vtm", type=Path, required=True, help="built VTM source tree")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = p.parse_args()
    stock, native, checked, link, samples = (getattr(args, n).resolve()
                                             for n in ("stock", "native", "checked", "link", "samples"))
    run(stock, native, checked, link, samples, args.vvdec, args.vvenc, args.vtm.resolve(), args.cc)

if __name__ == "__main__":
    main()
