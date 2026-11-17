"""Exercise fixed IDCT calls through DV and MPEG encoding, decoding and real WMV streams."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def samples(width, height, count, field_rows):
    data = bytearray()
    for t in range(count):
        for plane in range(3):
            w = width if plane == 0 else width // (4 if field_rows else 2)
            h = height if plane == 0 or field_rows else height // 2
            for y in range(h):
                for x in range(w):
                    if field_rows:
                        value = 18 + 150 * (y & 1) + ((x*3 + y//2 + 7*t + 13*plane) & 63)
                    else:
                        value = ((x+3*t)*7 ^ (y-t)*11 ^ ((x//4 + y//6 + t) & 1)*117) & 255
                    data.append(value)
    return bytes(data)


def encode(ffmpeg, raw, dv):
    options = (["-pixel_format", "yuv411p", "-video_size", "720x480", "-framerate", "30000/1001"]
               if dv else ["-pixel_format", "yuv420p", "-video_size", "64x48", "-framerate", "25"])
    codec = (["-c:v", "dvvideo", "-flags", "+ildct", "-f", "dv"] if dv else
             ["-c:v", "mpeg2video", "-g", "7", "-bf", "2", "-q:v", "4",
              "-cmp", "4", "-subcmp", "4", "-mbcmp", "4", "-f", "mpeg2video"])
    return subprocess.check_output([ffmpeg, "-nostdin", "-v", "error", "-f", "rawvideo", *options,
                                    "-i", "pipe:0", "-an", "-threads", "1", *codec, "pipe:1"], input=raw)


def decode(binary, fmt, path, pipe):
    cpu = ["-cpuflags", "0"] if fmt == "m4v" else []
    cmd = [binary, "-nostdin", "-v", "warning", *cpu, "-threads", "1", "-f", fmt,
           "-i", "pipe:0" if pipe else path, "-map", "0:v:0", "-an", "-bitexact", "-f", "framecrc", "pipe:1"]
    result = subprocess.run(cmd, input=path.read_bytes() if pipe else None, capture_output=True, check=True)
    return result.stdout, re.sub(rb"(?<= @ )0x[0-9a-fA-F]+", b"<context>", result.stderr)


def check(stock, candidate, corpus=None):
    with TemporaryDirectory(prefix="ffmpeg-direct-idct-") as tmp:
        work = Path(tmp)
        inputs = []
        for dv, width, height, count in ((True, 720, 480, 2), (False, 64, 48, 10)):
            raw = samples(width, height, count, dv)
            original = encode(stock, raw, dv)
            if not original or encode(candidate, raw, dv) != original:
                raise ValueError(f"encoded {'DV' if dv else 'MPEG-2'} packets differ")
            path = work / ("fields.dv" if dv else "quantized.m2v")
            path.write_bytes(original)
            inputs.append(("dv" if dv else "mpegvideo", path))
        pairs = [(fmt, path, pipe) for fmt, path in inputs for pipe in (False, True)]
        if corpus:
            for fmt, name in (("asf", "wmv8/wmv8_x8intra.wmv"), ("vc1test", "vc1/SMM0005.rcv"),
                              ("vc1test", "vc1/SMM0015.rcv"),
                              ("m4v", "mpeg4/mpeg4_sstp_dpcm.m4v")):
                pairs.extend((fmt, corpus / name, pipe) for pipe in (False, True))
                if fmt == "vc1test":
                    # FFmpeg also admits the older WMV3 inverse transform.
                    # Bit 15 of the four-byte sequence header selects fasttx.
                    data = bytearray((corpus / name).read_bytes())
                    data[9] &= 0xfe
                    legacy = work / ("legacy-" + Path(name).name)
                    legacy.write_bytes(data)
                    pairs.extend((fmt, legacy, pipe) for pipe in (False, True))
            for name in ("dvcprohd_1080i50", "dvcprohd_1080p25", "dvcprohd_720p50"):
                path = corpus / "dv" / (name + ".mov")
                pairs.append(("mov", path, False))
                # These references keep their MOV indexes at the end. Extract the
                # elementary DV packets for a genuine nonseekable decode.
                raw = work / (name + ".dv")
                raw.write_bytes(subprocess.check_output([stock, "-nostdin", "-v", "error", "-i", path,
                    "-map", "0:v:0", "-c:v", "copy", "-f", "rawvideo", "pipe:1"]))
                pairs.append(("dv", raw, True))
        def compare(job):
            fmt, path, pipe = job
            reference = decode(stock, fmt, path, pipe)
            observed = decode(candidate, fmt, path, pipe)
            frames = sum(row.startswith(b"0,") for row in reference[0].splitlines())
            if not frames or observed != reference:
                raise ValueError(f"{path.name} ({'pipe' if pipe else 'file'}) differed or produced no frames")
            return frames
        with ThreadPoolExecutor() as pool:
            total = sum(pool.map(compare, pairs))
        print(f"2 encodes and {len(pairs)} file/pipe comparisons matched across {total} decoded frames")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--samples", type=Path)
    args = p.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.samples)
