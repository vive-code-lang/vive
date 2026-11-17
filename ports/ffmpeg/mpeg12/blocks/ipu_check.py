"""Compare the registered PS2 IPU demuxer, parser and decoder on independent bitstreams."""
import argparse
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def picture(w, h, flags, t):
    bits = f"{flags:08b}"
    for mb in range(((w + 15) // 16) * ((h + 15) // 16)):
        quant = (mb + t) % 3 == 1
        if mb:
            bits += "1"
        bits += "01" if quant else "1"
        if flags & 4:
            bits += str((mb + t) % 2)
        if quant:
            bits += f"{1 + (mb * 13 + t) % 31:05b}"
        alt = flags & 32 and not flags & 128
        for n in range(6):
            # One signed DC difference and periodic nonzero AC. These
            # distinguish the luma/chroma books, scan orders and matrix modes.
            bits += ("00" if n < 4 else "01") + str((t + mb + n) % 2)
            if (mb + n + t) % 3 == 0:
                bits += ("10" if alt else "11") + str((n + t) % 2)
            bits += "0110" if alt else "10"
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, "big") + b"\0\0\1\xb0"


def clip(w, h, frames):
    data = b"".join(frames)
    return b"ipum" + struct.pack("<IHHI", len(data), w, h, len(frames)) + data


def run(build, path, probe=False):
    program = build / ("ffprobe" if probe else "ffmpeg")
    args = (["-v", "error", "-show_packets", "-show_frames", "-show_streams", "-of", "json", path]
            if probe else ["-v", "error", "-threads", "1", "-xerror", "-err_detect", "explode",
                           "-i", path, "-map", "0:v:0", "-f", "framemd5", "-"])
    proc = subprocess.run([program, *args], capture_output=True)
    return proc.returncode, proc.stdout, re.sub(rb"0x[0-9a-f]+", b"<addr>", proc.stderr)


def check(stock, candidate):
    frames = rejected = 0
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "clip.ipu"
        for k, (w, h) in enumerate(((16, 16), (32, 48), (47, 25), (64, 32))):
            flags = (0, 1, 2, 3, 0x34, 0x42, 0x65, 0x77, 0x80, 0x95, 0xa6, 0xf7)
            valid = [picture(w, h, v, i) for i, v in enumerate(flags)]
            path.write_bytes(clip(w, h, valid))
            for probe in (False, True):
                a, b = run(stock, path, probe), run(candidate, path, probe)
                if a != b or a[0]:
                    raise SystemExit(f"{w}x{h} probe={probe}: {a[0]} {a[2]} vs {b[0]} {b[2]}")
                if not probe:
                    n = sum(l[:1].isdigit() for l in a[1].splitlines())
                    if n != len(valid):
                        raise SystemExit(f"{w}x{h}: decoded {n} of {len(valid)} pictures")
                    frames += n
            src = valid[3*k]
            bad = (src[:1] + src[-4:], src[:-4] + b"\0"*3 + src[-4:], src[:1] + b"\0" + src[2:],
                   src[:max(2, len(src)//2)] + src[-4:])
            for i, damaged in enumerate(bad):
                path.write_bytes(clip(w, h, [damaged]))
                a, b = run(stock, path), run(candidate, path)
                if a != b:
                    raise SystemExit(f"{w}x{h} damage {i}: {a[0]} {a[2]} vs {b[0]} {b[2]}")
                rejected += bool(a[0])
    if not rejected:
        raise SystemExit("damaged inputs did not reach an error")
    print(f"{frames} IPU pictures, 16 damaged streams, {rejected} rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
