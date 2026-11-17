"""Compare registered RGB and YUV key filters with the matching stock FFmpeg."""
import argparse
from functools import lru_cache
from pathlib import Path
import struct
import subprocess
import sys

RGB = ("rgba", "bgra", "argb", "abgr", "rgba64", "bgra64")
END = "le" if sys.byteorder == "little" else "be"


def yuv_formats(alpha):
    for sub in ("420", "422", "444"):
        for depth in ((8, 9, 10, 12, 16) if alpha else (8, 9, 10, 12, 14, 16)):
            if alpha and sub == "420" and depth == 12:
                continue
            yield ("yuva" if alpha else "yuv") + sub + "p" + (str(depth) + END if depth != 8 else "")


@lru_cache(maxsize=None)
def frames(fmt, width, height, count=4):
    if fmt.startswith("yuv"):
        sample = fmt.split("p")[1]
        depth = int(sample[:-2]) if sample else 8
        sub = fmt.split("p")[0][-3:]
        alpha = fmt.startswith("yuva")
        chroma_w = (width + 1) // 2 if sub != "444" else width
        chroma_h = (height + 1) // 2 if sub == "420" else height
        planes = [(width, height), (chroma_w, chroma_h), (chroma_w, chroma_h)]
        if alpha:
            planes.append((width, height))
    else:
        depth = 16 if "64" in fmt else 8
        planes = [(width * 4, height)]
    maximum = (1 << depth) - 1
    result = bytearray()
    for t in range(count):
        for p, (w, h) in enumerate(planes):
            for y in range(h):
                for x in range(w):
                    phase = (x + y * 3 + p * 5 + t) % 11
                    value = (0, maximum, maximum // 2, maximum // 2 + 1)[phase] if phase < 4 else (
                        (x * 197 + y * 337 + p * 619 + t * 853) * 1103515245 >> 8) & maximum
                    if depth > 8:
                        result.extend(value.to_bytes(2, sys.byteorder))
                    else:
                        result.append(value)
    return bytes(result)


def command(binary, fmt, graph, width, height, threads, mux, data):
    args = [binary, "-v", "error", "-noauto_conversion_filters", "-filter_threads", str(threads),
            "-f", "rawvideo", "-pixel_format", fmt, "-video_size", f"{width}x{height}",
            "-framerate", "25", "-i", "pipe:0", "-vf", graph, "-c:v", "rawvideo",
            "-threads:v", "1", "-pix_fmt", fmt, "-f", mux, "pipe:1"]
    return subprocess.run(args, input=data, capture_output=True)


def check(stock, selected):
    outputs = records = refusals = 0

    def compare(fmt, graph, width=9, height=5, threads=3, crc=False, refuse=False):
        nonlocal outputs, records, refusals
        data = frames(fmt, width, height)
        pair = [command(exe, fmt, graph, width, height, threads,
                        "framecrc" if crc else "rawvideo", data) for exe in (stock, selected)]
        a, b = pair
        if refuse:
            if not a.returncode or a.returncode != b.returncode:
                raise ValueError((fmt, graph, a.returncode, b.returncode, a.stderr, b.stderr))
            refusals += 1
            return
        for result in pair:
            if result.returncode: raise ValueError((fmt, graph, result.returncode, result.stderr))
        if a.stdout != b.stdout:
            diff = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y), None)
            raise ValueError((fmt, graph, width, height, threads, crc, diff, len(a.stdout), len(b.stdout)))
        if crc:
            frame_lines = [line for line in a.stdout.splitlines() if line.startswith(b"0,")]
            if len(frame_lines) != 4: raise ValueError((graph, frame_lines))
            records += len(frame_lines)
        else:
            if len(a.stdout) != len(data): raise ValueError((fmt, len(data), len(a.stdout)))
            outputs += 1
        return a.stdout

    for fmt in RGB:
        fmt = fmt + END if "64" in fmt else fmt
        for name in ("colorkey", "colorhold"):
            for blend in ("0", ".49"):
                compare(fmt, f"{name}=0x458ABC:.37:{blend}")
    alpha, opaque = tuple(yuv_formats(True)), tuple(yuv_formats(False))
    for fmt in alpha + opaque:
        names = ("chromakey", "chromahold") if fmt in alpha else ("chromahold",)
        for name in names:
            for settings in ("0x2F87BA:.29:0:yuv=1", "0xFF00AA:.22:.61:yuv=0"):
                compare(fmt, f"{name}={settings}")
    for name, fmt in (("colorkey", "rgba"), ("colorhold", "bgra64" + END),
                      ("chromakey", "yuva420p16" + END), ("chromahold", "yuv444p")):
        for threads in (1, 3):
            compare(fmt, f"vflip,{name}=color=0x103030:similarity=.27:blend=.0001,vflip", threads=threads)
        compare(fmt, f"{name}=0x008800:.21:.9", width=1, height=1)
        graph = f"{name}@pick=0x103050:.21:.65:enable='eq(mod(n,2),1)'"
        actual = compare(fmt, graph, crc=True)
        changed = f"sendcmd=c='0.04 {name}@pick color 0xECE0B2;0.08 {name}@pick similarity 0.9',{graph}"
        update = compare(fmt, changed, crc=True)
        if actual == update: raise ValueError((name, "runtime command did not change any frame"))
        compare(fmt, f"{name}=color=notacolor", refuse=True)
        compare(fmt, f"{name}=blend=2", refuse=True)
    for name, fmt in (("colorkey", "yuv444p"), ("colorhold", "yuv444p"),
                      ("chromakey", "yuv420p"), ("chromahold", "rgba")):
        compare(fmt, name, refuse=True)
    print(f"{outputs} byte-identical rawvideo outputs, {records} matching frame records, {refusals} matching refusals")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    a = p.parse_args()
    check(a.stock.resolve(), a.selected.resolve())
