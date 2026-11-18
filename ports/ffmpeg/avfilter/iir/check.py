"""Compare AIIR's four numeric workers and its optional response stream with original FFmpeg."""
import argparse
from pathlib import Path
import random
import struct
import subprocess
import tempfile


PCM = {"dbl": ("f64le", "dblp", "d"), "flt": ("f32le", "fltp", "f"),
       "i32": ("s32le", "s32p", "i"), "i16": ("s16le", "s16p", "h")}
COEFFICIENTS = {
    "tf": ("0.5 -0.165 0.05", "1 -0.2675 0.07"),
    "sf": (".75 .3 .0625", "1 .5 .125"),
    "ll": (".25 -.3 .125", "1 .2 -.1 .03"),
    "zp": (".12+.375i .12-.375i", ".72+.16i .72-.16i"),
    "pr": (".4+.32r .4-.32r", ".61+.09r .61-.09r"),
    "pd": (".42+15d .42-15d", ".59+9d .59-9d"),
    "sp": ("-.5+.32i -.5-.32i", "-.35+.09i -.35-.09i"),
}


def source(precision, channels, exceptional=False, full_scale=False):
    kind = PCM[precision][2]
    rng = random.Random(80173 + channels)
    out = bytearray()
    for i in range(923):
        for ch in range(channels):
            if kind in ("d", "f"):
                if exceptional and i >= 915:
                    f32 = (0, 0x80000000, 1, 0x80000001, 0x7f800000, 0xff800000, 0x7fc00123, 0xffc00234)
                    f64 = (0, 1 << 63, 1, (1 << 63) + 1, 0x7ff0000000000000, 0xfff0000000000000,
                           0x7ff8000000000123, 0xfff8000000000234)
                    words, width = (f32, 4) if kind == "f" else (f64, 8)
                    out += words[(i + ch) % len(words)].to_bytes(width, "little")
                    continue
                v = rng.uniform(-1.25, 1.25)
            else:
                peak = (1 << (8 * struct.calcsize(kind) - 1)) - 1 if full_scale else (1200 if kind == "h" else 1000000)
                v = rng.randint(-peak, peak)
            out += struct.pack("<" + kind, v)
    return bytes(out)


def options(form, process, precision, zeros=None, poles=None, gain=".81", normalize=1):
    num, den = COEFFICIENTS[form]
    return (f"aiir=f={form}:r={process}:e={precision}:z='{num if zeros is None else zeros}':"
            f"p='{den if poles is None else poles}':gains='{gain}':n={normalize}:dry=.875:wet=.75:mix=.67")


def call(exe, args, data, scalar=False, level="error"):
    with tempfile.TemporaryFile() as log:
        result = subprocess.run([exe, "-nostdin", "-v", level, "-filter_threads", "3", "-filter_complex_threads", "3",
                                 *(["-cpuflags", "0"] if scalar else []), *args, "pipe:1"],
                                input=data, stdout=subprocess.PIPE, stderr=log)
        log.seek(0)
        result.stderr = log.read()
    return result


def match(stock, selected, args, data, scalar, level="error"):
    a, b = (call(exe, args, data, scalar, level) for exe in (stock, selected))
    if a.returncode or b.returncode:
        raise ValueError(f"{args}: stock {a.returncode} {a.stderr.decode()} / selected {b.returncode} {b.stderr.decode()}")
    if a.stdout != b.stdout:
        off = next((i for i, v in enumerate(zip(a.stdout, b.stdout)) if v[0] != v[1]), min(len(a.stdout), len(b.stdout)))
        raise ValueError(f"{args}: byte {off} {a.stdout[off:off+8].hex()} vs {b.stdout[off:off+8].hex()}")
    return a, b


def audio(exe_pair, form, process, precision, scalar, *, channels=2, block=37, shared=False,
          checksum=False, exceptional=False, gain=".81", normalize=1, zeros=None, poles=None):
    fmt, planar, _ = PCM[precision]
    layout = {1: "mono", 2: "stereo", 10: "5.1.4"}[channels]
    data = source(precision, channels, exceptional)
    args = ["-f", fmt, "-ar", "44100", "-ch_layout", layout, "-i", "pipe:0"]
    effect = options(form, process, precision, zeros, poles, gain, normalize)
    framing = f"aformat={planar},asetnsamples=n={block}:p=0"
    if shared:
        args += ["-filter_complex", framing + ",asplit[a][keep];[keep]anullsink;[a]" + effect + "[out]", "-map", "[out]"]
    else:
        args += ["-af", framing + "," + effect]
    args += ["-c:a", "pcm_" + fmt, "-f", "framecrc" if checksum else fmt]
    a, _ = match(*exe_pair, args, data, scalar)
    if not checksum and (not a.stdout or len(a.stdout) != len(data)):
        raise ValueError(f"missing PCM in {effect}")
    records = sum(line.startswith(b"0,") for line in a.stdout.splitlines()) if checksum else 0
    if checksum and records != (923 + block - 1) // block:
        raise ValueError(f"unexpected packet count in {effect}")
    return records


def check(stock, selected, scalar, recording):
    pair = stock, selected
    outputs = records = video = 0
    for precision in PCM:
        for form, process in (("tf", "d"), ("sf", "d"), ("ll", "d"), ("zp", "d"),
                              ("zp", "s"), ("zp", "p"), ("pr", "s"), ("pd", "p"), ("sp", "d")):
            for crc in (False, True):
                records += audio(pair, form, process, precision, scalar, checksum=crc, shared=crc)
                outputs += 1
    for form, mode in (("tf", "d"), ("ll", "d"), ("zp", "s"), ("zp", "p")):
        for precision in ("dbl", "flt"):
            audio(pair, form, mode, precision, scalar, exceptional=True, block=23, normalize=0)
            outputs += 1
    audio(pair, "tf", "d", "dbl", scalar, channels=10, zeros="1  0.07 |.7 -.06", poles="1 -.3|1 -.23",
          gain=".6|.8", block=17)
    outputs += 1
    for mode in ("s", "p", "d"):
        audio(pair, "zp", mode, "dbl", scalar, zeros=".21+.36i .21-.36i -.13+0i",
              poles=".74+.12i .74-.12i .32+0i", gain=".675", normalize=0)
        outputs += 1
    # Four conjugate pairs and a real root give five unequal parallel
    # sections and exercise the longer triangular reduction in the solver.
    audio(pair, "zp", "p", "dbl", scalar, normalize=0,
          zeros=".2+.15i .2-.15i .4+.2i .4-.2i .15+.25i .15-.25i -.2+.3i -.2-.3i .05+0i",
          poles=".76+.09i .76-.09i .65+.18i .65-.18i .4+.25i .4-.25i .3+.31i .3-.31i .15+0i")
    outputs += 1
    for mode, form in (("d", "tf"), ("p", "zp")):
        for precision in ("i16", "i32"):
            fmt, planar, kind = PCM[precision]
            loud = source(precision, 1, full_scale=True)
            inp = ["-f", fmt, "-ar", "48000", "-ch_layout", "mono", "-i", "pipe:0"]
            args = [*inp, "-af", f"aformat={planar},asetnsamples=n=29:p=0," + options(form, mode, precision, gain="7.5", normalize=0),
                    "-c:a", "pcm_" + fmt, "-f", fmt]
            a, b = match(*pair, args, loud, scalar, "warning")
            notices = [[line.split(b"] ", 1)[-1] for line in r.stderr.splitlines() if b" clipping " in line] for r in (a, b)]
            if notices[0] != notices[1] or (mode == "d" and not notices[0]):
                raise ValueError(f"unequal channel clipping counts for {form}/{precision}")
            outputs += 1
    inp = ["-f", "f64le", "-ar", "44100", "-ch_layout", "stereo", "-i", "pipe:0"]
    data = source("dbl", 2)
    for form, mode, w, h, chan in (("tf", "d", 65, 37, 0), ("zp", "s", 133, 51, 1),
                                   ("pd", "p", 405, 111, 12), ("ll", "d", 65, 50, 0),
                                   ("pr", "d", 1, 31, 1), ("tf", "d", 401, 101, 0)):
        setting = options(form, mode, "dbl", zeros="1", poles="1", gain="1") if w == 401 else options(form, mode, "dbl")
        graph = (f"aformat=dblp,asetnsamples=n=37:p=0,{setting}:response=1:"
                 f"size={w}x{h}:channel={chan}:rate=250[a][v];[a]anullsink")
        for mux in ("rawvideo", "framecrc"):
            args = [*inp, "-filter_complex", graph, "-map", "[v]", "-c:v", "rawvideo", "-threads:v", "1",
                    "-fps_mode", "passthrough", "-enc_time_base", "filter", "-f", mux]
            a, _ = match(*pair, args, data, scalar)
            if mux == "rawvideo":
                if not a.stdout or not any(a.stdout) or len(a.stdout) % (w*h*4):
                    raise ValueError(f"missing {form} response")
                video += len(a.stdout) // (w*h*4)
            else:
                records += sum(line.startswith(b"0,") for line in a.stdout.splitlines())
            outputs += 1
    for effect in (options("tf", "s", "dbl"), options("tf", "p", "dbl"), options("ll", "s", "dbl"),
                   options("ll", "d", "dbl", poles="1 2"), options("zp", "d", "dbl", zeros="not-a-number"),
                   options("tf", "d", "dbl", gain="invalid")):
        args = [*inp, "-af", effect, "-c:a", "pcm_f64le", "-f", "f64le"]
        a, b = (call(exe, args, data, scalar) for exe in pair)
        if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"unequal refusal for {effect}")
    if recording:
        args = ["-i", recording, "-t", "0.12", "-af", options("zp", "s", "i16"),
                "-c:a", "pcm_s16le", "-f", "s16le"]
        a, _ = match(*pair, args, None, scalar)
        if not a.stdout or not any(a.stdout):
            raise ValueError("empty music output")
        outputs += 1
    print(f"{outputs} identical public outputs, {records} frame records, {video} RGB0 images, 6 refusals")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("--scalar", action="store_true")
    p.add_argument("--recording", type=Path)
    a = p.parse_args()
    check(a.stock, a.selected, a.scalar, a.recording)
