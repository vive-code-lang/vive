"""Construct the original registered PCM codec commands and their complete outputs."""
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import subprocess
import sys

COMMON = ["-v", "error", "-nostdin", "-y", "-threads", "1", "-fflags", "+bitexact"]


@dataclass
class Command:
    name: str
    options: list
    input_file: Path
    reference: Path | None
    frames: int
    channels: int
    bits: int
    nominal_bytes: int


def repeat_to(path, block, size):
    with path.open("wb") as out:
        whole, remainder = divmod(size, len(block))
        for _ in range(whole):
            out.write(block)
        out.write(block[:remainder])


def commands(kind, source, stock, work, sizes, all_layouts):
    # Each invocation loads one original port snapshot in a fresh process.
    sys.path.insert(0, str(source / "ports/ffmpeg"))
    if kind == "disc":
        yield from disc(stock, work, sizes, all_layouts)
    elif kind == "s302m":
        yield from s302m(stock, work, sizes, all_layouts)
    else:
        yield from daud(stock, work, sizes)


def disc(stock, work, sizes, all_layouts):
    from pcm.disc import check as wire
    from pcm.disc.framing.check import LAYOUTS
    from pcm.disc.owned.media import encode_options, decode_options
    shapes = list(product((3, 9), (16, 24))) if all_layouts else [(3, 16), (9, 24)]
    for size, (layout, bits) in product(sizes, shapes):
        frames = size // 4
        channels = LAYOUTS[layout][0]
        extent = frames * channels * (2 if bits == 16 else 4)
        sequence = wire.values(16384, bits, layout + bits)
        pcm = work / f"disc-{size}-{layout}-{bits}.pcm"
        repeat_to(pcm, wire.native(sequence, bits), extent)
        for codec, suffix in [("dvd", "vob"), ("bluray", "m2ts")]:
            expected = work / f"{codec}-{size}-{layout}-{bits}.expected"
            repeat_to(expected, wire.quantized(sequence, bits), extent)
            # pcm-blurayenc.c emits 240-frame S16 and 360-frame S24 access units.
            if codec == "bluray":
                with expected.open("ab") as output:
                    unit = 240 if bits == 16 else 360
                    output.write(bytes((-frames % unit) * (extent // frames)))
            coded = work / f"{codec}-{size}-{layout}-{bits}.{suffix}"
            encode = encode_options(codec, layout, bits, pcm)
            subprocess.run([stock, *encode, coded], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=True)
            stem = f"{codec}-{channels}ch-s{bits}-{size}"
            yield Command(stem + "-encode", encode, pcm, coded, frames, channels, bits, size)
            yield Command(stem + "-decode", decode_options(codec, bits, coded), coded, expected,
                          frames, channels, bits, size)


def s302m(stock, work, sizes, all_layouts):
    from pcm.s302m.check import raw
    from pcm.s302m.owned.media import encode, decode
    shapes = list(product((2, 4, 6, 8), (16, 20, 24))) if all_layouts else [(2, 16), (6, 24)]
    for size, (channels, bits) in product(sizes, shapes):
        frames = size // 4
        pcm = work / f"s302m-{size}-{channels}-{bits}.pcm"
        extent = frames * channels * (2 if bits == 16 else 4)
        samples = [(797 + i * 29719) % (1 << bits) for i in range(16384)]
        repeat_to(pcm, raw(samples, bits, order="little"), extent)
        coded = work / f"s302m-{size}-{channels}-{bits}.ts"
        enc = encode(channels, bits, pcm)
        subprocess.run([stock, *enc, coded], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=True)
        stem = f"s302m-{channels}ch-s{bits}-{size}"
        yield Command(stem + "-encode", enc, pcm, coded, frames, channels, bits, size)
        yield Command(stem + "-decode", decode(bits, coded), coded, pcm, frames, channels, bits, size)


def daud(stock, work, sizes):
    from pcm.codec.nonlinear_media import encode_input
    for size in sizes:
        frames = size // 4
        raw, input_options, carrier = encode_input("s24daud", frames)
        pcm = work / f"daud-{size}.s16le"
        pcm.write_bytes(raw)
        coded = work / f"daud-{size}.302"
        enc = [*COMMON, *input_options, "-i", pcm, "-map", "0:a:0", "-c:a", "pcm_s24daud", "-threads:a", "1",
               "-flags:a", "+bitexact", "-fflags", "+bitexact", "-f", carrier]
        subprocess.run([stock, *enc, coded], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=True)
        dec = [*COMMON, "-f", carrier, "-i", coded, "-map", "0:a:0", "-c:a", "pcm_s16le", "-threads:a", "1",
               "-flags:a", "+bitexact", "-f", "s16le"]
        yield Command(f"daud-6ch-s16-{size}-encode", enc, pcm, coded, frames, 6, 16, size)
        yield Command(f"daud-6ch-s16-{size}-decode", dec, coded, pcm, frames, 6, 16, size)
