"""Compare checked AudioSpecificConfig with FFmpeg's pinned parser and real decoder state."""
import argparse
from pathlib import Path
import random
import shlex
import struct
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def corpus():
    rng = random.Random(0xA5C)
    objects = (1, 2, 3, 4, 5, 6, 17, 19, 20, 22, 23, 29, 39, 40, 42)
    for case in range(12000):
        path = case % 4
        live = rng.randrange(2)
        start = 0 if path == 3 else rng.randrange(8)
        align = start if path == 3 else rng.randrange(8)
        chan = rng.choice((0, 0, 1, 2, 3, 6, 7, 8, 10, 12, 14, 15))
        rate = rng.choice((0, 2, 3, 4, 7, 8, 12, 13, 14, 15))
        obj = 39 if path == 1 else rng.choice(objects)
        bits = "0" * start

        def put(n, value):
            nonlocal bits
            bits += format(value, f"0{n}b") if n else ""

        wire_object = obj
        if path >= 2:
            if obj > 31:
                put(5, 31)
                put(6, obj - 32)
            else:
                put(5, obj)
            put(4, rate)
            if rate == 15:
                put(24, rng.choice((44100, 48000, 49999)))
            put(4, chan)
            if obj in (5, 29):
                put(4, 3)
                put(5, 2)
                wire_object = 2
        if wire_object == 42 and path >= 2:
            put(5, rng.choice((3, 30)))  # valid 48 kHz or reserved frequency
            put(3, 1)  # 1024 samples, no SBR
            put(5, 1)  # mono layout
            put(4, 0)  # one element
            put(2, 0)  # SCE
            put(2, 0)  # no warped MDCT or noise fill
            put(1, 0)  # no configuration extensions
        elif path == 1 or (path >= 2 and wire_object == 39):
            put(1, rng.randrange(2))
            put(3, rng.choice((0, 0, 0, 1, 3, 7)))
            put(1, rng.choice((0, 0, 1)))
            for _ in range(rng.randrange(3)):
                put(4, rng.randint(1, 15))
                size = rng.choice((0, 1, 3, 14, 15, 16, 269, 270, 271))
                put(4, min(size, 15))
                if size >= 15:
                    put(8, min(size - 15, 255))
                if size >= 270:
                    put(16, size - 270)
                put(8 * size, 0)
            put(4, 0)
            put(2, rng.choice((0, 0, 1, 3)))
        else:
            extension, depends = rng.randrange(2), rng.randrange(2)
            put(1, rng.randrange(2))
            put(1, depends)
            if depends:
                put(14, rng.randrange(1 << 14))
            put(1, extension)
            if wire_object in (6, 20):
                put(3, 4)
            if chan == 0:
                put(4, 1)  # PCE tag
                put(2, 1)
                put(4, rate)
                for n, value in ((4, 1), (4, 0), (4, 0), (2, 0), (3, 0), (4, 0)):
                    put(n, value)  # one front element, no other groups
                put(3, 0)  # no mixdown flags
                put(1, rng.randrange(2))  # SCE or CPE
                put(4, 0)
                put((align - len(bits)) % 8, 0)
                put(8, 1)
                put(8, 109)
            if extension:
                if wire_object == 22:
                    put(16, 22)
                elif wire_object in (17, 19, 20, 23):
                    put(3, rng.choice((0, 0, 2, 7)))
                put(1, 0)
            if wire_object in (17, 19, 20, 23):
                put(2, rng.choice((0, 1, 2)))
        if path >= 2 and obj == 2 and rng.randrange(2):
            put(11, 0x2b7)  # appended SBR extension
            put(5, 5)
            put(1, 1)
            put(4, 3)
            put(11, 0x548)
            put(1, 1)  # parametric stereo
        width = len(bits)
        packet = int(bits.ljust((len(bits) + 7) // 8 * 8, "0"), 2).to_bytes((width + 7) // 8, "big")
        if case % 7 == 0:
            width = rng.randint(start, width)
        if path == 3 and case % 43 == 0:
            width = rng.choice((-1, -2))
        yield struct.pack("=13i", path, live, rng.randrange(2), align, obj, chan, rate,
                          rng.choice((-1, 0, 1)), rng.choice((-1, 0, 1)), start, width,
                          len(packet), case % 11 == 0) + packet


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path, help="directory containing the checked AAC layout archive and headers")
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    stock, link = args.stock.resolve(), args.link.resolve()
    src = stock / "src"
    code = (src / "libavcodec/aac/aacdec.c").read_text()
    count = code[code.index("#define overread_err"):code.index("\n}", code.index("static int count_channels")) + 2]
    grammar = code[code.index("static void decode_channel_map"):code.index("static av_cold int decode_close")]
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitizers else []
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        (out / "pinned_asc.inc").write_text(count + "\n" + grammar)
        data = b"".join(corpus())
        for unchecked in (0, 1):
            exe = out / "asc"
            subprocess.run([*shlex.split(config["CC"]), "-std=c17", "-O2", *flags,
                            f"-DUNCHECKED_BITSTREAM_READER={unchecked}", "-I", out,
                            "-I", stock, "-I", src, "-I", link, HERE / "asc_probe.c", "-L", link,
                            "-lvive_aac_layout", stock / "libavcodec/libavcodec.a",
                            stock / "libavutil/libavutil.a", *shlex.split(config["EXTRALIBS-avcodec"]),
                            *shlex.split(config["EXTRALIBS-avutil"]), "-o", exe], check=True)
            subprocess.run([exe], input=data, check=True)


if __name__ == "__main__":
    main()
