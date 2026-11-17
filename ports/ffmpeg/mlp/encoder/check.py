"""Compare registered MLP and TrueHD encoding with a pinned stock FFmpeg."""
import argparse
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))


def candidate(stock, out, native, cc):
    from mlp.encoder.build import library
    from upstream.native_probe import recipe, relink
    out.mkdir(exist_ok=True, parents=True)
    src = (stock / "src").resolve()
    rel = Path("libavcodec/mlpenc.c")
    source = out / rel
    source.parent.mkdir(exist_ok=True)
    shutil.copyfile(src / rel, source)
    subprocess.run(["git", "apply", "--include=" + str(rel), HERE / "ffmpeg.patch"],
                   cwd=out, check=True)
    archive = library(out / "link", native, cc, CORE / "runtime")
    obj = out / "mlpenc.o"
    command = recipe(stock, Path("src") / rel, str(rel.with_suffix(".o")))
    command[command.index("-o") + 1] = obj
    command[command.index("-MF") + 1] = obj.with_suffix(".d")
    command[-1] = source
    command[1:1] = ["-DCONFIG_LIBVIVE_MLP_ENCODE=1", "-I", out / "link",
                    "-I", src / rel.parent]
    subprocess.run(command, cwd=stock, check=True)
    exe = out / "ffmpeg"
    relink(stock, obj, exe, [archive])
    return exe


def pcm(count, channels, bits, shape):
    rng = random.Random(1826)
    wire = bytearray()
    for i in range(count):
        for ch in range(channels):
            if shape == "noise":
                value = rng.randrange(-32768, 32768)
            elif shape == "stereo":
                sign = -1 if ch & 1 else 1
                value = sign * (((i * 143 + (i // 13) ** 2) & 16383) - 8192)
            else:
                value = 0 if i % 127 else (19027 * (ch + 1)) % 32768
            if bits == 32:
                value = value * 65536 + ((i * 43 + ch * 19) & 255) * 256
            wire.extend(value.to_bytes(bits // 8, "little", signed=True))
    return bytes(wire)


def streams(reference, checked):
    tests = []
    inputs = (
        (1, 44100, 16, 1, "pulse"), (1, 48000, 32, 641, "noise"),
        (2, 48000, 16, 4097, "stereo"), (2, 96000, 32, 6321, "noise"),
        (6, 48000, 16, 3001, "pulse"), (2, 192000, 32, 8192, "stereo"),
    )
    options = (
        ((2, 88200, 32, 3923, "stereo"), ["-max_interval", "8", "-rematrix_precision", "14"]),
        ((2, 176400, 16, 6111, "noise"), ["-max_interval", "17", "-prediction_order", "search"]),
        ((2, 48000, 32, 5347, "stereo"), ["-max_interval", "128", "-lpc_type", "cholesky", "-lpc_passes", "1"]),
        ((1, 44100, 16, 3499, "pulse"), ["-lpc_coeff_precision", "5", "-lpc_type", "cholesky", "-lpc_passes", "3"]),
        ((2, 48000, 16, 3051, "stereo"), ["-codebook_search", "1", "-rematrix_precision", "0"]),
        ((2, 96000, 32, 2757, "pulse"), ["-lpc_coeff_precision", "11", "-codebook_search", "10"]),
    )
    for codec in ("mlp", "truehd"):
        cases = [(entry, [], None) for entry in inputs]
        cases += [(entry, opt, None) for entry, opt in options]
        masks = (0x103, 0x33, 0xb, 0x7, 0x107, 0x37, 0xf, 0x10f, 0x3f) if codec == "mlp" else (
                 0xb, 0x7, 0xf, 0x107, 0x10f, 0x607, 0x60f)
        cases += [((mask.bit_count(), 48000, 16, 1621, "pulse"), [], mask) for mask in masks]
        for (channels, rate, bits, count, shape), opt, mask in cases:
            data = pcm(count, channels, bits, shape)
            fmt = f"s{bits}le"
            layout = ["-ch_layout", hex(mask)] if mask else []
            source = ["-f", fmt, "-ar", str(rate), "-ac", str(channels), *layout, "-i", "pipe:0"]
            args = ["-v", "error", "-nostdin", *source, "-c:a", codec, *layout, *opt,
                    "-strict", "experimental", "-flags", "+bitexact", "-f", codec, "pipe:1"]
            original = subprocess.run([reference, *args], input=data, capture_output=True, check=True)
            port = subprocess.run([checked, *args], input=data, capture_output=True, check=True)
            assert original.stdout == port.stdout, (codec, channels, rate, bits, count, opt, mask)
            decoded = subprocess.run([reference, "-v", "error", "-f", codec, "-i", "pipe:0",
                                      *layout, "-f", fmt, "pipe:1"], input=port.stdout, capture_output=True)
            if count > 1:
                assert decoded.returncode == 0, (codec, count, decoded.stderr)
                assert decoded.stdout[:len(data)] == data, (codec, count, mask, len(decoded.stdout))
                assert not any(decoded.stdout[len(data):]), (codec, count, mask, "padding")
            tests.append((codec, channels, rate, bits, count, shape, opt, mask, len(port.stdout),
                          decoded.returncode, len(decoded.stdout)))
    return tests


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    cli.add_argument("--cc", default="clang")
    args = cli.parse_args()
    stock = args.stock.resolve()
    checked = candidate(stock, args.out.resolve(), args.native, args.cc)
    print(json.dumps(streams(stock / "ffmpeg", checked)))
