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
from mlp.encoder.build import library
from upstream.native_probe import recipe, relink


def candidate(stock, out, native, cc):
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


def run(stock, out, native, cc):
    checked = candidate(stock, out, native, cc)
    reference = stock / "ffmpeg"
    tests = []
    for codec in ("mlp", "truehd"):
        for channels, rate, bits, count, shape in (
            (1, 44100, 16, 1, "pulse"), (1, 48000, 32, 641, "noise"),
            (2, 48000, 16, 4097, "stereo"), (2, 96000, 32, 6321, "noise"),
            (6, 48000, 16, 3001, "pulse"), (2, 192000, 32, 8192, "stereo"),
        ):
            data = pcm(count, channels, bits, shape)
            fmt = "s" + str(bits) + "le"
            args = ["-v", "error", "-nostdin", "-f", fmt, "-ar", str(rate),
                    "-ac", str(channels), "-i", "pipe:0", "-c:a", codec,
                    "-strict", "experimental", "-flags", "+bitexact", "-f", codec, "pipe:1"]
            original = subprocess.run([reference, *args], input=data, capture_output=True, check=True)
            port = subprocess.run([checked, *args], input=data, capture_output=True, check=True)
            assert original.stdout == port.stdout, (codec, channels, rate, bits, count)
            decoded = subprocess.run([reference, "-v", "error", "-f", codec, "-i", "pipe:0",
                                      "-f", fmt, "pipe:1"], input=port.stdout, capture_output=True)
            if count > 1:
                assert decoded.returncode == 0, (codec, count, decoded.stderr)
                assert decoded.stdout[:len(data)] == data, (codec, count, len(decoded.stdout))
            tests.append((codec, channels, rate, bits, count, shape, len(port.stdout),
                          decoded.returncode, len(decoded.stdout)))
    return tests


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    cli.add_argument("--cc", default="clang")
    args = cli.parse_args()
    print(json.dumps(run(args.stock.resolve(), args.out.resolve(), args.native, args.cc)))
