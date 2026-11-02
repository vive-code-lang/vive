# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Recover the original seven elementary streams used by the registered parser caller."""
import importlib.util
from pathlib import Path
import shutil
import struct
import subprocess
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
FATE = "https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/"
ORIGINALS = {"op-partial.cak": "video/cinepak/op-partial.mp4", "extra_overread.mp3": "audio/mp3/extra_overread.mp3", "lena.pnm": "image/ppm/lena.jpeg",
             "luckynight.wav": "audio/pcm_s16le/luckynight_2ch_44kHz_s16.wav",
             "matrixbench.mpg": "video/mpeg2video/matrixbench_mpeg2.lq1.mp4"}


def adx_from_film(source):
    header = struct.unpack_from(">I", source, 4)[0]
    table = source.index(b"STAB")
    count = struct.unpack_from(">I", source, table + 12)[0]
    audio = bytearray()
    for i in range(count):
        offset, size, kind, _ = struct.unpack_from(">4I", source, table + 16 + 16*i)
        begin = header + offset
        if kind == 0xffffffff and begin + size <= len(source):
            audio.extend(source[begin:begin + size])
    start = struct.unpack_from(">H", audio, 2)[0] + 4
    block, bits, channels = audio[5:8]
    frames = (len(audio) - start) // (block * channels)
    struct.pack_into(">I", audio, 12, frames * (block - 2) * 8 // bits)
    return audio


def prepare(output, generator, inputs):
    output.mkdir(parents=True, exist_ok=True)
    for codec in ("adpcm_adx", "mp3", "h264", "png", "qoi", "mlp", "mpeg2video"):
        supplied = inputs.get(codec) or (inputs["media"] / codec if "media" in inputs else None)
        if supplied:
            if supplied.resolve() != (output / codec).resolve():
                shutil.copyfile(supplied, output / codec)
    if not (output / "h264").is_file():
        module = ROOT / "ports/ffmpeg/h264_mc_chroma/fixtures.py"
        spec = importlib.util.spec_from_file_location("original_h264_phases", module)
        fixture = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(fixture)
        (output / "h264").write_bytes(fixture.stream(8, 1, 8))
    if all((output / name).is_file() for name in ("adpcm_adx", "mp3", "png", "qoi", "mlp", "mpeg2video")):
        return
    for name, remote in ORIGINALS.items():
        if not (output / name).is_file():
            with urllib.request.urlopen(FATE + remote) as reply, (output / name).open("wb") as dest:
                shutil.copyfileobj(reply, dest)
    if not (output / "adpcm_adx").is_file():
        (output / "adpcm_adx").write_bytes(adx_from_film((output / "op-partial.cak").read_bytes()))
    if not (output / "mp3").is_file():
        shutil.copyfile(output / "extra_overread.mp3", output / "mp3")
    recipes = {
        "png": ["-loop", "1", "-i", output / "lena.pnm", "-frames:v", "3", "-vf", "scale=64:64", "-threads", "1",
                "-c:v", "png", "-f", "image2pipe"],
        "qoi": ["-loop", "1", "-i", output / "lena.pnm", "-frames:v", "3", "-vf", "scale=64:64", "-threads", "1",
                "-c:v", "qoi", "-f", "image2pipe"],
        "mlp": ["-i", output / "luckynight.wav", "-t", "0.16", "-threads", "1", "-ar", "48000", "-ac", "2",
                "-c:a", "mlp", "-strict", "-2", "-f", "mlp"],
        "mpeg2video": ["-i", output / "matrixbench.mpg", "-map", "0:v:0", "-frames:v", "6",
                       "-c:v", "copy", "-f", "mpeg2video"],
    }
    for name, flags in recipes.items():
        if not (output / name).is_file():
            subprocess.run([generator, "-nostdin", "-loglevel", "error", "-y", "-threads", "1", *flags, output / name], check=True)
