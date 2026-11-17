"""Compare full native tables, record-member geometry and decoded audio against stock FFmpeg."""
import argparse
import json
from math import prod
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from audio_codebooks.images import WIDTH, layouts
from audio_codebooks.check import symbols
from twinvq.codebooks.build import MEMBERS, UNITS


def table_bytes(unit, tables, build, include, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    src = out / (unit + ".c")
    code = ["#include <stdio.h>", "#include <stdint.h>", "#include <stddef.h>",
            f'#include "libavcodec/{unit}.h"', "int main(void) {"]
    for t in tables:
        name = "tab." + t.name if t.section == MEMBERS else t.name
        size = prod(t.shape) * WIDTH[t.ctype] // 8
        if t.section == MEMBERS:
            code.append(f'    fprintf(stderr, "{t.name} %zu\\n", offsetof(struct twinvq_data, {t.name}));')
        code += [f'    _Static_assert(sizeof({name}) == {size}, "{name} size");',
                 f'    if (fwrite({name}, 1, sizeof({name}), stdout) != sizeof({name})) return 1;']
    src.write_text("\n".join([*code, "    return 0;", "}", ""]))
    exe = out / unit
    subprocess.run([cc, "-std=c11", "-O2", "-I", build, "-I", build / "src", "-I", include,
                    src, "-o", exe], check=True)
    run = subprocess.run([exe], check=True, capture_output=True)
    return run.stdout, run.stderr


def verify_tables(unit, stock, checked, include, out, cc):
    tables = layouts(HERE / (unit + ".vive"))
    copies = [table_bytes(unit, tables, build, include, out / arm, cc)
              for arm, build in (("stock", stock), ("checked", checked))]
    if copies[0] != copies[1]:
        raise ValueError(f"{unit} differs in array contents or struct member placement")
    obj = "libavcodec/" + UNITS[unit]
    native = [symbols(build / (obj + ".o")) for build in (stock, checked)]
    names = {"tab" if t.section == MEMBERS else t.name for t in tables}
    for name in names:
        if native[0].get(name) != native[1].get(name):
            raise ValueError(f"{obj}: native storage or binding differs for {name}")
    deps = (checked / (obj + ".d")).read_text()
    for section in {t.section for t in tables}:
        if f"twinvq_codebooks/{section}.h" not in deps:
            raise ValueError(f"{obj} did not include {section}.h")
    return {"arrays_and_fields": len(tables), "entries": sum(prod(t.shape) for t in tables),
            "bytes": len(copies[0][0]), "struct_field_offsets": len(copies[0][1].splitlines()),
            "resident_object_symbols": len(names & native[1].keys()), "consumer": obj}


def riff_chunk(tag, payload):
    return tag + struct.pack("<I", len(payload)) + payload + (b"\0" if len(payload) % 2 else b"")


def metasound_files(out):
    # These are the WAVEFORMATEX tags understood by FFmpeg's native decoder.
    mono = ((b"VX03", b"VX04", 6, 8000, 512), (b"VOXi", b"VOXt", 8, 8000, 512),
            (b"VOXj", b"VOXu", 10, 11025, 512), (b"VOXk", b"VOXv", 16, 16000, 1024),
            (b"VOXL", b"VOXw", 24, 22050, 1024), (b"VOXq", b"VOXx", 32, 44100, 2048),
            (b"VOXr", b"VOXy", 40, 44100, 2048), (b"VOXs", b"VOXz", 48, 44100, 2048))
    for tag1, tag2, kbps, rate, samples in mono:
        for channels, tag in enumerate((tag1, tag2), start=1):
            bitrate = kbps * 1000 * channels
            size = (bitrate * samples // rate + 7) // 8
            fmt = struct.pack("<HHIIHHH", 0x75, channels, rate, bitrate // 8, size, 0, 16) + bytes(12) + tag
            rng = random.Random(8421)
            frames = []
            for window in (0, 0, 2, 4, 0, 2, 4, 0):
                frame = bytearray(rng.randbytes(size))
                frame[0] = frame[0] & 0xf0 | window
                frames.append(frame)
            path = out / (tag.decode() + ".wav")
            payload = riff_chunk(b"fmt ", fmt) + riff_chunk(b"data", b"".join(frames))
            path.write_bytes(riff_chunk(b"RIFF", b"WAVE" + payload))
            yield tag.decode(), ["-max_size", str(size), "-i", path], 6 * samples * channels * 4


def public_audio(stock, checked, samples, out):
    products = {}
    cases = [("twinvq", ["-i", samples / "vqf/achterba.vqf"], None),
             ("ralf", ["-i", samples / "lossless-audio/luckynight-partial.rmvb", "-vn"], None),
             *metasound_files(out)]
    for name, args, expected in cases:
        command = ["-nostdin", "-loglevel", "error", *args, "-f", "f32le", "-"]
        outputs = [subprocess.check_output([build / "ffmpeg", *command]) for build in (stock, checked)]
        if not outputs[0] or outputs[0] != outputs[1] or expected and len(outputs[0]) != expected:
            raise ValueError(f"{name}: public decoder output differs or is incomplete")
        products[name] = len(outputs[0])
    return products


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples", "include", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", default="cc")
    args = p.parse_args()
    units = {name: verify_tables(name, args.stock, args.checked, args.include, args.out, args.cc) for name in UNITS}
    linked = symbols(args.checked / "ffmpeg_g")
    roots = ("ff_metasound_decoder", "ff_twinvq_decoder", "ff_ralf_decoder", "ff_metasound_lsp8")
    if set(roots) - linked.keys():
        raise ValueError("registered decoders missing from ffmpeg")
    refs = symbols(args.checked / "libavcodec/metasound.o", "-u")
    if refs.get("ff_metasound_lsp8") != "U":
        raise ValueError("shared MetaSound data missing from consumer")
    print(json.dumps({"units": units, "linked_symbols": roots,
                      "public_output_bytes": public_audio(args.stock, args.checked, args.samples, args.out)}, indent=2))


if __name__ == "__main__":
    main()
