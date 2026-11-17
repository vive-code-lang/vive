"""Compare coded-audio tables and the linked consumers against the FFmpeg 8.1.1 release."""
import argparse
import json
from math import prod
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from audio_codebooks.images import WIDTH, layouts
from audio_codebooks.check import symbols
from audio_codebooks.coding.build import UNITS
from upstream.avclient import client_link


def trace(tables, caller, link, build, include, work):
    work.mkdir(parents=True, exist_ok=True)
    src = work / (caller + ".c")
    # The release archives supply this caller's dependencies. Give the
    # locally included definitions distinct names to keep both objects linkable.
    exported = symbols(build / "libavcodec" / (caller + ".o"), "-g")
    renamed = [f"#define {name} oracle_{name}" for name, binding in exported.items()
               if binding != "U" and name.isidentifier()]
    code = ["#include <stdio.h>", *renamed, f'#include "libavcodec/{caller}.c"', "int main(void) {"]
    for t in tables:
        size = prod(t.shape) * WIDTH[t.ctype] // 8
        code += [f'    _Static_assert(sizeof({t.name}) == {size}, "{t.name}");',
                 f'    if (fwrite({t.name}, 1, sizeof({t.name}), stdout) != sizeof({t.name})) return 1;']
    src.write_text("\n".join([*code, "    return 0;", "}", ""]))
    cmd = link.copy()
    exe = work / caller
    cmd[cmd.index("ffprobe_g")] = str(exe)
    flags = ["-std=c17", "-O2", "-w", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec", "-D_ISOC11_SOURCE",
             "-I.", "-Isrc", "-Isrc/compat/stdbit", "-I", str(include)]
    subprocess.run([cmd[0], *flags, src, *cmd[1:]], cwd=build, check=True)
    return subprocess.check_output([exe])


def verify(file, arms, include, out):
    t = layouts(HERE / Path(file).with_suffix(".vive"))
    caller, _ = UNITS[file]
    copies = [trace(t, caller, link, build, include, out / arm) for arm, build, link in arms]
    if copies[0] != copies[1]:
        offset = next(i for i, values in enumerate(zip(*copies, strict=True)) if values[0] != values[1])
        for layout in t:
            size = prod(layout.shape) * WIDTH[layout.ctype] // 8
            if offset < size:
                raise ValueError(f"{layout.name} differs at byte {offset}")
            offset -= size
    actual = [symbols(build / "libavcodec" / (caller + ".o")) for _, build, _ in arms]
    names = {layout.name for layout in t}
    # Dead private arrays can be folded into the code or removed in both builds.
    for name in names:
        if actual[0].get(name) != actual[1].get(name):
            raise ValueError(f"{file}: symbol binding changed for {name}")
    deps = (arms[1][1] / "libavcodec" / (caller + ".d")).read_text()
    for sect in {layout.section for layout in t}:
        if "audio_coding_tables/" + sect + ".h" not in deps:
            raise ValueError(f"{caller} did not include {sect}.h")
    return {"arrays": len(t), "entries": sum(prod(layout.shape) for layout in t), "bytes": len(copies[0]),
            "native_object": caller, "resident_symbols": len(names & actual[1].keys())}


def public(arms, samples):
    inputs = {
        "dca": "dts/dcadec-suite/xbr_xxch_71_24_48_3840.dtshd",
        "wmavoice": "wmavoice/streaming_CBR-11K.wma", "wmapro": "wmapro/Beethovens_9th-1_small.wma",
        "atrac1": "atrac1/test_tones_small.aea", "atrac3": "atrac3/mc_sich_at3_105_small.wav",
        "atrac3p": "atrac3p/at3p_sample1.oma", "amrnb": "amrnb/12.2k.amr",
        "amrwb": "amrwb/seed-12k65.awb", "evrc": "qcp/evrc.qcp", "cook": "real/ra_cook.rm",
    }
    cases = {name: ["-i", samples / file, "-map", "0:a:0", "-f", "f32le"] for name, file in inputs.items()}
    pcm = samples / "audio-reference/luckynight_2ch_44kHz_s16.wav"
    for codec, fmt in (("wmav1", "asf"), ("wmav2", "asf"), ("vorbis", "ogg")):
        cases[codec + "-encode"] = ["-i", pcm, "-t", "0.5", "-c:a", codec, "-b:a", "128k", "-strict", "-2",
                                    "-fflags", "+bitexact", "-f", fmt]
    sizes = {}
    for label, args in cases.items():
        outputs = [subprocess.check_output([build / "ffmpeg", "-nostdin", "-loglevel", "error", *args, "-"])
                   for _, build, _ in arms]
        if not outputs[0] or outputs[0] != outputs[1]:
            raise ValueError(label + " public output differs")
        sizes[label] = len(outputs[0])
    return sizes


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "include", "samples", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    a = p.parse_args()
    arms = [(tag, b, client_link(b)) for tag, b in (("stock", a.stock), ("checked", a.checked))]
    units = {file: verify(file, arms, a.include, a.out) for file in UNITS}
    linked = symbols(a.checked / "ffmpeg_g")
    for decoder in ("dca", "vorbis", "wmavoice", "wmav1", "wmav2", "wmapro", "atrac1", "atrac3", "atrac3p",
                    "amrnb", "amrwb", "evrc", "cook"):
        if "ff_" + decoder + "_decoder" not in linked:
            raise ValueError(decoder + " registration missing from checked ffmpeg")
    print(json.dumps({"units": units, "public_output_bytes": public(arms, a.samples)}, indent=2))


if __name__ == "__main__":
    main()
