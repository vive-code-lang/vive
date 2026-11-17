"""Check every table byte, alignment, native symbol and representative public codec output."""
import argparse
import json
from math import prod
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from audio_codebooks.images import layouts, WIDTH


CONSUMERS = {
    "dcadata": ("dca_core", "ff_dca_adpcm_vb", "ff_dca_high_freq_vq"),
    "on2avcdata": ("on2avc", "ff_on2avc_cb_lens", "ff_on2avc_cb_syms"),
    "vorbis_data": ("vorbisdec", "ff_vorbis_channel_layout_offsets", "ff_vorbis_vwin"),
}


def symbols(path, *args):
    result = subprocess.check_output(["nm", "-P", *args, path], text=True)
    return {row[0].removeprefix("_"): row[1] for line in result.splitlines()
            if len(row := line.split()) >= 2}


def inspect(unit, tables, build, include, out, cc):
    # The original C translation unit makes private arrays inspectable and
    # resolves tensor extents, including zero-filled tails, independently.
    src = out / (unit + ".c")
    lines = ["#include <stdio.h>", "#include <stdint.h>", f'#include "libavcodec/{unit}.c"',
             "int main(void) {"]
    for t in tables:
        size = prod(t.shape) * WIDTH[t.ctype] // 8
        lines.extend([f'    _Static_assert(sizeof({t.name}) == {size}, "{t.name} size");',
                      f'    if ((uintptr_t){t.name} % {t.align or WIDTH[t.ctype] // 8}) return 1;',
                      f'    if (fwrite({t.name}, 1, sizeof({t.name}), stdout) != sizeof({t.name})) return 2;'])
    src.write_text("\n".join([*lines, "    return 0;", "}", ""]))
    exe = out / unit
    subprocess.run([cc, "-std=c11", "-O2", "-I", build, "-I", build / "src", "-I", include,
                    src, "-o", exe], check=True)
    return subprocess.check_output([exe])


def check_unit(unit, stock, checked, include, out, cc, executable):
    tables = layouts(HERE / (unit + ".vive"))
    arrays = []
    observed = []
    for arm, build in (("stock", stock), ("checked", checked)):
        dest = out / arm
        dest.mkdir(parents=True, exist_ok=True)
        arrays.append(inspect(unit, tables, build, include, dest, cc))
        observed.append(symbols(build / "libavcodec" / (unit + ".o")))
    if arrays[0] != arrays[1]:
        offset = next(i for i, (a, b) in enumerate(zip(*arrays, strict=True)) if a != b)
        for t in tables:
            size = prod(t.shape) * WIDTH[t.ctype] // 8
            if offset < size:
                raise ValueError(f"{unit}: {t.name} differs at byte {offset}")
            offset -= size
    # Check private/public binding and storage class in the objects actually linked.
    for t in tables:
        if observed[0][t.name] != observed[1][t.name]:
            raise ValueError(f"{unit}: binding mismatch for {t.name}")
    dep = (checked / "libavcodec" / (unit + ".d")).read_text()
    for section in {t.section for t in tables}:
        if f"audio_codebooks/{section}.h" not in dep:
            raise ValueError(f"{unit} was built without {section}.h")
    caller, *refs = CONSUMERS[unit]
    unresolved = symbols(checked / "libavcodec" / (caller + ".o"), "-u")
    for name in refs:
        if name not in executable or unresolved.get(name) != "U":
            raise ValueError(f"missing native consumer {caller} -> {name}")
    return {"arrays": len(tables), "entries": sum(prod(t.shape) for t in tables),
            "bytes": len(arrays[0]), "consumer": caller, "references": refs}


def public_outputs(stock, checked, samples):
    pcm = samples / "audio-reference/luckynight_2ch_44kHz_s16.wav"
    cases = {
        "dca-float": ["-i", samples / "dts/dcadec-suite/xbr_xxch_71_24_48_3840.dtshd", "-f", "f32le"],
        "dca-fixed": ["-flags", "+bitexact", "-i", samples / "dts/master_audio_7.1_24bit.dts", "-f", "s24le"],
        "on2avc": ["-i", samples / "vp7/potter-40.vp7", "-vn", "-frames:a", "30", "-f", "f32le"],
        "vorbis": ["-i", samples / "vorbis/moog_small.ogg", "-f", "f32le"],
        "dca-encode": ["-i", pcm, "-t", "0.25", "-ar", "48000", "-strict", "-2", "-c:a", "dca", "-f", "dts"],
        "vorbis-encode": ["-i", pcm, "-t", "0.25", "-strict", "-2", "-c:a", "vorbis",
                          "-fflags", "+bitexact", "-f", "ogg"],
    }
    sizes = {}
    for label, args in cases.items():
        arms = [subprocess.check_output([build / "ffmpeg", "-nostdin", "-loglevel", "error",
                                         *args, "-"]) for build in (stock, checked)]
        if not arms[0] or arms[0] != arms[1]:
            raise ValueError(f"{label} public output differs ({len(arms[0])}, {len(arms[1])} bytes)")
        sizes[label] = len(arms[0])
    return sizes


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "checked", "include", "samples", "out"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--cc", default="cc")
    a = p.parse_args()
    executable = symbols(a.checked / "ffmpeg_g")
    result = {unit: check_unit(unit, a.stock, a.checked, a.include, a.out, a.cc, executable)
              for unit in CONSUMERS}
    result["public_output_bytes"] = public_outputs(a.stock, a.checked, a.samples)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
