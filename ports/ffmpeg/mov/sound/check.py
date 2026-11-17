"""Compare the four registered MOV audio providers with pinned stock FFmpeg."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mov.fixtures import box, boxes, rewrite


PROCEDURES = {
    "mov_chan": ("mp4_chnl_read", "mp4_chnl_write"),
    "mov": ("mp4_pcm_read", "mp4_srat_read", "qt_wave_read", "qt_enda_read",
            "qt_sound_extent", "qt_sound_read"),
    "movenc": ("mp4_pcm_write", "mp4_srat_write", "qt_wave_write", "qt_sound_write"),
}


def imports(build):
    result = {}
    for unit, roots in PROCEDURES.items():
        symbols = subprocess.check_output(["nm", "-u", build / "libavformat" / (unit + ".o")], text=True)
        names = {line.split()[-1].lstrip("_") for line in symbols.splitlines() if line.strip()}
        result[unit] = [root for root in roots if "vive_" + root in names]
    return result


def run(program, args, data=None):
    proc = subprocess.run([program, "-v", "error", *args], input=data, capture_output=True)
    return proc.returncode, proc.stdout, proc.stderr


def mux(arm, path, kind, hz, fmt, layout, raw):
    code, _, err = run(arm / "ffmpeg", [
        "-y", "-f", kind, "-ar", str(hz), "-ch_layout", layout, "-i", "pipe:0",
        "-fflags", "+bitexact", "-c:a", "copy", "-f", fmt, path,
    ], raw)
    assert code == 0, err
    return path.read_bytes()


def observe(arm, path, wire, pipe):
    src = "pipe:0" if pipe else str(path)
    data = wire if pipe else None
    fields = ("stream=codec_name,codec_tag_string,sample_rate,channels,channel_layout,bits_per_sample:"
              "packet=stream_index,pts,dts,duration,size,pos,flags")
    probe, stream, _ = run(arm / "ffprobe", ["-show_entries", fields, "-of", "json", src], data)
    decode, samples, _ = run(arm / "ffmpeg", ["-i", src, "-map", "0:a", "-c:a", "pcm_s16le",
                                              "-f", "s16le", "pipe:1"], data)
    return probe, json.loads(stream or "{}"), decode, samples


def shorten_v2(wire):
    def truncate(stsd):
        rows = list(boxes(stsd, 8, len(stsd)))
        (tag, _, start, end), = rows
        body = stsd[start:end]
        assert body[8:10] == b"\0\2"
        return box(b"stsd", stsd[:8] + box(tag, body[:28]))
    result, changed = rewrite(wire, (b"moov", b"trak", b"mdia", b"minf", b"stbl", b"stsd"), truncate)
    assert changed == 1
    return result


def check(stock, checked, out):
    assert imports(stock) == {unit: [] for unit in PROCEDURES}
    called = imports(checked)
    assert called == {unit: list(roots) for unit, roots in PROCEDURES.items()}, called
    cases = {}
    plans = (("s16le", 44100, "mp4", "FR+FL", (b"chnl", b"pcmC")),
             ("s24be", 96000, "mp4", "stereo", (b"chnl", b"pcmC", b"srat")),
             ("f32le", 44100, "mp4", "stereo", (b"chnl", b"pcmC")),
             ("s16le", 44100, "mov", "stereo", (b"sowt",)),
             ("s24le", 44100, "mov", "stereo", (b"wave", b"enda")),
             ("s24le", 96000, "mov", "stereo", (b"lpcm",)))
    for kind, hz, fmt, layout, atoms in plans:
        label = f"{fmt}-{kind}-{hz}"
        values = [(j * 113) % 32768 - 16384 for j in range(514)]
        if kind.startswith("f"):
            raw = struct.pack("<" + "f" * len(values), *(v / 32768 for v in values))
        else:
            width = int(kind[1:-2]) // 8
            order = "little" if kind.endswith("le") else "big"
            raw = b"".join((v << (8 * (width - 2))).to_bytes(width, order, signed=True) for v in values)
        movies = [mux(arm, out / f"{label}-{name}.{fmt}", kind, hz, fmt, layout, raw)
                  for name, arm in (("stock", stock), ("checked", checked))]
        assert movies[0] == movies[1] and all(atom in movies[0] for atom in atoms), label
        cases[label] = movies[0]
        if b"enda" in atoms:
            pos = movies[0].index(b"enda") - 4
            cases["short-enda"] = movies[0][:pos] + struct.pack(">I", 9) + movies[0][pos + 4:]
        if b"lpcm" in atoms:
            cases["short-v2-description"] = shorten_v2(movies[0])
        if b"chnl" in atoms:
            pos = movies[0].index(b"chnl") + 4
            cases["unsupported-chnl-version"] = movies[0][:pos] + b"\1" + movies[0][pos + 1:]
    results = {}
    for name, wire in cases.items():
        path = out / (name + ".mov")
        path.write_bytes(wire)
        results[name] = {}
        for mode in ("file", "pipe"):
            stock_view = observe(stock, path, wire, mode == "pipe")
            assert stock_view == observe(checked, path, wire, mode == "pipe"), (name, mode)
            probe, records, decode, pcm = stock_view
            if name.startswith(("mov-", "mp4-")) and mode == "file":
                assert (probe, decode, len(pcm)) == (0, 0, 1028), name
            results[name][mode] = [probe, len(records.get("packets", [])), decode, len(pcm)]
    return dict(imports=called, cases=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(check(args.stock.resolve(), args.checked.resolve(), Path(temp)), indent=2))
