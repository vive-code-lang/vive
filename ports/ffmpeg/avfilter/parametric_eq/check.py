"""Compare the registered equalizer's double PCM, response pixels, frame records and commands."""
import argparse
from pathlib import Path
import random
import struct
import subprocess
import tempfile


def pcm(channels):
    rng = random.Random(1238 + channels)
    out = bytearray()
    exceptional = (0, 1 << 63, 1, (1 << 63) + 1, 0x7fefffffffffffff,
                   0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000022)
    for i in range(1537):
        for ch in range(channels):
            if 1520 <= i < 1528:
                out.extend(struct.pack("<Q", exceptional[(i - 1520 + ch) % len(exceptional)]))
            else:
                out.extend(struct.pack("<d", rng.uniform(-1.2, 1.2)))
    return bytes(out)


def ffmpeg(exe, scalar, args, data=None):
    flags = ["-cpuflags", "0"] if scalar else []
    with tempfile.TemporaryFile() as diagnostics:
        result = subprocess.run([exe, "-nostdin", "-v", "error", "-filter_threads", "3", "-filter_complex_threads", "3",
                                 *flags, *args, "pipe:1"], input=data, stdout=subprocess.PIPE, stderr=diagnostics)
        diagnostics.seek(0)
        result.stderr = diagnostics.read()
    return result


def same(stock, selected, scalar, args, data=None):
    a, b = (ffmpeg(exe, scalar, args, data) for exe in (stock, selected))
    if a.returncode or b.returncode:
        raise ValueError(f"{args}: {a.returncode} {a.stderr.decode()} / {b.returncode} {b.stderr.decode()}")
    if a.stdout != b.stdout:
        off = next((i for i, pair in enumerate(zip(a.stdout, b.stdout)) if pair[0] != pair[1]),
                   min(len(a.stdout), len(b.stdout)))
        raise ValueError(f"{args}: byte {off} {a.stdout[off:off+8].hex()} vs {b.stdout[off:off+8].hex()}")
    return a.stdout


def check(stock, selected, scalar, fate_src, fate_wav, recording):
    multi = "c0 f=619.125 w=41.25 g=5 t=0|c0 f=1112 w=90 g=-13 t=1|c1 f=1910 w=230 g=3 t=2"
    commands = ("asendcmd=c='0.003 anequalizer change 0|f=919.5|w=220.2|g=0;"
                "0.010 anequalizer change 0|f=903.5|w=67.2|g=-4.75;"
                "0.017 anequalizer change 1|f=1731|w=267|g=6.5',")
    cases = [(params, 2, "", "", 41) for params in
             ("c0 f=0 w=300 g=2", "c1 f=22050 w=513 g=-7 t=1",
              "c1 f=894.5 w=196.1 g=-6 t=2", multi)]
    cases += [(multi, 2, commands, "", 23),
              (multi, 2, "", ":enable='not(between(n,3,9))'", 13),
              ("||c9 f=937 w=198 g=-4 t=19||c-1 f=21 w=33 g=-2|c10 f=500 w=10 g=3|"
               "c9 f=24000 w=150 g=2", 10, "", "", 117),
              ("|".join(["c0 f=99 w=10 g=0"] * 35 + ["c0 f=319 w=91 g=4 t=-19"]), 1, "", "", 79)]
    outputs = records = images = 0
    for params, channels, command, enabled, block in cases:
        data = pcm(channels)
        layout = {1: "mono", 2: "stereo", 10: "5.1.4"}[channels]
        input_flags = ["-f", "f64le", "-ar", "44100", "-ch_layout", layout, "-i", "pipe:0"]
        effect = f"anequalizer=params='{params}'" + enabled
        prefix = f"aformat=dblp,asetnsamples=n={block}:p=0," + command
        for mux in ("f64le", "framecrc"):
            args = [*input_flags, "-af", prefix + effect, "-c:a", "pcm_f64le", "-f", mux]
            output = same(stock, selected, scalar, args, data)
            if mux == "f64le":
                if len(output) != len(data) or output == data:
                    raise ValueError(f"no transformed PCM for {effect}")
                if command:
                    plain = ffmpeg(stock, scalar, [*input_flags, "-af", prefix.replace(command, "") + effect,
                                   "-c:a", "pcm_f64le", "-f", mux], data)
                    if plain.returncode or plain.stdout == output:
                        raise ValueError("runtime command had no effect on the audio")
            else:
                rows = sum(line.startswith(b"0,") for line in output.splitlines())
                if rows != (1537 + block - 1) // block:
                    raise ValueError(f"frame boundaries changed: {rows}")
                records += rows
            outputs += 1
    data = pcm(2)
    inp = ["-f", "f64le", "-ar", "44100", "-ch_layout", "stereo", "-i", "pipe:0"]
    for params in ("", "c-1 f=300 w=10 g=3|c0 f=24000 w=10 g=2|c1 f=200 w=10 g=0"):
        args = [*inp, "-af", f"aformat=dblp,anequalizer=params='{params}'", "-c:a", "pcm_f64le", "-f", "f64le"]
        if same(stock, selected, scalar, args, data) != data:
            raise ValueError("an empty or disabled band list changed the input")
        outputs += 1
    for scale, size, mag, colors, command in (("lin", (67, 29), 35, "yellow|red", ""),
                                             ("log", (128, 63), 24, "0x2299ff|lime", commands),
                                             ("lin", (63, 47), -41, "blue", ""),
                                             ("log", (65, 41), 60, "bad|yellow", ""),
                                             ("lin", (65, 41), 0, "cyan|pink", ""),
                                             ("lin", (1, 1), 60, "blue", "")):
        w, h = size
        graph = (f"aformat=dblp,asetnsamples=n=73:p=0,{command}anequalizer=params='{multi}':curves=1:"
                 f"size={w}x{h}:fscale={scale}:mgain={mag}:colors='{colors}'[a][v];[a]anullsink")
        for mux in ("rawvideo", "framecrc"):
            args = [*inp, "-filter_complex", graph, "-map", "[v]", "-c:v", "rawvideo", "-pix_fmt", "rgba",
                    "-fps_mode", "passthrough", "-enc_time_base", "filter", "-f", mux]
            output = same(stock, selected, scalar, args, data)
            if mux == "rawvideo":
                pixels = w * h * 4
                if len(output) != 22 * pixels or not any(output):
                    raise ValueError(f"missing response image: {graph} ({len(output)} bytes)")
                palettes = {output[i:i+pixels] for i in range(0, len(output), pixels)}
                if command and len(palettes) < 2:
                    raise ValueError("runtime command did not redraw the response")
                images += 22
            else:
                records += sum(line.startswith(b"0,") for line in output.splitlines())
            outputs += 1
    for label, args in (("fields", ["-af", "anequalizer=params='c0 f=35 g=3'"]),
                        ("channel", ["-af", "anequalizer=params='cQ f=30 w=31 g=1'"]),
                        ("packed", ["-af", "anequalizer", "-noauto_conversion_filters"]),
                        ("scale", ["-af", "anequalizer=fscale=22"])):
        both = [ffmpeg(exe, scalar, [*inp, *args, "-c:a", "pcm_f64le", "-f", "f64le"], data)
                for exe in (stock, selected)]
        if not both[0].returncode or both[0].returncode != both[1].returncode or any(r.stdout for r in both):
            raise ValueError(f"mismatched {label} rejection")
    bad_commands = ("0.001 anequalizer change -1|f=700|w=10|g=5;0.005 anequalizer change 0|f=99999|w=10|g=5;"
                    "0.008 anequalizer unknown -;0.011 anequalizer change missing")
    graph = "aformat=dblp,asetnsamples=n=23:p=0,asendcmd=c='" + bad_commands + "',anequalizer=params='c0 f=307 w=95 g=3'"
    args = ["-v", "verbose", *inp, "-af", graph, "-c:a", "pcm_f64le", "-f", "f64le"]
    rejected = [ffmpeg(exe, scalar, args, data) for exe in (stock, selected)]
    for exe, result in zip((stock, selected), rejected):
        responses = [line.split(b"ret:", 1)[1].split(b" res:", 1)[0] for line in result.stderr.splitlines()
                     if b"Command reply for command" in line]
        if result.returncode or responses != [b"Invalid argument"] * 2 + [b"Function not implemented", b"Invalid argument"]:
            raise ValueError(f"unexpected command refusals from {exe}: {responses}")
    plain = same(stock, selected, scalar, [*inp, "-af", "aformat=dblp,anequalizer=params='c0 f=307 w=95 g=3'",
                      "-c:a", "pcm_f64le", "-f", "f64le"], data)
    if any(result.stdout != plain for result in rejected):
        raise ValueError("a refused command changed the audio")
    if recording:
        args = ["-i", recording, "-t", "0.12", "-af", f"aformat=dblp,anequalizer=params='{multi}'",
                "-c:a", "pcm_f64le", "-f", "f64le"]
        media = same(stock, selected, scalar, args, None)
        if not media or not any(media):
            raise ValueError("empty recording output")
        outputs += 1
    print(f"{outputs} identical public outputs, {records} matching frame records, {images} RGBA frames, "
          "4 setup and 4 command refusals")
    if fate_src and fate_wav:
        graph = fate_src / "tests/filtergraphs/anequalizer"
        args = ["-auto_conversion_filters", "-i", fate_wav, "-/filter_complex", graph,
                "-c:a", "pcm_s16le", "-bitexact", "-f", "framecrc"]
        output = same(stock, selected, scalar, args)
        if output != (fate_src / "tests/ref/fate/filter-anequalizer").read_bytes():
            raise ValueError("both binaries differ from the original FATE reference")
        print("matched upstream fate-filter-anequalizer")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("--scalar", action="store_true")
    p.add_argument("--fate-source", type=Path)
    p.add_argument("--fate-wav", type=Path)
    p.add_argument("--recording", type=Path, help="stereo PCM WAV recording")
    a = p.parse_args()
    check(a.stock, a.selected, a.scalar, a.fate_source, a.fate_wav, a.recording)
