"""Compare native DTS/HD burst state, complete payloads and registered FFmpeg encapsulation."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upstream"))
from avclient import client_link

MEDIA = ("dts/dts_es.dts", "dts/master_audio_7.1_24bit.dts", "dts/dtsx_7.1.4_24bit.dts", "dts/dts.ts")


def check(stock, library, ffmpeg, samples, out):
    out.mkdir(exist_ok=True, parents=True)
    source = (stock / "src/libavformat/spdifenc.c").resolve()
    original = source.read_text()
    left = original.index("static int spdif_dts4_subtype(")
    right = original.index("static const enum IEC61937DataType mpeg_data_type", left)
    selected = original[:left] + '#include "dts_host.h"\n' + original[right:]
    goal = "libavformat/spdifenc.o"
    lines = subprocess.check_output(["make", "-snB", "V=1", goal], cwd=stock, text=True).splitlines()
    recipe = shlex.split(next(line for line in lines if " -o " + goal + " " in line))
    results = []
    for tag, body, objects in (("stock", original, ()), ("surface", selected, (library,))):
        unit = out / (tag + ".c")
        unit.write_text(body + '\n#include "dts_probe.c"\n')
        obj = unit.with_suffix(".o")
        cc = recipe.copy()
        for flag, value in (("-MT", obj), ("-MF", obj.with_suffix(".d")), ("-o", obj)):
            cc[cc.index(flag) + 1] = value
        cc[1:1] = ["-I", source.parent, "-I", HERE]
        cc[-1] = unit
        subprocess.run(cc, cwd=stock, check=True)
        exe = out / tag
        command = client_link(stock)
        at = command.index("ffprobe_g")
        command[at:at + 1] = [exe, obj, *objects]
        subprocess.run(command, cwd=stock, check=True)
        results.append(subprocess.check_output([exe]))
    if results[0] != results[1]:
        for name, trace in zip(("stock", "surface"), results): (out / (name + ".trace")).write_bytes(trace)
        first = next((i for i, z in enumerate(zip(*results)) if z[0] != z[1]), min(map(len, results)))
        raise ValueError(f"first burst-state difference at byte {first}")
    counts = results[0].rsplit(b"\nsummary ", 1)[1].split()
    print("%d original DTS header histories, %d diagnostics and %d complete HD payloads matched" %
          tuple(map(int, counts)))
    subprocess.run([out / "surface", "truncated"], stdout=subprocess.DEVNULL, check=True)
    total = good = rejected = 0
    for path in MEDIA:
        source = samples / path
        if not source.is_file(): raise FileNotFoundError(source)
        for rate in (0, 48000, 192000, 768000):
            for endian in ([], ["-spdif_flags", "+be"]):
                args = ["-v", "error", "-fflags", "+bitexact", "-i", source, "-map", "0:a:0",
                        "-c:a", "copy", "-f", "spdif", "-dtshd_rate", str(rate),
                        "-dtshd_fallback_time", "1", *endian, "pipe:1"]
                with tempfile.TemporaryFile(dir=out) as stock_bytes, tempfile.TemporaryFile(dir=out) as vive_bytes:
                    with subprocess.Popen([stock / "ffmpeg", *args], stdout=stock_bytes, stderr=subprocess.PIPE) as baseline:
                        candidate = subprocess.run([ffmpeg, *args], stdout=vive_bytes, stderr=subprocess.PIPE)
                        _, diagnostic = baseline.communicate()
                    if baseline.returncode != candidate.returncode:
                        raise ValueError((path, rate, endian, baseline.returncode, candidate.returncode,
                                          diagnostic[-300:], candidate.stderr[-300:]))
                    if baseline.returncode:
                        rejected += 1
                    else:
                        assert stock_bytes.tell(), (path, rate, endian)
                        good += 1
                    total += stock_bytes.tell()
                    stock_bytes.seek(0)
                    vive_bytes.seek(0)
                    while chunk := stock_bytes.read(1024 * 1024):
                        if chunk != vive_bytes.read(len(chunk)):
                            raise ValueError((path, rate, endian, "differing media payload"))
                    if vive_bytes.read(1): raise ValueError((path, rate, endian, "trailing media data"))
    print(f"{len(MEDIA)} original FATE files, {good} complete mux outputs, {rejected} matching refusals, {total} identical bytes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "library", "ffmpeg"): p.add_argument(arg, type=Path)
    for arg in ("out", "samples"): p.add_argument("--" + arg, required=True, type=Path)
    a = p.parse_args()
    check(*(getattr(a, n).resolve() for n in ("stock", "library", "ffmpeg", "samples", "out")))
