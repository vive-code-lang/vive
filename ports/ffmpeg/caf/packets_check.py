"""Compare CAF packet tables, input packets and seeks with a pristine FFmpeg build."""
import argparse
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upstream"))
from avclient import client_link


def probe(build, target, *, unit=None, objects=()):
    src = (build / "src").resolve()
    unit = unit or src / "libavformat/cafdec.c"
    name = "libavformat/cafdec.o"
    lines = subprocess.check_output(["make", "-snB", "V=1", name], cwd=build, text=True).splitlines()
    command, = (shlex.split(line) for line in lines if f" -o {name} " in line)
    obj = target.with_suffix(".o")
    for i, arg in enumerate(command):
        if arg.endswith("/cafdec.c"):
            command[i] = HERE / "packets_probe.c"
        elif arg.endswith("/cafdec.d"):
            command[i] = obj.with_suffix(".d")
    command[command.index("-o") + 1] = obj
    command[1:1] = [f'-DCAF_DEMUX_UNIT="{unit}"', "-I", src / "libavformat", "-I", HERE]
    subprocess.run(command, cwd=build, check=True)
    link = client_link(build)
    at = link.index("ffprobe_g")
    link[at:at + 1] = [target, obj, *objects]
    subprocess.run(link, cwd=build, check=True)
    return target


def compare(clients, args, output, label):
    traces = [subprocess.check_output([client, *args]) for client in clients]
    if traces[0] != traces[1]:
        for name, trace in zip(("stock", "surface"), traces):
            (output / (label + "-" + name + ".trace")).write_bytes(trace)
        at = next((i for i, pair in enumerate(zip(*traces)) if pair[0] != pair[1]),
                  min(map(len, traces)))
        raise ValueError(f"{label} differs at byte {at}; traces in {output}")
    return traces[0]


def histories(clients, stock, out):
    trace = compare(clients, (), out, "callbacks")
    cases = [len(re.findall(rb"^" + tag + rb" ", trace, re.MULTILINE))
             for tag in (b"T", b"P", b"S")]
    waveform = b"".join(struct.pack("<h", (i * 301 % 65536) - 32768) for i in range(25069))
    media = []
    for codec in ("alac", "flac"):
        path = out / (codec + ".caf")
        cmd = [stock / "ffmpeg", "-v", "error", "-y", "-f", "s16le", "-ar", "44100", "-ac", "1",
               "-i", "pipe:0", "-c:a", codec, "-flags", "+bitexact", "-fflags", "+bitexact",
               "-strict", "experimental", "-f", "caf", path]
        subprocess.run(cmd, check=True, input=waveform)
        public = compare(clients, (path,), out, codec)
        entries = len(re.findall(rb"^index ", public, re.MULTILINE))
        requests = len(re.findall(rb"^seek ", public, re.MULTILINE))
        assert entries > 1 and requests == entries * 8, (codec, entries, requests)
        media.append(f"{codec} ({entries} index entries, {requests} public seeks)")
    print(f"{cases[0]} packet tables, {cases[1]} packet histories and {cases[2]} callback seeks matched; "
          + ", ".join(media))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    stock = args.stock.resolve()
    clients = [probe(build, out / name) for name, build in
               (("stock-packets", stock), ("surface-packets", args.candidate.resolve()))]
    histories(clients, stock, out)


if __name__ == "__main__":
    main()
