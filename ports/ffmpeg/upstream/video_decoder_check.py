"""Common packet tape and retained-frame differential for registered video decoders."""
from dataclasses import dataclass
import filecmp
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from .avclient import client_link

CLIENT = (HERE.parents[2] / "benchmarks/studies/ffmpeg/reservation_products/video/vp6/registered.c")


def client(build, out, *, options=HERE / "video_decoder_options.h"):
    link = client_link(build)
    i = link.index("ffprobe_g")
    link[i:i + 1] = [out, "-std=c11", "-I", build, "-I", (build / "src").resolve(),
                     "-include", options, CLIENT]
    subprocess.run(link, cwd=build, check=True)
    return out


@dataclass
class Tape:
    header: bytes
    packets: list

    @classmethod
    def read(cls, path):
        data = path.read_bytes()
        pos = 16 + struct.unpack_from("<I", data, 12)[0]
        hdr = data[:pos]
        packets = []
        while pos < len(data):
            n, flags = struct.unpack_from("<II", data, pos)
            pos += 8
            packets.append((flags, data[pos:pos + n]))
            pos += n
        return cls(hdr, packets)

    def write(self, path, packets):
        with path.open("wb") as f:
            f.write(self.header)
            for flags, data in packets:
                f.write(struct.pack("<II", len(data), flags))
                f.write(data)
        return path


def run(client_exe, tape, path, skip, max_pixels, count, flush, fault, options):
    args = [client_exe, "decode", tape, str(skip), str(max_pixels), str(count), str(flush)]
    with path.open("wb") as out:
        p = subprocess.run(args, stdout=out, stderr=subprocess.PIPE,
                           env=dict(os.environ, VP6_DENY_FRAME=str(fault), **options))
    p.check_returncode()
    return re.sub(rb" @ (?:0x)?[0-9a-fA-F]+\]", b" @ ...]", p.stderr)


def compare(label, exe, tape, work, *, count, skip=0, max_pixels=0, flush=-1, fault=0,
            refusal=False, **options):
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        outs = [Path(tmp) / name for name in ("baseline", "checked")]
        traces = [run(program, tape, path, skip, max_pixels, count, flush, fault, options)
                  for program, path in zip(exe, outs)]
        for i, trace in enumerate(traces):
            (work / f"{label}.{'baseline' if i == 0 else 'checked'}.log").write_bytes(trace)
        if traces[0] != traces[1] or not filecmp.cmp(*outs, shallow=False):
            raise ValueError(f"{label}: raw pixels or decode events differ; see {work}")
        summary = traces[0].decode().splitlines()[-1]
        fields = {key: int(val) for key, val in re.findall(r"(\w+)=(-?\d+)", summary)}
        if fields["changed"] or not fields["frames"] or (refusal and not fields["errors"]):
            raise ValueError(f"{label}: {summary}")
        return {"case": label, "bytes": outs[0].stat().st_size, **fields}


