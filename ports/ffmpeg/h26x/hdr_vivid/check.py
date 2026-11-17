"""Compare FFmpeg's HDR Vivid parser, including writes before a malformed payload is refused."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import random
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def payload(code, tones, saturation, seed):
    """Encode distinct rational numerators in each syntax branch."""
    rng = random.Random(seed)
    fields = []
    def write(width, value=None):
        fields.append(format(rng.randrange(1 << width) if value is None else value, f"0{width}b"))
    write(8, code)
    for _ in range(4):
        write(12)
    write(1, bool(tones))
    if tones:
        write(1, len(tones) - 1)
    for base, modes in tones:
        write(12)
        write(1, base)
        if base:
            for width in (14, 6, 10, 10, 6, 2, 2, 4, 3, 7):
                write(width)
        write(1, bool(modes))
        if modes:
            write(1, len(modes) - 1)
        for mode in modes:
            write(2, mode)
            if mode in (0, 2):
                write(8)
            for width in (12, 10, 10, 8):
                write(width)
    write(1, saturation is not None)
    if saturation is not None:
        write(3, saturation)
        for _ in range(saturation):
            write(8)
    bits = "".join(fields)
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, "big")


@dataclass(frozen=True)
class Case:
    name: str
    data: bytes
    logical: int
    prior: tuple = (0, 0, 0)
    padding: int = 0
    flags: int = 1
    fill: int = 0x5a

    def wire(self):
        return struct.pack(">BBbbbB2xiI", self.flags, self.fill, *self.prior,
                           self.padding, self.logical, len(self.data)) + self.data


def cases():
    for version in range(256):
        data = payload(version, (), None, version)
        yield Case(f"start/{version}", data, len(data))
    all_tones = [(), ((0, ()),), ((1, ()),), ((0, (0,)),), ((1, (1, 2)),),
                 ((1, (2, 3)), (0, (0, 1))), ((0, (3,)), (1, (2, 0)))]
    for idx, tones in enumerate(all_tones):
        for count in (None, 0, 1, 7):
            data = payload(1 + idx, tones, count, idx)
            for prefix in range(len(data) + 1):
                for prior in ((0, 0, 0), (1, 2, 7), (2, 1, 1), (-1, -1, -1)):
                    yield Case(f"trunc/{idx}/{count}/{prefix}/{prior}", data[:prefix], prefix, prior)
                # Declared bits can end inside a series of reads. The pinned
                # bitreader can see bytes later in the containing allocation.
                yield Case(f"visible tail/{idx}/{count}/{prefix}", data, prefix, padding=0xa7)
            yield Case("reuse decoded metadata", data, len(data), flags=0)
    for flags, logical in ((3, 0), (7, -1), (5, 2), (1, -1), (1, 0x7fffffff)):
        yield Case("null output/input or invalid declared size", b"\x01\x00", logical, flags=flags)


def probe(build, wire):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk", "hdr-vivid-probe"],
                   cwd=build, check=True)
    return subprocess.check_output([build / "hdr-vivid-probe"], input=wire)


def check(stock, vive, sample):
    suite = list(cases())
    wire = b"".join(case.wire() for case in suite)
    old, new = probe(stock, wire), probe(vive, wire)
    stride = 8 + struct.unpack_from(">I", old, 4)[0]
    if len(old) != len(suite) * stride or len(new) != len(old):
        raise AssertionError("incomplete parser snapshots")
    statuses = Counter()
    for i, case in enumerate(suite):
        a, b = old[i*stride:(i+1)*stride], new[i*stride:(i+1)*stride]
        if a != b:
            where = next(j for j in range(stride) if a[j] != b[j])
            raise AssertionError(f"{case.name}, {case.data.hex()}, difference at {where}: "
                                 f"stock {a[where:where+8].hex()}, Surface {b[where:where+8].hex()}")
        statuses[struct.unpack_from(">i", a)[0]] += 1
    result = {"direct_return_codes": dict(statuses)}
    imports = subprocess.check_output(["nm", "-u", vive / "libavcodec/dynamic_hdr_vivid.o"], text=True)
    if "vive_hdr_vivid_t35" not in imports:
        raise AssertionError("registered parser does not call the checked worker")
    if sample:
        def outputs(tool, args):
            a, b = [subprocess.check_output([build / tool, "-v", "error", *args]) for build in (stock, vive)]
            if a != b:
                raise AssertionError(f"{tool} differs on {sample}")
            return a
        args = ["-threads", "1", "-f", "hevc", "-i", sample]
        frames = outputs("ffmpeg", [*args, "-c:v", "rawvideo", "-f", "framecrc", "pipe:1"])
        report = json.loads(outputs("ffprobe", [*args, "-show_frames", "-of", "json"]))
        vivid = [entry for frame in report["frames"] for entry in frame.get("side_data_list", [])
                 if "Vivid" in entry["side_data_type"]]
        if not vivid:
            raise AssertionError("no decoded HDR Vivid metadata")
        result["framecrc_frames"] = sum(line.startswith(b"0,") for line in frames.splitlines())
        result["vivid_side_data"] = len(vivid)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    p.add_argument("--sample", type=Path)
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    result = check(a.stock.resolve(), a.vive.resolve(), a.sample)
    print(json.dumps(result))
    if a.report:
        a.report.write_text(json.dumps(result, indent=2) + "\n")
