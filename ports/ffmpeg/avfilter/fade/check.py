"""Compare registered FFmpeg afade/acrossfade PCM, frame boundaries and timestamps."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import random
import struct
import subprocess
import tempfile


CURVES = ("nofade tri qsin esin hsin log ipar qua cub squ cbr par exp iqsin ihsin "
          "dese desi losi sinc isinc quat quatr qsin2 hsin2").split()
FORMATS = {"s16": ("s16le", "h"), "s32": ("s32le", "i"),
           "flt": ("f32le", "f"), "dbl": ("f64le", "d")}
RATE = 8000


@dataclass(frozen=True)
class Case:
    name: str
    format: str
    lengths: tuple
    filter: str
    expected: int
    channels: int = 2
    frames: int = 7
    before: str = ""
    shared: bool = False
    specials: bool = False
    forced_format: str = ""


def afade(name, fmt, options, **settings):
    return Case(name, fmt, (83,), "afade" + options, 83, **settings)


def cross(name, fmt, lengths, window, overlap, curves=("tri", "tri"), **settings):
    # An intermediate short clip reserves half its samples for the following fade.
    length, available = sum(lengths), lengths[0]
    for index, following in enumerate(lengths[1:], 1):
        room = following // 2 if index + 1 < len(lengths) else following
        mixed = min(window, available, room) if overlap else 0
        length -= mixed
        available = following - mixed
    filt = (f"acrossfade=n={len(lengths)}:ns={window}:o={overlap}"
            f":c1={curves[0]}:c2={curves[1]}")
    return Case(name, fmt, lengths, filt, length, **settings)


def cases():
    for index, shape in enumerate(CURVES):
        for direction in ("in", "out"):
            yield afade(f"{direction}/{shape}", "dblp" if index % 2 else "dbl",
                        f"=t={direction}:ss=15:ns=32:c={shape}:silence=.125:unity=.875")
        pair = shape, CURVES[(index + 7) % len(CURVES)]
        yield cross(f"mix/{pair[0]}-{pair[1]}", "dblp", (47, 38), 19, 1, pair)
    for fmt in FORMATS:
        for layout in (fmt, fmt + "p"):
            yield afade(f"shared/{layout}", layout, "=ss=19:ns=25:c=hsin", shared=True)
            for overlap in (0, 1):
                yield cross(f"layout/{layout}/{overlap}", layout, (49, 31), 13, overlap,
                            ("sinc", "qsin"))
    for overlap in (0, 1):
        for lengths in ((29,), (41, 7), (4, 37), (16, 16), (37, 9, 31),
                        (21, 1, 8, 37), (0, 29), (29, 0), (31, 0, 19), (0, 0)):
            yield cross(f"endpoints/{overlap}/{lengths}", "s16p", lengths, 16, overlap)
    for fmt in ("flt", "dblp"):
        yield afade(f"ieee/{fmt}", fmt, "=ss=15:ns=24:silence=.25:unity=.75", specials=True)
        yield cross(f"ieee/mix/{fmt}", fmt, (41, 31), 23, 1, specials=True)
    for fmt in ("s16p", "s32"):
        yield cross(f"full-scale/mix/{fmt}", fmt, (64, 64), 64, 1,
                    ("nofade", "nofade"), specials=True)
    yield afade("silence/boundary", "s32p", "=t=out:ss=16:ns=16", frames=8)
    yield afade("time/offset", "flt", "=t=out:st=0.003:d=0.0025", before="asetpts=PTS+9,")
    yield afade("time/discontinuous", "dbl", "=ss=5:ns=24", before="asetpts=PTS*2-13,")
    yield afade("time/subsample", "dbl", "=st=0.000250:d=0.000001")
    # The duration option stores whole microseconds; 1937 us rounds to 15 samples.
    yield Case("mix/duration", "fltp", (31, 17), "acrossfade=d=0.0019375:c1=tri:c2=qsin", 33)
    yield afade("timeline", "s16", "=t=in:ss=8:ns=48:enable='not(between(n,2,5))'")
    yield afade("extended-planes", "fltp", "=t=out:ss=3:ns=54:c=iqsin", channels=10)
    yield afade("direct-format/s32", "s32", "=ns=41", forced_format="s32")
    yield afade("command/control", "dbl", "@live=ss=3:ns=40", frames=8)
    yield afade("command/updated", "dbl", "@live=ss=3:ns=40", frames=8,
                before="asendcmd=c='0.002 afade@live unity 0.1875;0.004 afade@live d 0.001875',")


def pcm(code, count, channels, seed, specials):
    rng = random.Random(seed)
    width = struct.calcsize(code)
    data = bytearray()
    for n in range(count * channels):
        if code in ("f", "d"):
            # Write special IEEE encodings as bytes so Python never quiets a signaling NaN.
            if specials and n % 9 == 0:
                sign = 1 << (8 * width - 1)
                fraction = 23 if code == "f" else 52
                inf = sign - (1 << fraction)
                bits = (sign, 1, sign | 1, inf, sign | inf, inf | 3,
                        inf | (1 << (fraction - 1)) | 13)[(n // 9 + seed) % 7]
                data.extend(bits.to_bytes(width, "little"))
                continue
            value = rng.uniform(-0.8, 0.8)
        elif specials and n % 4 < 2:
            limit = 1 << (8 * width - 1)
            value = limit - 1 if n % 4 == 0 else -limit
        else:
            limit = 1 << (8 * width - 2)
            value = rng.randrange(-limit, limit)
        data.extend(struct.pack("<" + code, value))
    return bytes(data)


def render(exe, case, directory):
    raw, code = FORMATS[case.format.removesuffix("p")]
    args = [exe, "-v", "error", "-nostdin", "-y", "-filter_complex_threads", "1"]
    conversion = f"aformat=sample_fmts={case.format}"
    if case.forced_format:
        args.append("-noauto_conversion_filters")
        conversion = f"aresample=osf={case.forced_format}"
    stages, labels = [], []
    for i, length in enumerate(case.lengths):
        data = pcm(code, length, case.channels, 107 + i, case.specials)
        path = directory / f"input{i}"
        path.write_bytes(data)
        args.extend(("-f", raw, "-ar", str(RATE), "-ac", str(case.channels), "-i", path))
        label = f"[in{i}]"
        stages.append(f"[{i}:a]{conversion},asetnsamples=n={case.frames}:p=0{label}")
        labels.append(label)
    if case.shared:
        # Queue the untouched copy until EOF and verify that fading never modified it.
        stages.extend(("[in0]asplit[process][copy]", "[copy]asetnsamples=n=255:p=0[original]"))
        labels = ["[process]"]
    stages.append("".join(labels) + case.before + case.filter + ",asplit[raw][crc]")
    args.extend(("-filter_complex", ";".join(stages)))
    def output(label, muxer, destination):
        args.extend(("-map", label, "-c:a", "pcm_" + raw, "-enc_time_base:a", "filter",
                     "-bitexact", "-f", muxer, destination))
    output("[raw]", raw, "pipe:1")
    crc = directory / "framecrc"
    output("[crc]", "framecrc", crc)
    if case.shared:
        output("[original]", raw, directory / "original")
    proc = subprocess.run(args, capture_output=True)
    if case.expected < 0:
        if proc.returncode == 0 or proc.stdout:
            raise ValueError(f"{case.name}: accepted invalid graph")
        if case.forced_format and b"common format" not in proc.stderr:
            raise ValueError(f"{case.name}: unexpected negotiation error: {proc.stderr.decode()}")
        return proc.returncode, b""
    if proc.returncode:
        raise ValueError(f"{case.name}: {exe} exited {proc.returncode}: {proc.stderr.decode()}")
    expected_bytes = case.expected * case.channels * struct.calcsize(code)
    if len(proc.stdout) != expected_bytes:
        raise ValueError(f"{case.name}: {len(proc.stdout)} PCM bytes, expected {expected_bytes}")
    if case.shared and (directory / "original").read_bytes() != data:
        raise ValueError(f"{case.name}: original branch changed")
    records = crc.read_bytes()
    if case.expected and not any(row.startswith(b"0,") for row in records.splitlines()):
        raise ValueError(f"{case.name}: missing frame records")
    return proc.stdout, records


def check(stock, selected):
    count = frames = 0
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        for case in cases():
            expected = render(stock, case, directory)
            actual = render(selected, case, directory)
            for what, left, right in zip(("PCM", "FRAMECRC"), expected, actual):
                if left != right:
                    offset = next((i for i, (a, b) in enumerate(zip(left, right)) if a != b),
                                  min(len(left), len(right)))
                    raise ValueError(f"{case.name}: {what} mismatch at byte {offset}, "
                                     f"stock={left[offset:offset+12].hex()}, vive={right[offset:offset+12].hex()}")
            if case.name == "command/control":
                control = actual[0]
            if case.name == "command/updated" and actual[0] == control:
                raise ValueError("runtime commands did not change the samples")
            frames += sum(row.startswith(b"0,") for row in actual[1].splitlines())
            count += 1
        invalid = (
            Case("bad curve", "s16", (17,), "afade=c=unknown", -1),
            Case("fade window overflow", "s16", (17,), "afade=ss=9223372036854775807:ns=2", -1),
            Case("empty fade window", "s16", (17, 9), "acrossfade=ns=0", -1),
            Case("afade unsupported PCM", "s16", (17,), "afade", -1, forced_format="u8"),
            Case("acrossfade unsupported PCM", "s16", (17, 9), "acrossfade=ns=4", -1,
                 forced_format="u8"),
        )
        for case in invalid:
            if render(stock, case, directory) != render(selected, case, directory):
                raise ValueError(f"{case.name}: different refusal status")
    print(f"{count} matching PCM streams, {frames} matching frame records, {len(invalid)} matching refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--api", action="store_true", help="compare retained inputs in all four FP rounding modes")
    binaries = parser.parse_args()
    check(binaries.stock, binaries.selected)
    if binaries.api:
        from avfilter.linked_tests import compare_linked_output
        compare_linked_output(binaries.stock, binaries.selected, Path(__file__).with_name("check_rounding.c"),
                              4 * len(CURVES) * 139 * (2 + 4 + 4 + 8))
        print("384 retained-frame comparisons matched across 24 curves, 4 sample types and 4 rounding modes")
