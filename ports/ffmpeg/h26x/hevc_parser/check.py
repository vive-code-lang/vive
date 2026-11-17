"""Compare HEVC parser calls, decoded frames and signed picture-order counts with stock."""
import argparse
import itertools
import json
from pathlib import Path
import re
import struct
import subprocess


HERE = Path(__file__).resolve().parent
FIELDS = ("length used emitted pict_type repeat key structure field_order poc width height "
          "coded_width coded_height format profile level rate_num rate_den pts dts "
          "frame_offset next_frame_offset cur_offset pos duration").split()
START = re.compile(b"\x00\x00(?:\x00)?\x01")


def nal(kind, payload, layer=0):
    head = ((kind << 9) | (layer << 3) | 1).to_bytes(2, "big")
    return b"\0\0\1" + head + payload


def units(packet):
    starts = list(START.finditer(packet))
    return [packet[m.end():n.start() if n else len(packet)]
            for m, n in zip(starts, [*starts[1:], None])]


def chunks(data, widths):
    at = 0
    for width in itertools.cycle(widths):
        if at >= len(data):
            break
        yield data[at:at + width]
        at += width


def fragmented_headers(stream):
    # The parser decides a boundary from the prefix, NAL header and first
    # payload byte. Split each of these bytes even in a large coded picture.
    starts = list(START.finditer(stream))
    cursor = 0
    for match, following in zip(starts, [*starts[1:], None]):
        if cursor < match.start():
            yield stream[cursor:match.start()]
        end = following.start() if following else len(stream)
        for i in range(match.start(), min(match.end() + 3, end)):
            yield stream[i:i + 1]
            cursor = i + 1
    if cursor < len(stream):
        yield stream[cursor:]


def wire(parts):
    return b"".join(struct.pack(">I", len(part)) + part for part in parts)


def observations(output):
    at = 0
    while at < len(output):
        end = output.index(b"\n", at)
        state = dict(zip(FIELDS, map(int, output[at:end].split()), strict=True))
        at = end + 1
        end = at + state["emitted"]
        yield state, output[at:end]
        at = end


def clients(stock, vive):
    for build in (stock, vive):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "hevc-parser-client"],
                       cwd=build, check=True)
    return [build / "hevc-parser-client" for build in (stock, vive)]


def compare_parser(commands, name, parts, *, complete=False, extra=b""):
    request = wire([extra, *parts, b"", b""])
    outputs = [subprocess.run([c, "complete" if complete else "split"], input=request,
                              capture_output=True, check=True) for c in commands]
    logs = [re.sub(rb" @ 0x[0-9a-fA-F]+\]", b"]", r.stderr) for r in outputs]
    if logs[0] != logs[1]:
        raise AssertionError((name, "diagnostics", *logs))
    packets = calls = 0
    for a, b in zip(observations(outputs[0].stdout), observations(outputs[1].stdout), strict=True):
        if a != b:
            delta = {k: (a[0][k], b[0][k]) for k in FIELDS if a[0][k] != b[0][k]}
            raise AssertionError((name, calls, delta, "payloads match" if a[1] == b[1] else "payloads differ"))
        calls += 1
        packets += bool(a[1])
    return {"name": name, "calls": calls, "packets": packets}


def poc(commands):
    cases = []
    for bits in (4, 5, 8, 12, 16):
        period = 1 << bits
        for previous in (-2 * period - 1, -period, -period // 2, -1, 0, 1, period // 2, period - 1, period + 2):
            tie = (previous + period // 2) % period
            for low in sorted({0, 1, (tie - 1) % period, tie, (tie + 1) % period, period - 1}):
                cases.extend((bits, previous, low, kind) for kind in range(64))
    request = "".join("%d %d %d %d\n" % c for c in cases).encode()
    results = [subprocess.check_output([c, "poc"], input=request).splitlines() for c in commands]
    for case, expected, got in zip(cases, *results, strict=True):
        if expected != got:
            raise AssertionError(("picture order", case, expected, got))
    return len(cases)


def access_units(stock, path):
    # Preserve the demuxer's original access units, including start-code widths.
    metadata = subprocess.check_output([
        stock / "ffprobe", "-v", "error", "-f", "hevc", "-show_packets", "-show_entries",
        "packet=pos,size", "-read_intervals", "%+#4", "-of", "json", path])
    records = json.loads(metadata)["packets"]
    with path.open("rb") as f:
        out = []
        for p in records:
            f.seek(int(p["pos"]))
            out.append(f.read(int(p["size"])))
    return out


def hvcc(parameter_sets, length_size=4):
    # ISO/IEC 14496-15 length-prefixed configuration. The parser reads the
    # in-band parameter sets for its actual profile, dimensions and timing.
    record = bytearray(23)
    record[0], record[21], record[22] = 1, 0xfc | (length_size - 1), len(parameter_sets)
    for kind, data in parameter_sets.items():
        record.extend(bytes([0x80 | kind]) + struct.pack(">HH", 1, len(data)) + data)
    return bytes(record)


def check(stock, vive, samples):
    commands = clients(stock, vive)
    runs, frames = [], {}
    # Exercise NAL dispatch for every type in both the base and an enhancement
    # layer, malformed headers, partial prefixes, dependent and first slices.
    stream = b"".join(nal(kind, bytes([first, 0x80]), layer)
                      for layer in (1, 0) for first in (0, 128) for kind in range(64))
    for widths in ((1,), (2, 7, 3, 31), (len(stream),)):
        runs.append(compare_parser(commands, f"nal-types/{widths}", chunks(stream, widths)))
    runs.append(compare_parser(commands, "complete damaged packets",
                               [b"\x00", b"\x00\x00\x01", nal(19, b"\xff"), nal(35, b"\x80")], complete=True))

    for path in samples:
        packets = access_units(stock, path)
        stream = b"".join(packets)
        runs.append(compare_parser(commands, f"{path.name}/split NAL headers", fragmented_headers(stream)))
        for widths in ((2, 3, 5, 17, 131), (len(stream),)):
            runs.append(compare_parser(commands, f"{path.name}/{widths}", chunks(stream, widths)))
        runs.append(compare_parser(commands, f"{path.name}/complete", packets, complete=True))
        config = {unit[0] >> 1 & 63: unit for pkt in packets for unit in units(pkt)
                  if unit and unit[0] >> 1 & 63 in (32, 33, 34)}
        if set(config) == {32, 33, 34}:
            stripped = [[u for u in units(pkt) if u and u[0] >> 1 & 63 not in config] for pkt in packets]
            annex = [b"".join(b"\0\0\1" + u for u in us) for us in stripped]
            lengths = [b"".join(struct.pack(">I", len(u)) + u for u in us) for us in stripped]
            runs.append(compare_parser(commands, f"{path.name}/Annex B extradata", annex,
                                       complete=True, extra=b"".join(b"\0\0\1" + u for u in config.values())))
            runs.append(compare_parser(commands, f"{path.name}/hvcC extradata", lengths,
                                       complete=True, extra=hvcc(config)))
            # UE(63) names an absent PPS. Other slices name PPS 0 and supply
            # a truncated header, an invalid slice type, or a nonfirst slice.
            damaged = [nal(1, raw) for raw in (b"\x81\x00", b"\x80", b"\xc8", b"\x7f\xff")]
            rerouted = [nal(1, b"\xc0", layer=3), nal(39, b"\x80", layer=2)]
            runs.append(compare_parser(commands, f"{path.name}/damaged and enhancement-layer slices",
                                       [*damaged, *rerouted, *annex], complete=True,
                                       extra=b"".join(b"\0\0\1" + u for u in config.values())))
            for size in (1, 2, 3):
                short = [u[3:] for u in [*damaged, *rerouted]]
                encoded = [len(u).to_bytes(size, "big") + u for u in short]
                runs.append(compare_parser(commands, f"{path.name}/hvcC {size}-byte lengths",
                                           [*encoded, encoded[0][:-1]], complete=True, extra=hvcc(config, size)))
            runs.append(compare_parser(commands, f"{path.name}/in-band recovery after truncated extradata",
                                       packets, complete=True, extra=hvcc(config)[:-1]))
        hashes = [subprocess.check_output([
            build / "ffmpeg", "-v", "error", "-threads", "1", "-f", "hevc", "-i", "pipe:0",
            "-map", "0:v:0", "-bitexact", "-f", "framecrc", "pipe:1"], input=stream) for build in (stock, vive)]
        frames[path.name] = sum(row.startswith(b"0,") for row in hashes[0].splitlines())
        if not frames[path.name] or hashes[0] != hashes[1]:
            raise AssertionError((path.name, "framecrc", *hashes))
    return {"parser": runs, "poc_cases": poc(commands), "framecrc": frames}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    p.add_argument("samples", nargs="+", type=Path, help="raw HEVC FATE bitstreams")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    result = check(args.stock.resolve(), args.vive.resolve(), args.samples)
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(result['parser'])} parser schedules, {result['poc_cases']} POC comparisons, "
          f"{sum(result['framecrc'].values())} decoded frames")
