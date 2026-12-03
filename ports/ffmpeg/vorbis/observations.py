"""Locate differences in Vorbis products and shorten their media inputs."""
import io
import json
from pathlib import Path
import struct
import wave

from core.tools.observations import Difference, first_difference
from ports.ffmpeg.ogg.pages import packets, split


def _framehash(path):
    headers, frames = {}, []
    for line in path.read_text().splitlines():
        if line.startswith("#"):
            key, sep, value = line[1:].partition(":")
            if sep:
                headers[key] = value.strip()
        else:
            stream, dts, pts, duration, size, digest = line.split(",", 5)
            frames.append(dict(stream=int(stream), dts=dts.strip(), pts=pts.strip(),
                               duration=int(duration), size=int(size), hash=digest.strip()))
    return {"headers": headers, "frames": frames}


def _parser_trace(path):
    modes, setup = {}, {}
    packet_bytes = {}
    for line in path.read_text().splitlines():
        tag, *numbers = line.split()
        values = map(int, numbers)
        if tag == "modes":
            count, pad, accepted = values
            packet_bytes = {}
            modes.setdefault(count, {"pad": {}})["pad"][pad] = {
                "parser_accepted": accepted, "packet_byte": packet_bytes,
            }
        elif tag == "setup":
            size, accepted, status = values
            setup[size] = {"parser_accepted": accepted, "decoder_status": status}
        else:
            flagged, flags, plain = values
            packet_bytes[int(tag)] = {"flagged_duration": flagged, "flags": flags, "plain_duration": plain}
    return {"modes": modes, "extradata_size": setup}


def _ogg(path):
    wire = path.read_bytes()
    payload = packets(wire)
    headers = dict(zip(("identification", "comment", "setup"), payload))
    pages = []
    for page in split(wire):
        version, flags, granule, serial, sequence, crc, size = struct.unpack_from("<BBqIIIB", page, 4)
        pages.append(dict(version=version, flags=flags, granule=granule, serial=serial,
                          sequence=sequence, lacing=page[27:27 + size], crc=crc))
    # A payload change also changes the preceding page CRC. Prefer the payload.
    audio = [{"payload": packet} for packet in payload]
    return {"headers": headers, "packets": audio, "pages": pages}


def _sample_location(path, offset):
    # pcm_f32le framehash duration is in samples per channel.
    sibling = path.with_suffix(".frames")
    if sibling.exists():
        pos = offset
        for index, frame in enumerate(_framehash(sibling)["frames"]):
            if pos < frame["size"]:
                channels = frame["size"] // (4 * frame["duration"])
                sample, channel = divmod(pos // 4, channels)
                return ("frames", index, "samples", sample, "channels", channel)
            pos -= frame["size"]
    return ("interleaved_samples", offset // 4)


def _word_difference(stock, checked, location, byte_offset, width):
    def word(path):
        with path.open("rb") as file:
            file.seek(byte_offset // width * width)
            return file.read(width)

    expected, actual = word(stock), word(checked)
    path = (stock.name, *location)
    if len(expected) != len(actual):
        return Difference(path, len(expected), len(actual), "length")
    return Difference(path, "0x" + expected[::-1].hex(), "0x" + actual[::-1].hex())


_OBSERVATIONS = {
    ".trace": _parser_trace,
    ".frames": _framehash,
    ".ogg": _ogg,
    ".json": lambda path: json.loads(path.read_bytes()),
}


def describe(stock: Path, checked: Path, byte_offset: int) -> Difference:
    """Describe an established byte mismatch, using the stock frame layout."""
    try:
        if stock.suffix == ".f32le":
            layout = stock if byte_offset < stock.stat().st_size else checked
            location = _sample_location(layout, byte_offset)
            return _word_difference(stock, checked, location, byte_offset, 4)
        observe = _OBSERVATIONS.get(stock.suffix)
        if observe:
            delta = first_difference(observe(stock), observe(checked), (stock.name,))
            if delta:
                return delta
    except (ValueError, ZeroDivisionError, AssertionError):
        # A malformed product can still be diagnosed by its original bytes.
        pass
    return _word_difference(stock, checked, ("bytes", byte_offset), byte_offset, 1)


def first_different_byte(left, right):
    with left.open("rb") as a, right.open("rb") as b:
        offset = 0
        while True:
            x, y = a.read(1 << 20), b.read(1 << 20)
            if x != y:
                at = next((i for i, (vx, vy) in enumerate(zip(x, y)) if vx != vy), min(len(x), len(y)))
                return offset + at
            if not x:
                return None
            offset += len(x)


def compare_product(stock, checked, name, statuses):
    left, right = (p / "products" / name for p in (stock, checked))
    sizes = [p.stat().st_size if p.exists() else None for p in (left, right)]
    row = {"equal": False, "bytes": sizes}
    if None not in statuses and statuses[0] != statuses[1]:
        diff = Difference((name, "status"), *statuses, kind="exit")
    elif None in sizes:
        diff = Difference((name, "size"), *sizes)
    elif (offset := first_different_byte(left, right)) is not None:
        row["first_different_byte"] = offset
        diff = describe(left, right, offset)
    else:
        row["equal"] = True
        return row, None
    row["first_difference"] = diff.as_dict()
    return row, diff


def shorter_lengths(length):
    # Try deleting half of the remaining suffix, then a quarter, down to one unit.
    step = length // 2
    while step:
        yield length - step
        step //= 2


def prefixes(options, data):
    """Shorten WAV on sample frames and Ogg on complete packets at page ends."""
    if options["operation"] in ("encode", "quality"):
        with wave.open(io.BytesIO(data), "rb") as source:
            for count in shorter_lengths(source.getnframes()):
                destination = io.BytesIO()
                with wave.open(destination, "wb") as target:
                    target.setparams(source.getparams())
                    source.rewind()
                    target.writeframes(source.readframes(count))
                yield destination.getvalue()
    else:
        pages = split(data, partial=True)
        ends = [i for i, p in enumerate(pages, 1) if p[26] and p[26 + p[26]] < 255]
        if ends:
            complete = b"".join(pages[:ends[-1]])
            if len(complete) < len(data):
                yield complete
        for count in shorter_lengths(len(ends)):
            yield b"".join(pages[:ends[count - 1]])
