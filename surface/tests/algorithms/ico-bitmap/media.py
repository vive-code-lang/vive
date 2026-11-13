"""Small ICO containers with independent expected packet bodies for the registered demuxer."""
from dataclasses import dataclass
from pathlib import Path
import struct
import zlib


@dataclass(frozen=True)
class Image:
    data: bytes
    depth: int
    directory: int
    expected: bytes | None
    refused: bool = False
    short: bool = False


def bitmap(depth, height, directory, colors, offset, output_height, stored):
    # One complete INFOHEADER and patterned bytes representing palette/pixels/mask.
    dib = struct.pack("<IiiHHIIiiII", 40, 2, height, 1, depth, 0, 8, 0, 0, colors, 0)
    tail = bytes((3 * i + 11) % 256 for i in range(32))
    if offset is None:
        return Image(dib + tail, depth, directory, None, refused=True)
    expected = bytearray(dib + tail)
    struct.pack_into("<I", expected, 8, output_height)
    struct.pack_into("<I", expected, 32, stored)
    header = struct.pack("<2sIHHI", b"BM", 14 + len(expected), 0, 0, offset)
    return Image(dib + tail, depth, directory, header + expected)


def png():
    def chunk(name, payload):
        return struct.pack(">I", len(payload)) + name + payload + struct.pack(">I", zlib.crc32(name + payload))
    blob = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 6, 0, 0, 0)) +
            chunk(b"IDAT", zlib.compress(b"\x00\x24\x68\xac\xff")) + chunk(b"IEND", b""))
    return Image(blob, 32, 0, blob)


def histories():
    rgb = bitmap(24, 6, 0, 0, 54, 3, 0)
    inferred = bitmap(4, 7, 0, 0, 118, 3, 16)
    from_directory = bitmap(4, 8, 3, 0, 66, 4, 0)
    override = bitmap(8, 10, 27, 2, 62, 5, 2)
    directory_255 = bitmap(1, 4, 255, 0, 62, 2, 2)
    excessive = bitmap(4, 6, 2, 536870858, None, 0, 0)
    high_bit = bitmap(13, 6, 4, 0xffffffff, None, 0, 0)
    short = Image(rgb.data[:-1], rgb.depth, rgb.directory, None, short=True)
    return {"rgb": [rgb], "default": [inferred], "directory": [from_directory],
            "override": [override], "directory-255": [directory_255], "png": [png()],
            "mixed": [inferred, png(), override], "too-many-colors": [excessive],
            "signed-palette": [high_bit], "short-body": [short], "late-refusal": [rgb, excessive]}


def container(images):
    offset = 6 + 16 * len(images)
    table = bytearray(struct.pack("<HHH", 0, 1, len(images)))
    for img in images:
        size = len(img.data) + int(img.short)
        table.extend(struct.pack("<BBBBHHII", 2, 3, img.directory, 0, 1, img.depth, size, offset))
        offset += size
    return table + b"".join(img.data for img in images)
