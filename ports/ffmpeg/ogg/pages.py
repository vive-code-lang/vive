"""Read and construct Ogg wire pages for FFmpeg consumer probes."""
import struct


def split(wire, *, partial=False):
    """Split page framing. Partial mode recovers the prefix from clipped samples."""
    pages = []
    start = 0
    while start + 27 <= len(wire) and wire[start:start + 4] == b"OggS":
        table = start + 27
        body = table + wire[table - 1]
        end = body + sum(wire[table:body])
        if end > len(wire):
            break
        pages.append(wire[start:end])
        start = end
    assert partial or start == len(wire), f"invalid Ogg framing at byte {start}"
    return pages


def packets(wire):
    pending = bytearray()
    for page in split(wire):
        pos = 27 + page[26]
        for size in page[27:pos]:
            pending.extend(page[pos:pos + size])
            pos += size
            if size < 255:
                yield bytes(pending)
                pending.clear()


def crc(data):
    value = 0
    for byte in data:
        value ^= byte << 24
        for _ in range(8):
            polynomial = 0x04c11db7 if value & (1 << 31) else 0
            value = ((value << 1) ^ polynomial) & 0xffffffff
    return value


def _checksum(data):
    struct.pack_into("<I", data, 22, 0)
    struct.pack_into("<I", data, 22, crc(data))
    return bytes(data)


def page(serial, seq, flags, gp, laces, body):
    assert sum(laces) == len(body) and len(laces) <= 255
    header = struct.pack("<4sBBQIIIB", b"OggS", 0, flags, gp, serial, seq, 0, len(laces))
    return _checksum(bytearray(header + bytes(laces) + body))


def mutate(p, offset, fmt, value):
    data = bytearray(p)
    struct.pack_into(fmt, data, offset, value)
    return _checksum(data)
