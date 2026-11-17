"""Length-prefixed packet and frame records emitted by the two libav test clients."""
import struct


def pack(records):
    return b"".join(struct.pack(">I", len(data)) + data for data in records)


def unpack(data):
    result = []
    offset = 0
    while offset < len(data):
        size, = struct.unpack_from(">I", data, offset)
        offset += 4
        result.append(data[offset:offset + size])
        offset += size
    assert offset == len(data)
    return result
