"""Build DSD Stream Files from independent channel signals and ID3v2.4 frames."""
import struct
import zlib

CHANNELS = (0, 1, 2, 3, 4, 4, 5, 6)
REVERSE_BITS = bytes(int(f"{i:08b}"[::-1], 2) for i in range(256))


def tags():
    def synchsafe(n):
        return bytes((n >> 21 & 127, n >> 14 & 127, n >> 7 & 127, n & 127))

    def frame(name, payload):
        return name.encode() + synchsafe(len(payload)) + bytes(2) + payload

    def chunk(name, data):
        return struct.pack(">I", len(data)) + name + data + struct.pack(">I", zlib.crc32(name + data))

    png = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 2, 0, 0, 0))
           + chunk(b"IDAT", zlib.compress(b"\0\xff\0\0")) + chunk(b"IEND", b""))
    title = frame("TIT2", b"\x03Surface DSF")
    image = frame("APIC", b"\x03image/png\0\x03Cover\0" + png)
    chapter = frame("CHAP", b"one\0" + struct.pack(">IIII", 2, 40, 0xffffffff, 0xffffffff)
                    + frame("TIT2", b"\x03Chapter one"))
    frames = title + image + chapter
    return b"ID3\x04\0\0" + synchsafe(len(frames)) + frames


def make(channels, kind, bits, samples=75, block=32, metadata=b"", rate=2822400, channel_base=0):
    """Return the DSF bytes, logical packets and per-channel signal bytes before block padding."""
    planes = [bytes((i * 73 + channel * 59 + (i * i >> 1)) & 255 for i in range(samples))
              for channel in range(channel_base, channel_base + channels)]
    if bits == 8:
        planes = [p.translate(REVERSE_BITS) for p in planes]
    packets = []
    physical = bytearray()
    for offset in range(0, samples, block):
        segments = [plane[offset:offset + block] for plane in planes]
        packets.append(b"".join(segments))
        for channel, segment in enumerate(segments):
            physical.extend(segment + bytes([0xe1 + channel]) * (block - len(segment)))
    audio = b"data" + struct.pack("<Q", 12 + len(physical)) + physical
    fmt = b"fmt " + struct.pack("<QIIIIIIQII", 52, 1, 0, kind, channels, rate, bits, samples * 8, block, 0)
    prefix = 28 + len(fmt) + len(audio)
    header = b"DSD " + struct.pack("<QQQ", 28, prefix + len(metadata), prefix if metadata else 0)
    return header + fmt + audio + metadata, packets, planes


def change(wire, start, fmt, value):
    out = bytearray(wire)
    struct.pack_into("<" + fmt, out, start, value)
    return bytes(out)
