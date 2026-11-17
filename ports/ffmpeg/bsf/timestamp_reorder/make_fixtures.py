"""Regenerate the two small, independently encoded AVBSF packet lists with PyAV."""
from fractions import Fraction
from pathlib import Path
import struct

import av

HERE = Path(__file__).resolve().parent


def encode(codec, parameters):
    enc = av.CodecContext.create(codec, "w")
    enc.width, enc.height = 48, 48
    enc.pix_fmt = "yuv420p"
    enc.time_base = Fraction(1, 25)
    enc.thread_count = 1
    enc.options = {codec[3:] + "-params": parameters}
    enc.open()
    packets = []
    for i in range(12):
        frame = av.VideoFrame(enc.width, enc.height, enc.pix_fmt)
        for j, plane in enumerate(frame.planes):
            if j == 0:
                plane.update(bytes(36 + ((x // 8 + y // 8 + i) % 6) * 26
                                   for y in range(plane.height) for x in range(plane.line_size)))
            else:
                plane.update(bytes([116 + j * 8]) * plane.buffer_size)
        frame.pts = i
        packets.extend(enc.encode(frame))
    packets.extend(enc.encode(None))
    assert len(packets) == 12
    assert any(a.pts > b.pts for a, b in zip(packets, packets[1:]))
    # Frame count, then little-endian encoder PTS, DTS, size and Annex B packet.
    output = bytearray(struct.pack("<I", len(packets)))
    for packet in packets:
        output.extend(struct.pack("<iiI", packet.pts, packet.dts, packet.size))
        output.extend(bytes(packet))
    (HERE / (codec[3:] + ".packets")).write_bytes(output)
    print(codec, len(output), [p.pts for p in packets])


if __name__ == "__main__":
    common = "bframes=2:b-adapt=0:keyint=12:min-keyint=12:scenecut=0:repeat-headers=1"
    encode("libx264", common + ":slices=2:threads=1")
    encode("libx265", common + ":pools=none:frame-threads=1:info=0:log-level=error")
