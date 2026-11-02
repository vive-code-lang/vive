"""Recover the three original AVI packets and independently pack every RGB10 wire."""
from array import array
import struct
import sys
from urllib.request import urlretrieve

CODECS = ("r210", "r10k", "avrp")
WIDTH, HEIGHT = 640, 480


def sample_file(cache, supplied=None):
    if supplied is not None: return supplied
    target = cache / "samples/r210/r210.avi"
    if not target.is_file():
        target.parent.mkdir(parents=True, exist_ok=True)
        partial = target.with_suffix(".part")
        urlretrieve("https://fate-suite.ffmpeg.org/r210/r210.avi", partial)
        partial.replace(target)
    return target


def video_packets(path):
    data = path.read_bytes()
    packets = []
    def walk(begin, end, movie=False):
        pos = begin
        while pos + 8 <= end:
            tag, length = struct.unpack_from("<4sI", data, pos)
            first, last = pos + 8, pos + 8 + length
            if last > end: raise ValueError("Truncated AVI chunk")
            if tag in (b"RIFF", b"LIST"):
                walk(first + 4, last, movie or data[first:first+4] == b"movi")
            elif movie and tag in (b"00db", b"00dc"):
                packets.append(data[first:last])
            pos = last + (length & 1)
    walk(0, len(data))
    if len(packets) != 3 or any(len(x) != 4 * WIDTH * HEIGHT for x in packets):
        raise ValueError("The original R210 AVI contains three complete 640 by 480 packets")
    return packets


def bytes_for(values, code, big=False):
    words = array(code, values)
    if (sys.byteorder == "big") != big: words.byteswap()
    return words.tobytes()


def prepare(sample, width, height, out):
    out.mkdir(parents=True, exist_ok=True)
    planes = bytearray()
    wires = {c: bytearray() for c in CODECS}
    for frame in video_packets(sample):
        gbr = [array("H") for _ in range(3)]
        for y in range(height):
            start = 4 * WIDTH * y
            row = [word for word, in struct.iter_unpack(">I", frame[start:start+4*width])]
            rgb = [((x >> 20) & 1023, (x >> 10) & 1023, x & 1023) for x in row]
            gbr[0].extend(g for _, g, _ in rgb)
            gbr[1].extend(b for _, _, b in rgb)
            gbr[2].extend(r for r, _, _ in rgb)
            for c in CODECS:
                shifts = (20, 10, 0) if c == "r210" else (22, 12, 2)
                encoded = [(r << shifts[0]) | (g << shifts[1]) | (b << shifts[2]) for r, g, b in rgb]
                if c != "r10k": encoded.extend([0] * (-width % 64))
                wires[c].extend(bytes_for(encoded, "I", big=c != "avrp"))
        for plane in gbr: planes.extend(bytes_for(plane, "H"))
    paths = {"planes": out / "planes.raw", **{k: out / (k + ".packets") for k in CODECS}}
    paths["planes"].write_bytes(planes)
    for k in CODECS: paths[k].write_bytes(wires[k])
    if width == WIDTH and height == HEIGHT:
        # The source movie is R210. Its literal packet bytes witness the packing model.
        if paths["r210"].read_bytes() != b"".join(video_packets(sample)):
            raise ValueError("Independent R210 packing differs from the movie")
    return paths
