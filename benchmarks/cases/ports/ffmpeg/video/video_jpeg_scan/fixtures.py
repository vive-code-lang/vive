"""Print scan structure from FFmpeg FATE inputs, with image and entropy payload omitted."""
from pathlib import Path
import sys

def first_scan(path, lossless):
    data = path.read_bytes()
    header = data.index(b"\xff\xda") + 2
    start = header + int.from_bytes(data[header:header + 2], "big")
    i, escapes = start, []
    while i + 1 < len(data):
        prefix = data.index(255, i)
        i = prefix + 1
        while data[i] == 255:
            i += 1
        tag = data[i]
        i += 1
        if tag == 0 or (lossless and tag < 128):
            escapes.append((prefix - start, i - prefix - 1))
            continue
        yield start, prefix - start, tag, escapes
        if not 208 <= tag <= 215:
            break
        start, escapes = i, []

def main(directory):
    for name, source in [("mxpeg", "mxpeg/m1.mxg"), ("ilv0", "jpegls/ilv0_rst.jls"),
                         ("ilv1", "jpegls/ilv1_rst.jls")]:
        segments = list(first_scan(directory / source, name != "mxpeg"))
        for row in range(16):
            start, length, tag, escapes = segments[row * (len(segments) - 1) // 15]
            if name == "mxpeg":
                offset = row * (length - 512) // 15
                # Keep every stuffed sequence whole at both ends of the crop.
                while any(at < offset <= at + count or at < offset+512 <= at+count for at, count in escapes):
                    offset -= 1
                escapes = [(at-offset, count) for at, count in escapes if offset <= at < offset+512]
                start, length = start+offset, 512
            pairs = [v for escape in escapes for v in escape]
            print(name, start, length, tag, len(escapes), *pairs)

if __name__ == "__main__":
    main(Path(sys.argv[1]))
