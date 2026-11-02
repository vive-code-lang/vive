"""Preserve marker bytes and skip distances while omitting compressed image content."""
import re
import sys
from pathlib import Path

def write(label, block, match):
    keep = {j for i, b in enumerate(block) if b == 255 for j in (i, i + 1) if j < len(block)}
    pairs = [v for j in sorted(keep) for v in (j, block[j])]
    print(label, len(block), match.end() if match else len(block), match.group(1)[0] if match else 0, len(keep), *pairs)

root = Path(sys.argv[1])
pattern = re.compile(rb"\xff+([\xc0-\xfe])")
for name in ("mxpeg/m1.mxg", "jpegls/ilv0_rst.jls", "jpegls/ilv1_rst.jls"):
    data = (root / name).read_bytes()
    markers = list(pattern.finditer(data))
    for j in range(24):
        at = j * (len(markers) - 1) // 23
        m = markers[at]
        start = max(markers[at - 1].end() if at else 0, m.start() - 512)
        block = data[start:min(len(data), m.end() + 7)]
        write("present", block, pattern.search(block))
    empty = [data[i:i + 512] for i in range(0, len(data) - 511, 512) if not pattern.search(data[i:i + 512])]
    for j in range(min(12, len(empty))):
        write("absent", empty[j * (len(empty) - 1) // max(1, min(12, len(empty)) - 1)], None)
