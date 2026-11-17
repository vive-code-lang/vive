"""Compare registered Ogg packet lacing, granules, sorted multistream output and chained metadata."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from avclient import client_link
from ogg.check import crc, split


def probe(stock, build, target):
    configured = (build / "ffbuild/config.mak").is_file()
    base = build if configured else stock
    link = client_link(base)
    i = link.index("ffprobe_g")
    objects = [] if configured else [build / "oggenc.o", build / "xiph.o", build / "link/libvive_ogg_mux.a"]
    link[i:i + 1] = [target, "-std=c11", "-I", base, "-I", (base / "src").resolve(),
                     HERE / "packets_probe.c", *objects]
    subprocess.run(link, cwd=base, check=True)
    return target


def main(stock, checked, out):
    out.mkdir(parents=True, exist_ok=True)
    clients = [probe(stock, stock, out / "stock-packets"), probe(stock, checked, out / "surface-packets")]
    count = total = 0
    for mode in range(8):
        rows = []
        for exe in clients:
            dest = out / (exe.name + ".ogg")
            status = subprocess.check_output([exe, str(mode), dest])
            rows.append((status, dest.read_bytes()))
        a, b = rows
        if a != b:
            sa, sb = split(a[1]), split(b[1])
            difference = next((i for i, (p, q) in enumerate(zip(sa, sb)) if p != q), min(len(sa), len(sb)))
            raise ValueError((mode, a[0], b[0], "first differing page", difference, len(sa), len(sb)))
        pages = split(a[1])
        assert pages[0][5] & 2 and pages[-1][5] & 4 and any(p[5] & 1 for p in pages), mode
        assert len({p[14:18] for p in pages}) == (3 if mode == 6 else 1), mode
        sample = bytearray(max(pages, key=len))
        expected, = struct.unpack_from("<I", sample, 22)
        sample[22:26] = bytes(4)
        assert crc(sample) == expected
        if mode in (0, 1, 4):
            assert sum(bool(p[5] & 2) for p in pages) == 2, mode
        count += len(pages)
        total += len(a[1])
    print(f"8 public packet histories, {count} pages and {total} bytes matched stock")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--out", required=True, type=Path)
    a = p.parse_args()
    main(a.stock.resolve(), a.candidate.resolve(), a.out.resolve())
