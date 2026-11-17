"""Compare both shared Vorbis-comment APIs, including chapter fields and null AVIO errors."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, out, objects):
    link = client_link(build)
    at = link.index("ffprobe_g")
    link[at:at + 1] = [out, "-std=c11", "-I", build, "-I", (build / "src").resolve(),
                        HERE / "write_probe.c", *objects]
    subprocess.run(link, cwd=build, check=True)
    return out


def strings(wire):
    pos = 0

    def field():
        nonlocal pos
        n, = struct.unpack_from("<I", wire, pos)
        start = pos + 4
        pos = start + n
        return wire[start:pos].decode()

    vendor = field()
    count, = struct.unpack_from("<I", wire, pos)
    pos += 4
    tags = [field() for _ in range(count)]
    assert pos == len(wire)
    return vendor, tags


def main(stock, candidate, out, objects, large):
    out.mkdir(parents=True, exist_ok=True)
    binaries = [client(stock, out / "stock-comments", []),
                client(candidate, out / "surface-comments", objects)]
    cases = [(0, 0), (0, 36), (1, 0), (3, 36), (5, 1001), (1, 999), (1, 1000)]
    if large:
        cases += [(9, 0), (9, 1), (17, 0)]
    for mode, chapters in cases:
        results = []
        for exe in binaries:
            path = out / (exe.name + ".bin")
            status = subprocess.check_output([exe, str(mode), str(chapters), path], text=True)
            results.append((status.splitlines(), path.read_bytes()))
        assert results[0] == results[1], (mode, chapters, "stock/candidate")
        status, wire = results[0]
        if mode & 16:
            assert status == ["-34 0 -34"] and not wire
            continue
        if mode & 8:
            assert list(map(int, status[-1].split())) == [-22, -22, len(wire)]
            if chapters:
                assert b"CHAPTER000=00:00:00.000" in wire and b"CHAPTER000NAME" not in wire
            else:
                assert wire == struct.pack("<I", 5) + "Vivé".encode() + struct.pack("<I", 4)
            continue
        assert list(map(int, status[-1].split())) == [len(wire), 0, len(wire)]
        if mode & 4:
            assert status[0] == "allocation -12"
        vendor, tags = strings(wire)
        assert vendor == ("" if mode & 2 else "Vivé")
        if not mode & 1:
            assert tags == []
        elif chapters:
            assert tags[:4] == ["title=Ω=global", "ARTIST=first", "ARTIST=second", "empty="]
            assert tags[4:8] == ["CHAPTER000=00:00:00.000", "CHAPTER000NAME=épisode",
                                 "CHAPTER000TITLE=untouched", "CHAPTER000titleX=exact only"]
            assert sum(t.startswith("CHAPTER") and t[10] == "=" for t in tags) == min(1000, chapters)
            assert "CHAPTER002=00:00:-1.-999" in tags
    print(f"{len(cases)} stock/Surface write and length pairs, bytes, tags and allocation errors matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--object", type=Path, action="append", default=[])
    parser.add_argument("--large", action="store_true",
                        help="exercise 2 GiB null-AVIO and 4 GiB string limits with 32 MiB shared backing")
    parser.add_argument("--out", type=Path, required=True)
    a = parser.parse_args()
    main(a.stock.resolve(), a.candidate.resolve(), a.out.resolve(), [o.resolve() for o in a.object], a.large)
