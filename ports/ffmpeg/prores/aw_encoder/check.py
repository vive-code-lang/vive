"""Compare complete registered ProRes AW packets, decoder output and failures."""
import argparse
from array import array
from dataclasses import dataclass
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


@dataclass(frozen=True)
class Case:
    name: str
    profile: str
    pixel: str
    width: int
    height: int
    field: int = 0
    layout: int = 0
    stock_layout: int | None = None
    encoder: str = "prores_aw"
    vendor: str = "fmpg"
    refused: bool = False


def pixels(case):
    out = array("H")
    for frame in range(2):
        for plane in range(4 if case.pixel.startswith("yuva") else 3):
            width = case.width // 2 if plane in (1, 2) and "422" in case.pixel else case.width
            for y in range(case.height):
                for x in range(width):
                    region = (x // 48 + y // 16 + frame) % 3
                    if region == 0:
                        value = 257 + plane * 103
                    elif region == 1:
                        value = x * 7 + y * 3 + plane * 61 + frame
                    else:
                        value = (x + 913 * y + 1013 * plane + frame * 37) * 2654435761
                        value ^= value >> 17
                    out.append(value & 1023)
    return out.tobytes()


def client(build, path, source="packet_client.c"):
    link = client_link(build)
    link[link.index("-o") + 1] = path
    subprocess.run([link[0], "-I.", "-Isrc", HERE / source, *link[1:]], cwd=build, check=True)
    return path


def observe(exe, case, layout, source, directory):
    fmt = case.pixel + ("le" if sys.byteorder == "little" else "be")
    decoded = directory / "decoded"
    proc = subprocess.run([exe, case.encoder, case.profile, fmt, str(case.width), str(case.height),
                           str(case.field), str(layout), case.vendor, decoded], input=source, capture_output=True)
    (directory / "observations").write_bytes(proc.stderr)
    (directory / "packets").write_bytes(proc.stdout)
    proc.check_returncode()
    return proc.stderr, proc.stdout, decoded.read_bytes()


CASES = (
    Case("smallest-progressive", "0", "yuv422p10", 2, 1),
    Case("proxy", "0", "yuv422p10", 240, 32),
    Case("lt-edge", "1", "yuv422p10", 94, 35),
    Case("standard-auto", "auto", "yuv422p10", 128, 32, encoder="prores"),
    Case("hq-top", "3", "yuv422p10", 174, 34, field=1),
    Case("4444-bottom", "4", "yuv444p10", 160, 64, field=2),
    Case("xq-alpha", "5", "yuva444p10", 166, 34, field=3, vendor="test"),
    Case("4444-auto", "auto", "yuv444p10", 128, 32),
    Case("alpha-auto", "auto", "yuva444p10", 190, 32),
    Case("negative-stride", "2", "yuv422p10", 128, 32, layout=1),
    # Both physical views carry the same logical picture. FFmpeg's edge
    # copier takes unsigned strides and its colour path assumes U/V pitches match.
    Case("negative-alpha-edge", "4", "yuva444p10", 190, 34, layout=1, stock_layout=0),
    Case("independent-chroma-strides", "3", "yuv422p10", 128, 32, layout=2, stock_layout=0),
    Case("odd-width", "2", "yuv422p10", 95, 32, refused=True),
    Case("oversize", "2", "yuv422p10", 65536, 32, refused=True),
    Case("bad-vendor", "2", "yuv422p10", 96, 32, vendor="bad", refused=True),
    Case("bad-profile", "6", "yuv422p10", 96, 32, refused=True),
    Case("422-with-xq", "5", "yuv422p10", 96, 32, refused=True),
    Case("444-with-hq", "3", "yuv444p10", 96, 32, refused=True),
)


def last_field_line(clients, work):
    # At height 33 the last top-field tile has a real first row but no row
    # from a complete pair. Stock's edge copier reads before its scratch
    # buffer in this case. An aligned stock frame supplies the constant-tile oracle.
    reference = Case("aligned", "3", "yuv422p10", 16, 32, field=1)
    heights = (
        Case("one-line", "3", "yuv422p10", 16, 1, field=1),
        Case("33-top-first", "3", "yuv422p10", 16, 33, field=1),
        Case("33-bottom-first", "3", "yuv422p10", 16, 33, field=2),
    )
    expected = None
    amounts = {}
    for case in (reference, *heights):
        exe = clients[0] if case == reference else clients[1]
        dest = work / "last-top-field-row" / case.name
        dest.mkdir(parents=True, exist_ok=True)
        source = array("H")
        for _ in range(2):
            for width in (16, 8, 8):
                for row in range(case.height):
                    value = 513 if case == reference or row == case.height - 1 else 7
                    source.extend([value] * width)
        _, _, decoded = observe(exe, case, 0, source.tobytes(), dest)
        offset, rows = 0, []
        for _ in range(2):
            for width in (16, 8, 8):
                offset += case.height * width * 2
                rows.append(decoded[offset - width * 2:offset])
        if offset != len(decoded):
            raise ValueError(f"unexpected decoded geometry in {case.name}")
        if case == reference:
            expected = rows
        elif rows != expected:
            raise ValueError(f"{case.name} last visible row differs from the constant-tile oracle")
        else:
            amounts[case.name] = sum(map(len, rows))
    return amounts


def qualify(stock, vive, work):
    work.mkdir(parents=True, exist_ok=True)
    clients = [client(p.resolve(), work / (key + "-client")) for key, p in (("stock", stock), ("vive", vive))]
    rows = {}
    for case in CASES:
        source = b"" if case.refused else pixels(case)
        arms = []
        for exe, key, layout in zip(clients, ("stock", "vive"),
                                    (case.layout if case.stock_layout is None else case.stock_layout, case.layout)):
            dest = work / case.name / key
            dest.mkdir(parents=True, exist_ok=True)
            arms.append(observe(exe, case, layout, source, dest))
        expected, actual = arms
        for field, before, after in zip(("API/diagnostics", "packet bytes", "decoded samples"), expected, actual):
            if before != after:
                offset = next((i for i, (a, b) in enumerate(zip(before, after)) if a != b),
                              min(len(before), len(after)))
                raise ValueError(f"{case.name} {field} differs at byte {offset}. See {work / case.name}")
        log, packets, decoded = actual
        opened = any(line.startswith(b"open 0 ") for line in log.splitlines())
        if opened == case.refused or bool(packets) != opened or bool(decoded) != opened:
            raise ValueError(f"unexpected encoder result for {case.name}: {log!r}")
        sizes, offset = [], 0
        while offset < len(packets):
            size, = struct.unpack_from(">I", packets, offset)
            sizes.append(size)
            offset += 4 + size
        if opened and (len(sizes) != 2 or offset != len(packets)):
            raise ValueError(f"incomplete packets in {case.name}")
        rows[case.name] = {"packets": sizes, "decoded_bytes": len(decoded), "refused": case.refused}
        print(case.name, sizes, len(decoded), flush=True)
    rows["last-top-field-row"] = {"visible_bytes_against_aligned_control": last_field_line(clients, work)}
    subprocess.run([client(vive.resolve(), work / "top-field-client", "top_field.c")], check=True)
    (work / "summary.json").write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    for flag in ("stock", "vive", "work"):
        args.add_argument("--" + flag, type=Path, required=True)
    parsed = args.parse_args()
    qualify(parsed.stock, parsed.vive, parsed.work.resolve())
