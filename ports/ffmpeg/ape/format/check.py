"""Check the registered APE demuxer against stock for every admitted file version."""
import argparse
import json
from pathlib import Path
import struct
import subprocess


def specimen(version, level=2000, flags=32, positions=(0, 21, 43), tail=8):
    count, end, rate = len(positions), 17, 44100
    audio = bytes((i * 37 + 123) & 255 for i in range(83))
    wav = b"" if flags & 32 else b"wave header"
    if version >= 3980:
        descriptor = struct.pack("<4sHH7I16s", b"MAC ", version, 0, 52, 24, count*4,
                                 len(wav), len(audio), 0, tail, bytes(16))
        header = descriptor + struct.pack("<HHIIIHHI", level, flags, 512, end, count, 16, 2, rate)
        pre_table, post_table = b"", wav
    else:
        header = struct.pack("<4sHHHH5I", b"MAC ", version, level, flags, 2, rate, len(wav), tail, count, end)
        if flags & 4:
            header += struct.pack("<I", 32767)
        if flags & 16:
            header += struct.pack("<I", count)
        pre_table = wav
        post_table = bytes((0, 3, 7)[:count]) if version < 3810 else b""
    first = len(header) + 4*count + len(pre_table) + len(post_table)
    table = b"".join(struct.pack("<I", first + rel) for rel in positions)
    return header + pre_table + table + post_table + audio + bytes(tail)


def records():
    for version in range(3800, 3991):
        yield f"version-{version}", specimen(version)
    for flags in (0, 1, 4, 8, 16, 21, 29, 32, 61):
        yield f"flags-{flags}", specimen(3800, 4000, flags)
    for positions in ((0, 0, 0), (0, 30, 25), (0, 1, 82), (0, 13, 1008)):
        yield f"index-{positions}", specimen(3990, positions=positions)
    for v in (3799, 3800, 3810, 3980, 3991):
        data = specimen(v)
        for n in (4, 7, 26, 32, 35, 52, 75, 80, len(data)-12):
            yield f"cut-{v}-{n}", data[:n]
    modern = specimen(3990)
    for at, value in ((8, 64), (16, 0), (16, 16), (32, 99999), (60, 0), (64, 0),
                      (64, 0xffffffff), (72, 0)):
        yield f"field-{at}-{value}", modern[:at] + struct.pack("<I", value) + modern[at+4:]


def exercise(clients, samples):
    synthetic = list(records())
    official = sorted((samples / "lossless-audio").glob("*.ape"))
    cover = samples / "cover_art/luckynight_cover.ape"
    if cover.exists():
        official.append(cover)
    groups = [("admission-and-index", synthetic), *((p.name, [(p.name, p.read_bytes())]) for p in official)]
    modes = (("direct", True, "none"), ("public", True, "none"), ("direct", False, "none"),
             ("direct", False, "io-eof"), ("direct", True, "alloc-before"),
             ("direct", True, "step-after-error"), ("direct", True, "seek-first"),
             ("direct", True, "seek-last"), ("direct", True, "no-index"), ("direct", True, "seek-refused"))
    cases = total_bytes = 0
    probes, expected = bytearray(), []
    for tag in (b"MAC ", b"mac ", b"MACh"):
        for version in (0, 3799, 3800, 3810, 3970, 3980, 3990, 3991, 65535):
            raw = tag + struct.pack("<H", version)
            for size in range(7):
                probes.extend(struct.pack(">I", size) + raw[:size])
                expected.append(0 if tag != b"MAC " or size < 4 else
                                100 if size == 6 and 3800 <= version <= 3990 else 25)
    for exe in clients:
        scores = subprocess.check_output([exe, "probe", "1", "97", "1", "none"], input=probes)
        if [int(s) for s in scores.splitlines()] != expected:
            raise AssertionError("unexpected APE signature score")
    for label, group in groups:
        data = b"".join(struct.pack(">I", len(b)) + b for _, b in group)
        for mode, seekable, fault in modes:
            args = [mode, "5", "97", str(int(seekable)), fault]
            ref, checked = [subprocess.run([exe, *args], capture_output=True, input=data, check=True)
                            for exe in clients]
            if ref.stdout != checked.stdout or ref.stderr != checked.stderr:
                for name, contents in group:
                    frame = struct.pack(">I", len(contents)) + contents
                    a, b = [subprocess.run([exe, *args], capture_output=True, input=frame, check=True) for exe in clients]
                    if a.stdout != b.stdout or a.stderr != b.stderr:
                        raise AssertionError((name, args, a.stderr, b.stderr, len(a.stdout), len(b.stdout)))
                raise AssertionError((label, args, "cross-file state differed"))
            if ref.stderr.count(b"OPEN ") != len(group):
                raise AssertionError((label, "missing API observation"))
            if label == "admission-and-index" and mode == "direct" and fault == "none" and seekable:
                admissions = [line for line in ref.stderr.splitlines() if line.startswith(b"OPEN ")]
                if admissions[:191] != [b"OPEN 0 1"] * 191:
                    raise AssertionError("a legal synthetic version did not open as a single APE stream")
            cases += len(group)
            total_bytes += len(ref.stdout) + len(ref.stderr)
    return dict(legal_synthetic_versions=191, probe_scores=len(expected), generated_inputs=len(synthetic), official_clips=len(official),
                packet_and_seek_observations=cases, transcript_bytes=total_bytes)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--clients", type=Path, nargs=2, required=True, metavar=("STOCK", "SURFACE"))
    p.add_argument("--samples", type=Path, required=True)
    a = p.parse_args()
    print(json.dumps(exercise([c.resolve() for c in a.clients], a.samples.resolve()), indent=2))
