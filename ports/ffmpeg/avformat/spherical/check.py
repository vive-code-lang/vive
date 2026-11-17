"""Compare private demux callbacks and the public streams they publish with pinned FFmpeg."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def atom(name, body):
    return struct.pack(">I", len(body) + 8) + name + body


def sv3d(name, private):
    angles = struct.pack(">3i", -30 << 16, 8 << 16, -1)
    header = atom(b"svhd", bytes(4) + b"fixture\0")
    return header + atom(b"proj", atom(b"prhd", bytes(4) + angles) + atom(name, bytes(4) + private))


@dataclass
class Case:
    op: str
    data: bytes
    declared: int
    flags: int = 0
    limit: int = -1
    angles: tuple = (0., 0., 0.)

    def wire(self):
        fields = [struct.unpack(">Q", struct.pack(">d", n))[0] for n in self.angles]
        return struct.pack(">BB2xiQ3QI", ord(self.op), self.flags, self.limit,
                           self.declared & 0xffffffffffffffff, *fields, len(self.data)) + self.data


def cases():
    bodies = [sv3d(b"equi", struct.pack(">4I", *crop)) for crop in
              ((0, 0, 0, 0), (0, 1, 2, 3), (0xffffffff, 0, 0, 1), (0, 0, 0x80000000, 0x7fffffff))]
    bodies += [sv3d(b"cbmp", struct.pack(">2I", layout, 0xbeef)) for layout in (0, 9)]
    bodies += [sv3d(b"what", bytes(8))]
    for image in bodies:
        for n in range(len(image) + 1):
            yield Case("S", image[:n], len(image))
            yield Case("S", image, n)
        yield Case("S", image, -1)
        yield Case("S", image, len(image), flags=1)
        yield Case("S", image, len(image), limit=0)
    image = bodies[0]
    for tag in (b"svhd", b"proj", b"prhd", b"equi"):
        i = image.index(tag)
        for size in (0, 8, 12, 13, len(image) + 1, 0x80000002, 0xffffffff):
            yield Case("S", image[:i-4] + struct.pack(">I", size) + image[i:], len(image))
        yield Case("S", image[:i] + b"fake" + image[i+4:], len(image))
        yield Case("S", image[:i+4] + b"\x01" + image[i+5:], len(image))
    for tag in (b"rect", b"equi", b"hequ", b"fish", b"prim", b"what"):
        image = atom(b"prji", bytes(4) + tag)
        for n in range(17):
            yield Case("V", image[:n], 16)
            yield Case("V", image, n)
        for size in (0, 15, 17, 0x80000000, 0xffffffff):
            yield Case("V", struct.pack(">I", size) + image[4:], 16)
        yield Case("V", image[:8] + bytes.fromhex("02000005") + tag, 16)
        yield Case("V", image, 16, limit=0)
    tags = [b"<GSpherical:StitchingSoftware>", b"<GSpherical:Spherical>true", b"<GSpherical:Stitched>true",
            b"<GSpherical:ProjectionType>equirectangular", b"<GSpherical:StereoMode>"]
    for data in [b"", b"junk", b"".join(tags[:4]), b"".join(tags).swapcase(),
                 *[b"".join(tags) + mode for mode in (b"left-right", b"top-bottom", b"mono",
                                                      b"top-bottom left-right", b"<GSpherical:InitialViewRollDegrees>99")],
                 *[b"".join(tags[:i] + tags[i+1:]) for i in range(len(tags))],
                 b"".join(tags[:1]) + b"\0" + b"".join(tags[1:]),
                 b"".join(tags).replace(b"true", b"false") + b"true"]:
        for old in (0, 2, 4, 6):
            yield Case("X", data, len(data), old)
        yield Case("X", data, len(data), limit=0)
        yield Case("X", data, len(data) + 1)
    for kind in (0, 1, 2, 3, 0xffffffffffffffff):
        images = [b"", b"\x01", *[bytes(n) for n in (1, 3, 4, 8, 11, 12, 13, 19, 20, 21)],
                  struct.pack(">5I", 0, 7, 11, 13, 17), struct.pack(">5I", 0, 0, 1, 1, 0xfffffffe),
                  struct.pack(">3I", 0, 1, 123), struct.pack(">3I", 0, 0, 321)]
        for data in images:
            for limit in (-1, 0, 31, 48):
                yield Case("M", data, kind, limit=limit, angles=(-180, 0., 22.125))
        for angles in ((0., -0., 0.), (0., 1., -90.), (180., 0., 0.), (-180., 0., 90.),
                       (0., 0., -17.375), (179.999, 0., 12.), (float("nan"), 0., 8.),
                       (float("inf"), 0., float("nan")), (0., 0., float("inf")),
                       (-63840., 17.307891, -83.3)):
            yield Case("M", b"" if kind != 2 else bytes(12), kind, angles=angles)


def run(stock, vive, samples):
    all_cases = list(cases())
    wire = b"".join(case.wire() for case in all_cases)
    results = []
    for build in (stock, vive):
        subprocess.run(["make", "-j3", "-f", "Makefile", "-f", HERE / "probe.mk", "sphere-format-probe"],
                       cwd=build, check=True)
        results.append(subprocess.check_output([build / "sphere-format-probe"], input=wire).split(b"\nEND\n")[:-1])
    calls = Counter()
    for case, old, new in zip(all_cases, *results, strict=True):
        if old != new:
            raise AssertionError(f"{case}: stock {old!r}, Surface {new!r}")
        calls[case.op] += 1
    # Stock overwrites its owned mapping without releasing it if a second
    # supported projection is found. The Surface adapter frees the old owner
    # on both successful replacement and allocator refusal.
    replaces = (
        Case("S", sv3d(b"equi", bytes(16)), len(sv3d(b"equi", bytes(16))), flags=10),
        Case("V", atom(b"prji", bytes(4) + b"rect"), 16, flags=10, limit=0),
    )
    for case in replaces:
        row = subprocess.check_output([vive / "sphere-format-probe"], input=case.wire())
        if b" released 1\nEND\n" not in row:
            raise AssertionError(f"old mapping was not released for {case.op}")
    for obj, expected in (("mov", ("mov_spherical_sv3d", "mov_spherical_vexu", "mov_spherical_xml")),
                          ("matroskadec", ("mkv_spherical",))):
        imported = subprocess.check_output(["nm", "-u", vive / f"libavformat/{obj}.o"], text=True)
        if any("vive_" + name not in imported for name in expected):
            raise AssertionError(f"missing registered {obj} callback")
    report = {"callbacks": dict(calls), "prior_mapping_releases": len(replaces)}
    if samples:
        for name in ("mov/spherical.mov", "mkv/spherical.mkv", "hevc/multiview.mov"):
            inp = samples / name
            rows = [subprocess.check_output([p / "ffprobe", "-v", "error", "-show_entries",
                                             "stream_side_data_list", "-of", "json", inp]) for p in (stock, vive)]
            if rows[0] != rows[1]: raise AssertionError(name)
            labels = [s["side_data_type"] for st in json.loads(rows[0])["streams"] for s in st.get("side_data_list", [])]
            if "Spherical Mapping" not in labels: raise AssertionError(f"no projection in {name}")
            report[name] = labels
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    p.add_argument("--samples", type=Path)
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    answer = run(a.stock.resolve(), a.vive.resolve(), a.samples)
    print(json.dumps(answer))
    if a.report: a.report.write_text(json.dumps(answer, indent=2) + "\n")
