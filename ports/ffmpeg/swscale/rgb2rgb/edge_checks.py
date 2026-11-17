"""Exercise protected raw planes and refcounted padding through public FFmpeg APIs."""
import platform
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


def check_edges(builds, cc, link, family):
    from registered.check import probe
    source = Path(__file__).with_name("edge_probe.c")
    dimensions = ((16, 1), (16, 3), (18, 5), (34, 7)) if family == "bgr" else ((33, 3), (129, 5), (63, 7))
    counts = {}
    with TemporaryDirectory() as directory:
        programs = [Path(directory) / name for name in ("stock", "vive")]
        for exe, build, archives in zip(programs, builds, (None, link)):
            probe(build, exe, cc, archives, source=source)
        families = (family,) if family == "bgr" else ("uyvy422", "yuyv422", "uyvy420", "yuyv420")
        for mode in ("raw", "frame", "graph"):
            count = 0
            for layout in families:
                for w, height in dimensions:
                    for signs in range(8):
                        # Even 4:2:0 jobs preserve native slice boundaries for
                        # comparing U-relative padding with opposed V pitch.
                        h = height + (height & 1) if mode == "graph" and signs & 4 and layout.endswith("420") else height
                        # Stock uses U's pitch for V. Its equal-pitch view supplies
                        # the logical reference when raw V faces the other way.
                        oracle = [str(w), str(h), str(signs & 3 if mode == "raw" else signs)]
                        args = [str(w), str(h), str(signs)]
                        control = "reference" if mode == "raw" else mode
                        # Stock's AArch64 native 4:2:0 loop underflows on a
                        # one-row job. A single graph job converts the same odd frame.
                        if mode == "graph" and layout.endswith("420") and h % 2 and platform.machine() in ("arm64", "aarch64"):
                            control = "graph1"
                        expected = subprocess.check_output([programs[0], layout, control, *oracle])
                        actual = subprocess.check_output([programs[1], layout, mode, *args])
                        if expected != actual:
                            index = next((i for i, (x, y) in enumerate(zip(expected, actual)) if x != y), min(len(expected), len(actual)))
                            raise ValueError(f"{layout} {mode} {w}x{h} sign mask {signs}: byte {index} differs")
                        count += 1
            counts[mode] = count
    return counts


def main(description, family, verify):
    import argparse
    import json
    from registered.check import probe
    parser = argparse.ArgumentParser(description=description)
    for key in ("stock", "vive", "link"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    builds = args.stock.resolve(), args.vive.resolve()
    link = args.link.resolve()
    with TemporaryDirectory() as directory:
        stock, vive = (Path(directory) / name for name in ("stock", "vive"))
        probe(builds[0], stock, args.cc, None)
        probe(builds[1], vive, args.cc, link)
        result = verify(stock, vive)
    result["plane_edges"] = check_edges(builds, args.cc, link, family)
    print(json.dumps(result, indent=2))
