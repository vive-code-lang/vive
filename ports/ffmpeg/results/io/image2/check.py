"""Compare numbered-image reads and descriptor ownership against pinned FFmpeg 8.1.1."""
import argparse
import json
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[2]
sys.path.insert(0, str(PORT / "upstream"))
from avclient import client_link
sys.path.insert(0, str(PORT))
from reference import REVISION


def build_probe(build, exe):
    link = client_link(build)
    i = link.index("ffprobe_g")
    link[i:i + 1] = [exe, "-std=c11", "-I", build, "-I", (build / "src").resolve(), HERE / "probe.c"]
    subprocess.run(link, cwd=build, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--fixed", type=Path, required=True)
    parser.add_argument("--prior-hybrid", type=Path)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    builds = {"stock": args.stock, "fixed": args.fixed}
    if args.prior_hybrid:
        builds["prior_hybrid"] = args.prior_hybrid
    ppm = b"P6\n1 1\n255\n\x01\x02\x03"
    cases = {"empty-pix": ("empty%03d.pix", -541478725), "oversize-ppm": ("huge%03d.ppm", -1094995529),
             "valid-ppm": ("valid%03d.ppm", 0)}
    report = {"ffmpeg_revision": REVISION, "system": platform.system(), "architecture": platform.machine(),
              "observations": []}
    with TemporaryDirectory(prefix="vive-image2-fds-") as tmp:
        directory = Path(tmp)
        (directory / "empty000.pix").touch()
        (directory / "valid000.ppm").write_bytes(ppm)
        sparse = directory / "huge000.ppm"
        with sparse.open("wb") as out:
            out.truncate(1 << 31)
        report["sparse_logical_bytes"] = sparse.stat().st_size
        report["sparse_allocated_bytes"] = sparse.stat().st_blocks * 512
        for arm, path in builds.items():
            exe = directory / arm
            build_probe(path.resolve(), exe)
            for name, (pattern, status) in cases.items():
                output = subprocess.check_output([exe, directory / pattern], text=True)
                rows = [json.loads(line) for line in output.splitlines()]
                assert [r["iteration"] for r in rows] == list(range(8)), (arm, name, rows)
                assert all(r["opened"] == 0 and r["format"] == "image2" and r["read_rc"] == status
                           for r in rows), (arm, name, rows)
                assert all(r["packet_hex"] == (ppm.hex() if status == 0 else "") and
                           r["packet_size"] == (len(ppm) if status == 0 else 0) for r in rows), (arm, name, rows)
                deltas = [r["fd_delta"] for r in rows]
                assert deltas == ([0] * 8 if arm == "fixed" or status == 0 else list(range(1, 9))), (arm, name, deltas)
                report["observations"].append({"arm": arm, "case": name, "queries": rows})
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(report['observations']) * 8} queries passed")


if __name__ == "__main__":
    main()
