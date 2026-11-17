"""Decode H.266 FDIS archives and compare every output plane and the complete YUV stream."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent


@dataclass
class Reference:
    layer: int
    poc: int
    width: int
    height: int
    planes: tuple[str, ...]


def references(opl, yuv):
    pictures = []
    for fields in csv.reader(opl.splitlines(), skipinitialspace=True):
        if fields:
            pictures.append(Reference(*map(int, fields[:4]), tuple(v.strip().lower() for v in fields[4:])))
    match = re.search(r"\b[0-9a-f]{32}\b", yuv, re.I)
    if not match:
        raise ValueError("missing aggregate digest in .yuv.md5")
    return pictures, match[0].lower()


def bitstreams(path, work):
    if path.suffix.lower() != ".zip":
        opl, yuv = (path.with_suffix(ext).read_text(encoding="utf-8-sig") for ext in (".opl", ".yuv.md5"))
        yield path.name, path, *references(opl, yuv)
        return
    with ZipFile(path) as archive:
        names = {name.lower(): name for name in archive.namelist()}
        streams = [name for name in names.values() if PurePosixPath(name).suffix.lower() in (".bit", ".vvc", ".266")]
        if not streams:
            raise ValueError(f"{path} has no H.266 bitstream")
        for name in streams:
            bit = PurePosixPath(name)
            prefix = str(bit.with_suffix("")).lower()
            with archive.open(name) as src, (work / "input.bit").open("wb") as dest:
                shutil.copyfileobj(src, dest)
            opl, yuv = (archive.read(names[prefix + ext]).decode("utf-8-sig") for ext in (".opl", ".yuv.md5"))
            yield bit.name, work / "input.bit", *references(opl, yuv)


def compile_client(label, build, work):
    exe = work / "picture_hash"
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE / "client.mk",
                    f"FDIS_CLIENT={exe}", exe], cwd=build, check=True)
    return label, exe


def compare(output, expected, yuv):
    rows = [line.split() for line in output.splitlines()]
    if not rows or not rows[-1] or rows[-1][0] != "yuv":
        raise ValueError("missing complete YUV digest")
    frames = rows[:-1]
    for i, (row, ref) in enumerate(zip(frames, expected)):
        where = f"frame {i}, layer {ref.layer}, POC {ref.poc}"
        if row[:3] != ["frame", str(ref.width), str(ref.height)]:
            raise ValueError(f"{where}: expected dimensions {ref.width}x{ref.height}, got {row[:3]}")
        if len(row[3:]) != len(ref.planes):
            raise ValueError(f"{where}: expected {len(ref.planes)} planes, got {len(row[3:])}")
        for plane, want, actual in zip("YUV", ref.planes, row[3:]):
            if actual != want:
                raise ValueError(f"{where}, {plane}: expected {want}, got {actual}")
    if len(frames) != len(expected):
        raise ValueError(f"expected {len(expected)} output pictures, got {len(frames)}")
    if rows[-1] != ["yuv", yuv]:
        raise ValueError(f"expected aggregate {yuv}, got {' '.join(rows[-1])}")


def run_case(client, name, bit, expected, yuv):
    label, exe = client
    run = subprocess.run([exe, bit], capture_output=True, text=True)
    if run.stderr:
        print(f"{label} {name}: {run.stderr.rstrip()}", file=sys.stderr, flush=True)
    try:
        if run.returncode:
            raise ValueError(f"client exited {run.returncode}")
        compare(run.stdout, expected, yuv)
    except ValueError as error:
        print(f"FAIL {label} {name}: {error}", flush=True)
        return False
    planes = sum(len(f.planes) for f in expected)
    print(f"PASS {label} {name}: {len(expected)} frames, {planes} plane hashes, YUV {yuv}", flush=True)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", metavar="LABEL=BUILD_DIR", action="append", required=True,
                        help="configured FFmpeg build containing libavformat, libavcodec and libavutil")
    parser.add_argument("input", type=Path, nargs="+", help="FDIS .zip or extracted .bit with sidecars")
    args = parser.parse_args()
    passed = True
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor() as workers:
        work = Path(directory)
        clients = []
        for i, item in enumerate(args.build):
            label, sep, build = item.partition("=")
            if not sep or not label or not build:
                parser.error("--build takes LABEL=BUILD_DIR")
            dest = work / str(i)
            dest.mkdir()
            clients.append(compile_client(label, Path(build).resolve(), dest))
        for file in args.input:
            for case in bitstreams(file.resolve(), work):
                jobs = [workers.submit(run_case, client, *case) for client in clients]
                results = [job.result() for job in jobs]
                passed = all(results) and passed
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
