"""Run the Surface Paeth predictor through the checked interpreter and native compiler."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import itertools
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
ROOT = PORT.parents[1]
SURFACE = ROOT / "surface"
sys.path.insert(0, str(PORT))
sys.path.insert(0, str(SURFACE))
from compiler.native_driver import observe
from fixtures import execute, verify_reference
from png_check import chunk
from reference import REVISION


def png_oracle(reference, triples):
    # Each unfiltered row resets the upper neighbors. The Paeth row reconstructs
    # its left input, then its zero residual exposes the predictor itself.
    scanlines = bytearray()
    for left, up, corner in triples:
        scanlines.extend((0, corner, up, 4, (left - corner) & 255, 0))
    header = struct.pack(">IIBBBBB", 2, 2 * len(triples), 8, 0, 0, 0, 0)
    image = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", header) + chunk(b"IDAT", zlib.compress(scanlines)) + chunk(b"IEND", b"")
    raw = execute([reference, "-v", "error", "-xerror", "-threads", "1", "-f", "image2pipe", "-c:v", "png",
                   "-i", "pipe:0", "-frames:v", "1", "-c:v", "rawvideo", "-pix_fmt", "gray", "-f", "rawvideo", "pipe:1"], image)
    assert len(raw) == len(triples) * 4
    for i, (left, up, corner) in enumerate(triples):
        assert raw[4*i:4*i+3] == bytes((corner, up, left))
    return raw[3::4]


def check(case):
    triple, expected = case
    # The explicit package path also works when the user sets PYTHONSAFEPATH.
    env = {**os.environ, "PYTHONPATH": str(SURFACE)}
    flags = [HERE / "paeth.vive", "--entry", "paeth", "--inputs", json.dumps(triple)]
    expected_obs = {"status": "trap"} if expected is None else {"status": "ok", "value": expected}
    run = subprocess.run([SURFACE / "vive", "run", *flags], capture_output=True, env=env)
    interpreter = json.loads(run.stdout)
    assert run.returncode == int(expected is None) and interpreter == expected_obs, (triple, run.stderr, interpreter)
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "paeth"
        subprocess.run([SURFACE / "vive", "build", *flags, "--opt", "2", "--output", binary],
                       stdout=subprocess.DEVNULL, check=True, env=env)
        native = subprocess.run([binary], capture_output=True, text=True)
        observation = observe(native.stdout, "Octet")
        assert observation == expected_obs, (triple, native.stderr, observation)
    return {"neighbors": triple, "expected": expected_obs, "reference": interpreter, "native": observation}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", type=Path, required=True, help="pinned stock FFmpeg with the PNG decoder")
    parser.add_argument("--source-revision", required=True, help="checked-out Vive and test source revision")
    parser.add_argument("--report", type=Path)
    parser.add_argument("-j", type=int, default=2)
    args = parser.parse_args()
    reference = args.ffmpeg.resolve()
    assert not any("--enable-libvive" in line for line in verify_reference(reference))
    triples = list(itertools.product((0, 127, 255), repeat=3))
    triples += [(0, 3, 1), (3, 0, 1), (255, 249, 253), (249, 255, 253), (127, 128, 127), (0, 255, 128)]
    rng = random.Random(239)
    triples += [tuple(rng.randrange(256) for _ in range(3)) for _ in range(12)]
    tests = list(zip(triples, png_oracle(reference, triples)))
    tests += [(bad, None) for bad in [(256, 0, 0), (0, 256, 0), (0, 0, 256)]]
    with ThreadPoolExecutor(args.j) as workers:
        rows = list(workers.map(check, tests))
    report = {"ffmpeg_revision": REVISION, "vive_revision": args.source_revision,
              "surface_profile": "scalar-0", "stock_png_predictors": len(triples), "domain_traps": 3,
              "native_opt": 2, "binding": "Each input triple is bound during emission.", "cases": rows}
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(triples)} stock PNG predictors and 3 domain refusals matched Surface/Core reference and native execution.")
