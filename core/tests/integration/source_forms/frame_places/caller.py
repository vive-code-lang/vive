"""Replay scalar framed entries and inspect their source proofs."""
import ctypes
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parents[1]
CORE = HERE.parents[2]
BIN = CORE / '.lake/build/bin'
SOURCE = HERE / 'frame_places.vive'
CASES = [(0, 7), (32, 2), (225, 13), (15, 2**64 - 15)]

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.scalar_cases import Probe, check_probes


def check_framed(path, name):
    report = subprocess.check_output([BIN / 'vive', 'coverage', path, name])
    proof = json.loads(report)['exports'][0]['proofs']['sourceFramed']
    assert proof['status'] == 'proved', (name, proof['firstUnsupported'])


def run_cases(source, **entries):
    word = ctypes.c_uint64
    check_probes(source, [Probe(name, [word], word, cases) for name, cases in entries.items()])


def run(*scenarios):
    for scenario in scenarios:
        with tempfile.TemporaryDirectory() as tmp:
            # Compute relative imports from the same physical directory as the loader.
            scenario(Path(tmp).resolve())
