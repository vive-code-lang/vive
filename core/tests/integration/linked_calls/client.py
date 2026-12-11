"""Fixtures and observations shared by the linked-call clients."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

FIXTURES = Path(__file__).resolve().parent
sys.path.insert(0, str(FIXTURES.parents[3]))
from core.tests.integration.program_cases import CORE, RUNTIME, TOOLS, Programs, run

ROOT = FIXTURES / "main.vive"
VIVE = TOOLS / "vive"
NATIVE = TOOLS / "nativeC"
CC = os.getenv("CC", "cc")
FLAGS = ("-O2", "-std=c11", "-pthread", "-I", RUNTIME)


def reject(path, reason):
    result = subprocess.run([VIVE, "check", path], capture_output=True, text=True)
    assert result.returncode == 1 and reason in result.stderr, result


def service(programs, source, cases, *, observe=False):
    run(VIVE, "check-exe", source)
    program = programs.build(source, observe=observe)
    observations = []
    for options, status, words in cases:
        result = program.compare(options)
        assert (result["status"], [row["word"] for row in result["rows"]]) == (status, words), (source, options, result)
        observations.append(result)
    return observations


def replay(check):
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
