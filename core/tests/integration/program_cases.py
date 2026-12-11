"""Compare a standalone Core program in Reference and compiled native code."""
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

from core.tools.observations import first_difference

CORE = Path(__file__).resolve().parents[2]
TOOLS = CORE / ".lake/build/bin"
RUNTIME = CORE / "runtime"


def run(*args):
    return subprocess.check_output(args, cwd=CORE, text=True)


@dataclass(frozen=True)
class Program:
    executable: Path
    reference: tuple

    def compare(self, options=()):
        expected = json.loads(run(*self.reference, *options))
        actual = json.loads(run(self.executable, *options))
        diff = first_difference(expected, actual)
        assert not diff, f"{self.executable.name} {options}: {diff}"
        return actual


class Programs:
    """Share the observation runtime among programs built in one client directory."""

    def __init__(self, work, cc, reference):
        self.work = work
        self.reference = reference
        self.cc = (cc, "-std=c11", "-O2", "-pthread", "-DVIVE_OBSERVE=1", "-I", RUNTIME)
        self.runtime = work / "runtime.o"
        run(*self.cc, "-c", RUNTIME / "runtime.c", "-o", self.runtime)

    def build(self, source, *, observe=True):
        mode = ("--observe",) if observe else ()
        exe = self.work / source.stem
        unit = exe.with_suffix(".c")
        unit.write_text(run(TOOLS / "nativeC", *mode, source))
        run(*self.cc, unit, self.runtime, "-o", exe)
        return Program(exe, (*self.reference, source, *mode))
