"""Compare typed lane maps against independent expectations in Reference and C."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
from dataclasses import dataclass
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
from typing import Callable

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Frame, check_native, check_reference


@dataclass
class Fixture:
    source: Path
    cases: list[Frame]
    # The alternate C configuration can exercise a subset of the same workers.
    alternate: tuple[list[Frame], tuple[str, ...]] | None = None
    extra_workers: tuple[str, ...] = ()
    extra_sources: tuple[Path, ...] = ()
    probe: Callable[[ct.CDLL], None] | None = None

    def workers(self, cases):
        return sorted({f.name for f in cases}) + list(self.extra_workers)

    def check_variant(self, work, cc, cases, flags=()):
        units = [work / ("vive_test_" + name + ".c") for name in self.workers(cases)]
        lib = work / ("alternate.so" if flags else "native.so")
        arch = platform.machine().lower()
        target = "-mcpu=native" if arch in ("arm64", "aarch64") else "-march=native"
        subprocess.run([cc, "-std=c11", "-O3", target, *flags, "-shared", "-fPIC", "-pthread",
                        "-I", CORE / "runtime", *units, *self.extra_sources, CORE / "runtime/runtime.c",
                        "-lm", "-o", lib], check=True)
        image = ct.CDLL(str(lib))
        check_native(image, "vive_test_", cases, left=b"\xa9", right=b"\xef", null_empty=True)
        if self.probe:
            self.probe(image)


def run(*fixtures):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-typed-lanes-") as tmp, ThreadPoolExecutor() as pool:
        work = Path(tmp)
        groups = [fixture(work) for fixture in fixtures]
        jobs = []
        for group in groups:
            out = work / group.source.stem
            out.mkdir()
            pairs = [arg for name in group.workers(group.cases) for arg in (name, "vive_test_" + name)]
            subprocess.run([args.bin_dir / "nativeC", "export-many", group.source, out, *pairs], check=True)
            jobs.append(pool.submit(group.check_variant, out, args.cc, group.cases))
            if group.alternate:
                jobs.append(pool.submit(group.check_variant, out, args.cc, *group.alternate))
        for group in groups:
            check_reference(group.source, group.cases, work / (group.source.stem + ".frames"), CORE, args.lake)
        for job in jobs:
            job.result()
