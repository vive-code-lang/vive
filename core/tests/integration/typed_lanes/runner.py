"""Compare typed lane maps against independent expectations in Reference and C."""
import argparse
from collections import defaultdict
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

    def check_variant(self, work, lib, cc, cases, flags=()):
        units = [work / ("vive_test_" + name + ".c") for name in self.workers(cases)]
        arch = platform.machine().lower()
        target = "-mcpu=native" if arch in ("arm64", "aarch64") else "-march=native"
        subprocess.run([cc, "-std=c11", "-O3", target, *flags, "-shared", "-fPIC", "-pthread",
                        "-I", CORE / "runtime", *units, *self.extra_sources,
                        "-lm", "-o", lib], check=True)
        image = ct.CDLL(str(lib))
        check_native(image, "vive_test_", cases, left=b"\xa9", right=b"\xef", null_empty=True)
        if self.probe:
            self.probe(image)


def map_fixture(cases, *, native_only=(), **probes):
    alternate = None
    if sys.platform == "linux" and platform.machine() == "x86_64":
        alternate = (cases, ("-march=x86-64", '-DVIVE_TARGET_CLONES="avx512f"', "-Werror=psabi"))
    return Fixture(HERE / "maps.vive", [*cases, *native_only], alternate=alternate, **probes)


def run(*fixtures):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-typed-lanes-") as tmp, ThreadPoolExecutor() as pool:
        work = Path(tmp)
        sources = defaultdict(list)
        for fixture in fixtures:
            group = fixture(work)
            sources[group.source].append(group)
        jobs = []
        for source, groups in sources.items():
            out = work / source.stem
            out.mkdir()
            workers = sorted({name for group in groups for name in group.workers(group.cases)})
            pairs = [arg for name in workers for arg in (name, "vive_test_" + name)]
            subprocess.run([args.bin_dir / "nativeC", "export-many", source, out, *pairs], check=True)
            for i, group in enumerate(groups):
                jobs.append(pool.submit(group.check_variant, out, out / f"{i}.so", args.cc, group.cases))
                if group.alternate:
                    jobs.append(pool.submit(group.check_variant, out, out / f"{i}-alt.so", args.cc, *group.alternate))
        for source, groups in sources.items():
            frames = [f for group in groups for f in group.cases]
            check_reference(source, frames, work / (source.stem + ".frames"), CORE, args.lake)
        for job in jobs:
            job.result()
