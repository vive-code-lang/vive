"""Compare scalar results and refusals in Reference and generated C."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import tempfile

from .reference_cases import Call, check_calls

CORE = Path(__file__).resolve().parents[2]
NATIVE = CORE / '.lake/build/bin/nativeC'


def workers(root, source, *names):
    """Compile the selected entries together, in their requested order."""
    # dlopen reuses an existing handle if a second export uses the same path.
    work = Path(tempfile.mkdtemp(dir=root))
    pairs = [arg for name in names for arg in (name, 'vive_' + name)]
    subprocess.run([NATIVE, 'export-many', source, work, *pairs], check=True)
    image = work / 'workers.so'
    subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-O2', '-shared', '-fPIC',
                    '-I', CORE / 'runtime', *work.glob('*.c'), '-o', image], check=True)
    lib = c.CDLL(str(image))
    return [getattr(lib, 'vive_' + name) for name in names]


@dataclass
class Probe:
    name: str
    inputs: list[type]
    output: type
    cases: list[tuple]
    source: Path | None = None
    native_only: tuple[tuple, ...] = ()


def native_args(args):
    for arg in args:
        if isinstance(arg, bytes):
            yield c.create_string_buffer(arg)
            yield len(arg)
        else:
            yield arg


def native(root, source, probes):
    functions = workers(root, source, *(p.name for p in probes))
    for probe, fn in zip(probes, functions, strict=True):
        fn.argtypes, fn.restype = [*probe.inputs, c.POINTER(probe.output)], c.c_bool
        for *args, expected in (*probe.cases, *probe.native_only):
            result = probe.output(73)
            ok = fn(*native_args(args), c.byref(result))
            got = (ok, result.value)
            # A refusal must leave the caller's fresh result untouched.
            want = (False, 73) if expected is None else (True, expected)
            assert got == want, (probe.name, args, want, got)


def reference(source, probes):
    calls = []
    for probe in probes:
        for *args, value in probe.cases:
            inputs = tuple('hex:' + a.hex() if isinstance(a, bytes) else a for a in args)
            calls.append(Call(probe.name, inputs, value))
    check_calls(source, calls, CORE)


def check_probes(default, probes):
    groups = defaultdict(list)
    for probe in probes:
        groups[probe.source or default].append(probe)
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor() as pool:
        jobs = []
        for source, group in groups.items():
            jobs.append(pool.submit(native, Path(tmp), source, group))
            jobs.append(pool.submit(reference, source, group))
        for job in jobs:
            job.result()
    count = sum(len(p.cases) for group in groups.values() for p in group)
    print(f'Reference and native C matched {count} scalar outcomes.')
