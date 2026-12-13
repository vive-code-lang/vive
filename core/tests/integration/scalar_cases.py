"""Compare scalar results and refusals in Reference and generated C."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
from dataclasses import dataclass
import os
from pathlib import Path
import tempfile

from .native_workers import load_workers
from .reference_cases import Call, check_calls

CORE = Path(__file__).resolve().parents[2]


def workers(root, source, *names):
    """Compile the selected entries together, in their requested order."""
    lib = load_workers(CORE, os.environ.get('CC', 'clang'), root, source, names=names)
    return [getattr(lib, 'vive_' + name) for name in names]


@dataclass
class Probe:
    name: str
    inputs: list[type]
    output: type | tuple[type, ...]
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
        types = probe.output if isinstance(probe.output, tuple) else (probe.output,)
        fn.argtypes, fn.restype = [*probe.inputs, *map(c.POINTER, types)], c.c_bool
        for *args, expected in (*probe.cases, *probe.native_only):
            outputs = [ty(73 + i) for i, ty in enumerate(types)]
            # A refusal must leave every destination untouched.
            values = [expected] if len(types) == 1 else expected
            if expected is None:
                values = [v.value for v in outputs]
            ok = fn(*native_args(args), *map(c.byref, outputs))
            got = (ok, [v.value for v in outputs])
            want = (expected is not None, values)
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
