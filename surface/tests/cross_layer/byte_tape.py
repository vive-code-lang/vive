"""Exercise a checked Surface export with one borrowed byte view and scalar words."""
import ctypes
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess

from surface.tests.cross_layer import view_clients

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / "core"
REFERENCE = ROOT / "surface/tests/libraries/byte-values/Reference.lean"


@dataclass
class Case:
    name: str
    data: bytes
    inputs: tuple[int, ...]
    words: tuple[int, ...] | None
    final: bytes

    def reference(self):
        return dict(id=self.name, ok=self.words is not None, words=list(self.words or ()), fault=None,
                    bytes=list(self.final), memory_count=1, allocations=0, owners_created=0,
                    owners_released=[], elements_held=0)


@dataclass
class Entry:
    name: str
    mutable: bool
    outputs: int
    cases: list[Case]


def run(args, cwd=ROOT):
    result = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE, check=True)
    return result.stdout


def observe(library, entry, mode, *, report=None, save=None, symbol='vive_byte_tape', client=None):
    byte, word = ctypes.c_uint8, ctypes.c_uint64
    byte_pointer = ctypes.POINTER(byte)
    function = getattr(ctypes.CDLL(str(library)), symbol)
    function.restype = ctypes.c_bool
    function.argtypes = [byte_pointer, ctypes.c_size_t, *([word] * len(entry.cases[0].inputs)),
                         *([ctypes.POINTER(word)] * entry.outputs)]
    sentinels = tuple(0xeb0900febcfd0000 + index for index in range(entry.outputs))
    prefix, suffix = b"\x47\x65", b"\xde\xad\x24"
    for case in entry.cases:
        data = prefix + case.data + suffix
        backing = (byte * len(data)).from_buffer_copy(data)
        outputs = [word(value) for value in sentinels]
        ok = function(ctypes.cast(ctypes.byref(backing, len(prefix)), byte_pointer), len(case.data),
                      *case.inputs, *(ctypes.byref(value) for value in outputs))
        actual = ok, tuple(value.value for value in outputs), bytes(backing)
        expected = (case.words is not None, case.words if case.words is not None else sentinels,
                    prefix + case.final + suffix)
        if report is not None:
            report['native'].append(dict(client=client, entry=entry.name, route=mode[0], optimization=mode[1],
                id=case.name, ok=ok, raw_outputs=list(actual[1]), backing=list(actual[2]),
                expected=dict(ok=expected[0], raw_outputs=list(expected[1]), backing=list(expected[2]))))
            if save is not None:
                save()
        if actual != expected:
            raise ValueError((entry.name, mode, case.name, actual, expected))


def check(project, entries, work, *, lake, cc=None, report=None, save=None, tools_core=None):
    """Use the frontend, Reference imports, native emitter and runtime from one Core checkout."""
    cc = cc or os.environ.get("CC", "clang")
    core = Path(tools_core).resolve() if tools_core is not None else CORE
    work.mkdir(parents=True, exist_ok=True)
    cases = [(entry, case) for entry in entries for case in entry.cases]
    for route, program, names in view_clients.routes(project, [e.name for e in entries], work, core, run):
        tape = work / (route + '.json')
        tape.write_text(json.dumps([dict(id=case.name, bytes=list(case.data), inputs=case.inputs,
                                         mutable=entry.mutable, procedure=names[entry.name])
                                    for entry, case in cases]))
        rows = json.loads(run(['env', f'VIVE_LIBRARY_ROOT={core.parent}', lake, 'env', 'lean', '--run',
                               REFERENCE, program, tape], core))
        for (entry, case), actual in zip(cases, rows, strict=True):
            expected = case.reference()
            if report is not None:
                report['reference'].append(dict(client=project.stem, entry=entry.name, route=route, observed=actual,
                                                expected=expected))
                if save is not None:
                    save()
            if actual != expected:
                raise ValueError((entry.name, route, case.name, actual, expected))
        for opt, library in view_clients.libraries(program, names, work/route, cc, core, run):
            for entry in entries:
                observe(library, entry, (route, opt), report=report, save=save,
                        symbol='vive_' + entry.name, client=project.stem)


def main(projects):
    view_clients.main(check, projects)
