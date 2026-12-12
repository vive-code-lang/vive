"""Exercise a checked Surface export with one borrowed byte view and scalar words."""
import ctypes
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys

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


def observe(library, entry, mode, *, report=None, save=None):
    byte, word = ctypes.c_uint8, ctypes.c_uint64
    byte_pointer = ctypes.POINTER(byte)
    function = ctypes.CDLL(str(library)).vive_byte_tape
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
            report['native'].append(dict(entry=entry.name, route=mode[0], optimization=mode[1],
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
    tools = core / ".lake/build/bin"
    frontend = tools / "surfaceCompiler"
    run([frontend, "check", project])
    for entry in entries:
        for route in ("inline", "shared"):
            out = work / route / entry.name
            out.mkdir(parents=True)
            program = out / "program.vive"
            run([frontend, "emit-core-export", project, "--entry", entry.name,
                 "--calls", route, "--output", program])
            run([tools / "vive", "check", program])
            tape = out / "inputs.json"
            tape.write_text(json.dumps([dict(id=case.name, bytes=list(case.data), inputs=case.inputs,
                                             mutable=entry.mutable) for case in entry.cases]))
            rows = json.loads(run([lake, "env", "lean", "--run", REFERENCE, program, "surface_export", tape], core))
            for case, actual in zip(entry.cases, rows, strict=True):
                expected = case.reference()
                if report is not None:
                    report['reference'].append(dict(entry=entry.name, route=route, observed=actual,
                                                    expected=expected))
                    if save is not None:
                        save()
                if actual != expected:
                    raise ValueError((entry.name, route, case.name, actual, expected))
            unit = out / "export.c"
            unit.write_text(run([tools / "nativeC", "export", program, "surface_export", "vive_byte_tape"]))
            darwin = sys.platform == "darwin"
            for opt in ("O0", "O3"):
                library = out / (opt + (".dylib" if darwin else ".so"))
                run([cc, "-std=c11", "-" + opt, "-fPIC", "-dynamiclib" if darwin else "-shared",
                     "-I", core / "runtime", unit, "-o", library])
                observe(library, entry, (route, opt), report=report, save=save)
        count = len(entry.cases)
        print(f"{entry.name}: {2 * count} Reference, {4 * count} native", flush=True)
