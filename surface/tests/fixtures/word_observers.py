"""Compare independent scalar publications with Reference and two native ABI layouts."""
import json
import os
from pathlib import Path
import subprocess

from core.tests.integration.reference_cases import Call, check_calls

CORE = Path(__file__).resolve().parents[3] / "core"


def run(*argv):
    return subprocess.check_output(list(map(str, argv)), text=True, cwd=CORE,
                                   env=dict(os.environ, VIVE_LIBRARY_ROOT=str(CORE.parent)))


def check_words(source, rows):
    calls = []
    for entry, row in rows:
        words = row["expected"]["words"]
        value = words[0] if len(words) == 1 else words or None
        calls.append(Call(entry, tuple(row["inputs"]), value))
    check_calls(source, calls, CORE)


def reference(work, rows, source):
    tape = work / "inputs.json"
    tape.write_text(json.dumps([
        dict(id=row["id"], procedure=entry, inputs=[dict(kind="word", value=v) for v in row["inputs"]])
        for entry, row in rows]))
    observer = CORE.parent / "surface/tests/host-ordering/HostReference.lean"
    actual = json.loads(run("lake", "env", "lean", "--run", observer, source, tape))
    for (entry, row), result in zip(rows, actual, strict=True):
        wanted = row["expected"]
        expected = dict(id=row["id"], ok=wanted["native_ok"], words=wanted["words"],
                        fault=None, elements_held=wanted["reference_elements_held"])
        assert {key: result[key] for key in expected} == expected, (entry, result, expected)


def native(work, rows, source, *, fields=None, blank=(987654321, 987654322)):
    pairs, value_roots = [], []
    declarations = ["#include <stdbool.h>", "#include <stdint.h>"]
    body = ["#include <inttypes.h>", "#include <stdio.h>"]
    outputs = dict.fromkeys((entry for entry, _ in rows), ("tag", "payload"))
    outputs.update(fields or {})
    for entry, arity in {entry: len(row["inputs"]) for entry, row in rows}.items():
        pointer, value = "vive_pointer_" + entry, "vive_value_" + entry
        pairs.extend([entry, pointer, entry, value])
        value_roots.extend(["--value-root", value])
        params = ", ".join(["uint64_t"] * arity + ["uint64_t *"] * len(outputs[entry]))
        declarations.append(f"extern bool {pointer}({params});")
        body.append(f'#include "{value}.h"')
        inputs = [f"x{i}" for i in range(arity)]
        args = ", ".join("uint64_t " + arg for arg in inputs) or "void"
        published = outputs[entry]
        pointers = [f"&out[{i}]" for i in range(len(published))]
        body.extend([
            f"static void call_{entry}({args}) {{",
            f"uint64_t out[] = {{{', '.join(map(str, blank))}}};",
            f"bool ok = {pointer}({', '.join(inputs + pointers)});",
            f"struct {value}_result v = {value}({', '.join(inputs)});",
            'printf("%d", ok);',
            *[f'printf(" %" PRIu64, out[{i}]);' for i in range(len(published))],
            'printf(" %d", v.ok);',
            *[f'printf(" %" PRIu64, v.out_{name});' for name in published],
            'puts(""); }',
        ])
    run(CORE / ".lake/build/bin/nativeC", "export-many", source, work, *pairs, *value_roots)
    body.append("int main(void) {")
    for entry, row in rows:
        argv = ", ".join(f"UINT64_C({arg})" for arg in row["inputs"])
        body.append(f"call_{entry}({argv});")
    body.append("}")
    (work / "client.c").write_text("\n".join(body))
    header = work / "prototypes.h"
    header.write_text("\n".join(declarations))
    profiles = (["-O0"], ["-O2"], ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])
    for flags in profiles:
        binary = work / "call"
        run(os.environ.get("CC", "cc"), "-std=c11", *flags, "-I", CORE / "runtime",
            "-include", header, *sorted(work.glob("*.c")), "-o", binary)
        for (entry, row), line in zip(rows, run(binary).splitlines(), strict=True):
            wanted = row["expected"]
            ok = int(wanted["native_ok"])
            words = wanted["words"]
            pointer = wanted.get("pointer_words", words if ok else blank[:len(outputs[entry])])
            value = wanted.get("value_root_words", words if ok else [0] * len(outputs[entry]))
            assert list(map(int, line.split())) == [ok, *pointer, ok, *value], (entry, row, flags, line)
        print(f"Matched {len(rows)} cases with both native layouts at {' '.join(flags)}.")
