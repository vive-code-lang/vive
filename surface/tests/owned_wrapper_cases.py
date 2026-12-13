"""Replay wrapper custody through Reference and both native result layouts."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent / "records/owned-wrappers"
CORE = HERE.parents[3] / "core"
SOURCE = HERE / "owners.vive"

ENTRIES = {
    "source-candidate": "source", "take-helpers": "take_helpers", "returns": "returns",
    "factories": "factories", "rewrap": "rewrap", "call-returns": "call_returns",
    "record-metadata": "metadata", "source-terminal-errors": "terminal_errors",
    "result-candidate": "candidate", "result-propagation": "propagation",
    "result-stored": "stored", "result-consumers": "consumers", "result-forwarders": "forwarders",
}


def cases():
    for packet, entry in ENTRIES.items():
        for row in json.loads((HERE / packet / "CASES.json").read_text())["cases"]:
            yield entry, row


def run(*argv):
    return subprocess.check_output(list(map(str, argv)), text=True, cwd=CORE,
                                   env=dict(os.environ, VIVE_LIBRARY_ROOT=str(CORE.parent)))


def reference(work, rows):
    tape = work / "inputs.json"
    tape.write_text(json.dumps([
        dict(id=row["id"], procedure=entry, inputs=[dict(kind="word", value=v) for v in row["inputs"]])
        for entry, row in rows]))
    observer = HERE.parents[1] / "host-ordering/HostReference.lean"
    actual = json.loads(run("lake", "env", "lean", "--run", observer, SOURCE, tape))
    for (entry, row), result in zip(rows, actual, strict=True):
        wanted = row["expected"]
        expected = dict(id=row["id"], ok=wanted["native_ok"], words=wanted["words"],
                        fault=None, elements_held=wanted["reference_elements_held"])
        assert {key: result[key] for key in expected} == expected, (entry, result, expected)


def native(work, rows):
    pairs, value_roots = [], []
    declarations = ["#include <stdbool.h>", "#include <stdint.h>"]
    body = ["#include <inttypes.h>", "#include <stdio.h>"]
    for entry, arity in {entry: len(row["inputs"]) for entry, row in rows}.items():
        pointer, value = "vive_pointer_" + entry, "vive_value_" + entry
        pairs.extend([entry, pointer, entry, value])
        value_roots.extend(["--value-root", value])
        params = ", ".join(["uint64_t"] * arity + ["uint64_t *"] * 2)
        declarations.append(f"extern bool {pointer}({params});")
        body.append(f'#include "{value}.h"')
    run(CORE / ".lake/build/bin/nativeC", "export-many", SOURCE, work, *pairs, *value_roots)
    body.append("int main(void) {")
    for entry, row in rows:
        argv = ", ".join(map(str, row["inputs"]))
        body.extend([
            "{ uint64_t tag = 987654321, payload = 987654322;",
            f"bool ok = vive_pointer_{entry}({argv}, &tag, &payload);",
            f"struct vive_value_{entry}_result v = vive_value_{entry}({argv});",
            'printf("%d %" PRIu64 " %" PRIu64 " %d %" PRIu64 " %" PRIu64 "\\n",',
            "       ok, tag, payload, v.ok, v.out_tag, v.out_payload); }",
        ])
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
            pointer = wanted.get("pointer_words", words if ok else [987654321, 987654322])
            value = wanted.get("value_root_words", words if ok else [0, 0])
            assert list(map(int, line.split())) == [ok, *pointer, ok, *value], (entry, row, flags, line)
        print(f"Matched {len(rows)} cases with both native layouts at {' '.join(flags)}.")


def main():
    rows = list(cases())
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        reference(work, rows)
        print(f"Matched {len(rows)} Reference calls and held element counts.")
        native(work, rows)


if __name__ == "__main__":
    main()
