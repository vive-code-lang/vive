"""Compare C pointer results and Reference allocation effects to the independent record cases."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

RECORDS = Path(__file__).resolve().parents[1]
CORE = RECORDS.parents[2] / "core"


def examples(folder):
    facts = json.loads((folder / "CASES.json").read_text())
    for example in facts["accepted"]:
        rows = [row for row in facts["behaviors"] if row["accepted"] == example["id"]]
        yield folder / example["files"]["source.vive"], rows


def native(work, examples):
    unit, binary = work / "unit.c", work / "observe"
    count = 0
    for source, rows in examples:
        unit.write_bytes(subprocess.check_output([CORE / ".lake/build/bin/nativeC", "export",
                                                  source, "run", "vive_records"]))
        subprocess.run([os.environ.get("CC", "cc"), "-O2", "-std=c11", "-I", CORE / "runtime",
                        "-I", work, RECORDS / "observer.c", "-o", binary], check=True)
        tape = "".join(f"{n} {flag}\n" for n, flag in (row["inputs"] for row in rows))
        lines = subprocess.check_output([binary], input=tape, text=True).splitlines()
        for row, line in zip(rows, lines, strict=True):
            actual = json.loads(line)
            if actual != row["expected"]:
                raise AssertionError((source, row["id"], actual, row["expected"]))
            count += 1
    print(f"Matched {count} native record results and output places.")


def effects(work, actors):
    tick = os.path.relpath(RECORDS / "bindings/actor/tick.vive", work)
    imports, procedures, calls, expected = [f'import "{tick}" (Wide)'], [], [], []
    for i, (source, rows) in enumerate(actors):
        entry = f"actor{i}"
        imports.append(f'import "{os.path.relpath(source, work)}" as m{i}')
        procedures.append(f"pub fn {entry}(n:Wide, flag:bool):Wide => m{i}.run(n, flag)?")
        for row in rows:
            n, flag = row["inputs"]
            calls.append({"id": row["id"], "procedure": entry,
                          "inputs": [{"kind": "word", "value": n}, {"kind": "boolean", "value": bool(flag)}]})
            facts = row["expected_reference"]
            expected.append({"id": row["id"], "ok": facts["status"] == "returned", "words": facts["words"],
                             "allocations": facts["allocation_attempts"], "elements_held": facts["elements_held"],
                             "fault": facts["fault"]})
    program, tape = work / "actors.vive", work / "calls.json"
    program.write_text("\n".join(imports + procedures))
    tape.write_text(json.dumps(calls))
    observer = RECORDS.parent / "host-ordering/HostReference.lean"
    replies = subprocess.check_output(["lake", "env", "lean", "--run", observer, program, tape],
                                      cwd=CORE, env={**os.environ, "VIVE_LIBRARY_ROOT": str(CORE.parent)})
    for want, actual in zip(expected, json.loads(replies), strict=True):
        if {name: actual[name] for name in want} != want:
            raise AssertionError((actual, want))
    print(f"Matched {len(calls)} Reference allocation and release histories.")


if __name__ == "__main__":
    groups = [RECORDS / name for name in ("bindings", "patterns")]
    plain = [example for group in groups for example in examples(group)]
    actors = [example for group in groups for example in examples(group / "actor")]
    with TemporaryDirectory() as tmp:
        native(Path(tmp), plain + actors)
        effects(Path(tmp), actors)
