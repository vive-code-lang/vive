"""Replay a collection worker's four output words and allocation events."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from surface.tests.fixtures.core import BIN, collection_rows
from surface.tests.stdlib.native_resource_replay import observer_source

RUNTIME = Path(__file__).resolve().parents[3] / "core/runtime"


def check_source(source):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "query.vive"
        path.write_text(source)
        return subprocess.run([BIN / "vive", "check", path], capture_output=True, text=True)


def word_histories(test, source, packet, entry="run"):
    cases = json.loads((packet / "CASES.json").read_text())["cases"]
    reference = collection_rows(source, cases, entry=entry)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        unit = subprocess.check_output([BIN / "nativeC", "export", source, entry, "vive_history"])
        (work / "unit.c").write_bytes(unit)
        observer = work / "observer.c"
        observer.write_text(observer_source("vive_history", len(cases[0]["inputs"])))
        binary = work / "history"
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", RUNTIME,
                        observer, "-o", binary], check=True)
        tape = "".join(" ".join(map(str, [*row["inputs"], row["deny_allocation"]])) + "\n" for row in cases)
        output = subprocess.check_output([binary], input=tape, text=True)
    native = map(json.loads, output.splitlines())
    for case, ref, compiled in zip(cases, reference, native, strict=True):
        with test.subTest(entry=entry, case=case["id"]):
            test.assertEqual(ref, case["reference_expected"])
            test.assertEqual(compiled, case["expected"])
