"""Replay sealed deliveries and writer outcomes through local and imported helpers."""
from collections import defaultdict
import json
import os
from pathlib import Path
import shutil
import tempfile

from surface.tests.fixtures.sources import load_fixture
from surface.tests.owned_wrapper_cases import CORE, native, reference, run

TESTS = CORE.parent / "surface/tests"
PRIVATE = TESTS / "modules/private-envelope-returns"
PUBLIC = TESTS / "modules/public-envelope-returns"
WRITER = TESTS / "match-return-arms"
writer = load_fixture("writer_cases", WRITER / "runtime.py")


def rows(path):
    return json.loads(path.read_text())["rows"]


def observe(row, ref):
    return dict(id=row["id"], inputs=row["inputs"], expected=dict(
        native_ok=ref["ok"], words=ref["words"], reference_elements_held=ref["elements_held"]))


def tickets():
    direct = rows(PRIVATE / "CASES.json")
    chain = rows(PRIVATE.with_name("private-envelope-call-returns") / "CASES.json")
    for entry, cases in (("receive", direct), ("receive_direct", chain), ("receive_chain", chain)):
        for row in cases:
            yield entry, row


def deliveries(work):
    source = PRIVATE / "receive.vive"
    scripts, calls = [], []
    for entry, row in tickets():
        scripts.append((entry, observe(row, row["expected_reference"])))
        out = row["expected_native"]
        calls.append((entry, dict(row, expected=dict(
            native_ok=out["ok"], words=out["words"], pointer_words=out["raw_words"]))))
    reference(work, scripts, source)
    native(work, calls, source, blank=(65261, 65261))


def reports():
    effects = {row["id"]: row for row in rows(writer.OWNERS)}
    for family, packet in (("direct", PUBLIC), ("chain", PUBLIC.with_name("public-envelope-call-returns"))):
        for row in rows(packet / "CASES.json"):
            for client, reply in row["clients"].items():
                yield family + "_" + client, row, reply, effects[row["effects_id"]]


def scripts(work):
    for source in (PUBLIC / "client.vive", PUBLIC / "policy.vive", WRITER / "owning-candidate.vive"):
        path = work / source.relative_to(TESTS)
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(source, path)
    groups = defaultdict(list)
    for entry, row, reply, effect in reports():
        leaves = "\n".join(writer.scripted_writer(effect["actions"], **effect["model_flags"])) + "\n"
        groups[leaves].append((entry, observe(row, reply)))
    for leaves, cases in groups.items():
        (work / WRITER.name / "writer.vive").write_text(leaves)
        yield work / PUBLIC.relative_to(TESTS) / "client.vive", cases


def files(work, flags):
    groups = defaultdict(list)
    for entry, row, reply, effect in reports():
        groups[entry].append((row, reply, effect["expected_native"]["actor"]))
    for entry, cases in groups.items():
        run(CORE / ".lake/build/bin/nativeC", "export-many", PUBLIC / "client.vive", work,
            entry, "vive_writer_run", entry, "vive_writer_value", "--value-root", "vive_writer_value",
            "--trust-foreign-module", WRITER / "writer.vive")
        binary = work / "call"
        for value in (False, True):
            root = (["-DVALUE_ROOT", "-DBW_FUNCTION=vive_writer_value",
                     '-DBW_HEADER="vive_writer_value.h"', "-DBW_RESULT=vive_writer_value_result",
                     "-DBW_WORD=out0", work / "vive_writer_value.c"] if value
                    else [work / "vive_writer_run.c"])
            run(os.environ.get("CC", "cc"), "-std=c11", "-D_POSIX_C_SOURCE=200809L", *flags,
                "-I", CORE / "runtime", "-I", writer.ACTOR, "-I", work,
                "-include", writer.ACTOR / "writer_actor.h", *root,
                writer.ACTOR / "writer_actor.c", PUBLIC / "host.c", "-o", binary)
            for row, reply, actor in cases:
                actual = json.loads(run(binary, row["actor_scenario"], *row["inputs"]))
                expected = dict(ok=reply["ok"], words=reply["words"], actor=actor,
                                raw_words=[0] if value and not reply["ok"] else reply["raw_words"])
                assert actual == expected, (entry, row["id"], flags, actual, expected)
    print(f"Matched {sum(map(len, groups.values()))} writer rows in both layouts at {' '.join(flags)}.")


def main():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        deliveries(work)
        for source, batch in scripts(work):
            reference(work, batch, source)
        print("Reference results, faults and held counts matched for both providers.")
        for flags in (["-O0"], ["-O2"], ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]):
            files(work, flags)


if __name__ == "__main__":
    main()
