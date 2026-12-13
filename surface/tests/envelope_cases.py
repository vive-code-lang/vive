"""Replay sealed deliveries and writer outcomes through local and imported helpers."""
from collections import defaultdict
import json
import os
from pathlib import Path
import shutil
import tempfile

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.fixtures.sources import load_fixture
from surface.tests.owned_wrapper_cases import CORE, native, reference, run

TESTS = CORE.parent / "surface/tests"
PRIVATE = TESTS / "modules/private-envelope-returns"
PUBLIC = TESTS / "modules/public-envelope-returns"
CONSUMERS = TESTS / "modules/public-owning-consumers"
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


def optional():
    for row in rows(PRIVATE.with_name("optional-owning-consumers") / "CASES.json"):
        entry = "early" if row["placement"] == "before" else "late"
        yield entry + ("_bad" if row["bad_scalar"] else ""), row


def deliveries(work):
    source = PRIVATE / "receive.vive"
    scripts, calls = [], []
    for entry, row in [*tickets(), *optional()]:
        scripts.append((entry, observe(row, row["expected_reference"])))
        out = row["expected_native"]
        calls.append((entry, dict(row, expected=dict(
            native_ok=out["ok"], words=out["words"], pointer_words=out["raw_words"]))))
    reference(work, scripts, source)
    native(work, calls, source, blank=(65261, 65261))


def reports(directory, narrow):
    effects = {row["id"]: row for row in rows(writer.OWNERS)}
    if directory == PUBLIC:
        for family, packet in (("direct", PUBLIC), ("chain", PUBLIC.with_name("public-envelope-call-returns"))):
            for row in rows(packet / "CASES.json"):
                for client, reply in row["clients"].items():
                    yield family + "_" + client, row, reply, effects[row["effects_id"]]
    elif narrow:
        packet = json.loads((CONSUMERS / "argument-domain/CASES.json").read_text())
        for row in packet["rows"]:
            native = row["expected_native"]
            effect = dict(row, expected_native=dict(actor=packet["native_actors"][native["actor_ref"]]))
            yield row["treatment"] + "_" + row["client"], row, native, effect
    else:
        for row in rows(CONSUMERS / "CASES.json"):
            effect = effects[row["id"]]
            for treatment in ("control", "candidate"):
                for client, reply in row["clients"].items():
                    yield treatment + "_" + client, effect, reply, effect


def graph(work, directory, narrow):
    for source in (directory / "client.vive", directory / "policy.vive", WRITER / "owning-candidate.vive"):
        path = work / source.relative_to(TESTS)
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(source, path)
    root = work / directory.relative_to(TESTS)
    if narrow:
        policy = root / "policy.vive"
        policy.write_text(policy.read_text().replace("pub domain Guard = 0..=1", "pub domain Guard = 0"))
    return root / "client.vive", work / WRITER.name / "writer.vive"


def scripts(work, directory=PUBLIC, narrow=False):
    client, provider = graph(work, directory, narrow)
    groups = defaultdict(list)
    for entry, row, reply, effect in reports(directory, narrow):
        leaves = "\n".join(writer.scripted_writer(effect["actions"], **effect["model_flags"])) + "\n"
        groups[leaves].append((entry, observe(row, row["expected_reference"] if narrow else reply)))
    for leaves, cases in groups.items():
        provider.write_text(leaves)
        yield client, cases


def check_scripts(directory, narrow=False):
    with tempfile.TemporaryDirectory() as output:
        for source, batch in scripts(Path(output), directory, narrow):
            calls = [Call(entry, tuple(r["inputs"]),
                          r["expected"]["words"][0] if r["expected"]["native_ok"] else None)
                     for entry, r in batch]
            check_calls(source, calls, CORE)


def drivers(work, client, provider, entry, flags):
    run(CORE / ".lake/build/bin/nativeC", "export-many", client, work,
        entry, "vive_writer_run", entry, "vive_writer_value", "--value-root", "vive_writer_value",
        "--trust-foreign-module", provider)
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
        yield binary, value


def files(work, flags, directory=PUBLIC, narrow=False):
    client, provider = graph(work, directory, narrow)
    shutil.copy(WRITER / "writer.vive", provider)
    groups = defaultdict(list)
    for entry, row, reply, effect in reports(directory, narrow):
        groups[entry].append((row, reply, effect["expected_native"]["actor"]))
    for entry, cases in groups.items():
        for binary, value in drivers(work, client, provider, entry, flags):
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
        for directory, narrow in ((PUBLIC, False), (CONSUMERS, False), (CONSUMERS, True)):
            for source, batch in scripts(work, directory, narrow):
                reference(work, batch, source)
            print(f"Reference results, faults and held counts matched for {directory.name} (narrow={narrow}).")
            for flags in (["-O0"], ["-O2"], ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]):
                files(work, flags, directory, narrow)


if __name__ == "__main__":
    main()
