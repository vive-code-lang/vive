"""Check known retries, unconfirmed writes and cleanup against the original file traces."""
import json
from pathlib import Path
import tempfile

from surface.tests.envelope_cases import TESTS, WRITER, drivers, graph, observe, rows, writer
from surface.tests.fixtures.sources import load_fixture
from surface.tests.fixtures.word_observers import reference, run

HERE = TESTS / "modules/private-owning-variants"
ACTOR = writer.ACTOR
prior = load_fixture("write_histories", ACTOR / "check.py")
cleanup = json.loads((ACTOR / "CLEANUP-CONTROLS.json").read_text())


def histories():
    cases = rows(ACTOR / "CASES.json")
    wires = rows(ACTOR / "WIRE.json")
    for i, (case, wire) in enumerate(zip(cases, wires, strict=True)):
        yield i, case, wire
    for i, row in enumerate(cleanup["rows"], 6):
        actions = dict(cases[2 if i == 8 else 0]["actions"], discard={"ok": 0})
        wire = dict(ok=cleanup["common"]["public_ok"], words=cleanup["common"]["published_words"],
                    inputs=list(map(int, row["inputs"])))
        yield i, dict(row, actions=actions), wire
    final = TESTS.parent / "authoring/consuming-variants/close-error-counterexample.json"
    case = json.loads(final.read_text())
    yield case["scenario"], case, case["wire"]


def scripts(work):
    client, provider = graph(work, HERE, False)
    for scenario, row, wire in histories():
        script = writer.scripted_writer(row["actions"], core_refusal=scenario == 7, invalid_payload=scenario == 8)
        provider.write_text("\n".join(script) + "\n")
        yield client, observe(dict(id=row["id"], inputs=wire["inputs"]), dict(wire, elements_held=0))


def check_cleanup(result, row, wire, value):
    common = cleanup["common"]
    assert (result["ok"], result["words"]) == (wire["ok"], wire["words"]), (row, result)
    assert result["raw_words"] == [0 if value else common["raw_output_sentinel"]], (row, result)
    actor = result["actor"]
    assert (actor["final_live"], actor["phase"], actor["terminal_count"]) == (common["final_live"], "Dead", 1)
    assert actor["file_observed"] and actor["sink"] == row["expected"]["sink"]
    counts = actor["counts"]
    assert (counts["close_attempts"], counts["closes"]) == (common["physical_close_attempts"], common["physical_closes"])
    for op in ("flush_outcome_calls", "dirty_discard_calls", "unknown_release_calls"):
        assert counts[op] == row["expected"][op], (row, actor)


def files(work, flags):
    for client, value in drivers(work, HERE / "client.vive", WRITER / "writer.vive", "run", flags):
        for scenario, case, wire in histories():
            result = json.loads(run(client, scenario, *wire["inputs"]))
            if wire["ok"]:
                prior.compare_native(result, case, wire)
            else:
                check_cleanup(result, case, wire, value)


def release_fault(work):
    flags = ["-O2", "-DRELEASE_REPLAY"]
    for client, _ in drivers(work, HERE / "client.vive", WRITER / "writer.vive", "run", flags):
        for scenario, case, wire in list(histories())[2:5]:
            result = json.loads(run(client, scenario, *wire["inputs"]))
            assert result["ok"] and result["words"] == wire["words"]
            assert result["actor"]["sink"] != case["expected"]["sink"]


def main():
    with tempfile.TemporaryDirectory() as output:
        work = Path(output)
        for client, row in scripts(work):
            reference(work, [("run", row)], client)
        print("Matched ten Reference outcomes with no held elements.")
        for flags in (["-O0"], ["-O2"], ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]):
            files(work, flags)
            print(f"Matched ten writer cases in both layouts at {' '.join(flags)}.")
        release_fault(work)
        print("Detected six file mismatches with unchanged public scores.")


if __name__ == "__main__":
    main()
