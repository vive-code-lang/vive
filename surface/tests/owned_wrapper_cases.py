"""Replay wrapper custody through Reference and both native result layouts."""
import json
from pathlib import Path
import tempfile

from surface.tests.fixtures.word_observers import CORE, native, reference

HERE = Path(__file__).resolve().parent / "records/owned-wrappers"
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


def products():
    here = HERE.parents[1] / "owned-products"
    original = json.loads((here / "CASES.json").read_text())
    for row in original["cases"]:
        yield "unpack_one", dict(id=str(row["input"]), inputs=[row["input"]], expected=dict(
            native_ok=True, words=[row["expected_word"]],
            reference_elements_held=original["reference_elements_held"]))
    for row in json.loads((here / "terminal-errors/CASES.json").read_text())["cases"]:
        yield "finish_two", dict(row, expected=dict(row["expected"], native_ok=row["expected"]["ok"]))


def main():
    rows = [*cases(), *products()]
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        reference(work, rows, SOURCE)
        print(f"Matched {len(rows)} Reference calls and held element counts.")
        native(work, rows, SOURCE, fields={"unpack_one": ("score",), "finish_two": ("score",)})


if __name__ == "__main__":
    main()
