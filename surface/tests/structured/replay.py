"""Replay copyable outcomes and explicit scalar publications against frozen cases."""
import json
from pathlib import Path
import tempfile

from surface.tests.fixtures.word_observers import native, reference
from . import oracle

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "outcomes.vive"
CLIENT = HERE / "observer.vive"
LATE = HERE / "holdouts.vive"
HOLDOUTS = json.loads((HERE / "holdouts.json").read_text())
WIDTHS = {**oracle.WIDTHS, **HOLDOUTS["widths"], "scalar": 1}


def observe(label, args, words, ok=True):
    return dict(id=label, inputs=args, expected=dict(native_ok=ok, words=words, reference_elements_held=0))


def cases():
    for i, row in enumerate([*oracle.corpus(), *HOLDOUTS["cases"]]):
        expected = row["expected"]
        yield row["entry"], observe(str(i), row["inputs"], expected.get("words", []), expected["status"] == "returned")
    for n in (0, 1):
        yield "scalar", observe("scalar" + str(n), [n], [n])


def changes(work):
    for path, old, new, name, inputs, expected in [
        (SOURCE, "Both(error, last)", "Both(last, error)", "combine", [3, 41, 53], [3, 53, 41]),
        (SOURCE, "Both(error, last)", "Read(error)", "combine", [3, 41, 53], [1, 41, 0]),
        (CLIENT, "Ready => return 0, 0, 0", "Ready => return 0, 0, 1", "cleared", [63], [0, 0, 1]),
        (LATE, "n + 1", "n + 2", "late_trap", [0], [1, 1, 2]),
    ]:
        for source in (SOURCE, CLIENT, LATE):
            text = source.read_text()
            (work / source.name).write_text(text.replace(old, new) if source == path else text)
        yield work / CLIENT.name, [(name, observe(name, inputs, expected))]


def check(source, rows):
    fields = {name: ("tag", "x", "y")[:width] for name, width in WIDTHS.items()}
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        reference(work, rows, source)
        native(work, rows, source, fields=fields, blank=(987654321, 987654322, 987654323))


def main():
    check(CLIENT, list(cases()))
    with tempfile.TemporaryDirectory() as directory:
        for source, probes in changes(Path(directory)):
            check(source, probes)


if __name__ == "__main__":
    main()
