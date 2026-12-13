"""Replay the work result and two cleanup causes as an ordered, zero-padded report."""
import json
from pathlib import Path
import tempfile

from surface.tests.fixtures.word_observers import CORE, native, reference

HERE = CORE.parent / "surface/tests/structured/three-causes"
SOURCE = HERE / "program.vive"
CLIENT = HERE / "observer.vive"


def probe(name, args, ok, words):
    return dict(id=name, inputs=args, expected=dict(native_ok=ok, words=words, reference_elements_held=0))


def cases():
    for row in json.loads((HERE / "cases.json").read_text())["cases"]:
        expected = row["expected"]
        yield row["entry"], probe(row["id"], row["inputs"], expected["status"] == "returned", expected.get("words", []))


def changes(directory):
    client = directory / "observer.vive"
    program = directory / "program.vive"
    program.write_text(SOURCE.read_text())
    client.write_text(CLIENT.read_text().replace("7, word(op), word(a), word(b)", "7, word(op), word(b), word(a)"))
    yield client, [("copied", probe("exchanged", [1, 2, 3], True, [7, 1, 3, 2]))]
    client.write_text(CLIENT.read_text())
    program.write_text(SOURCE.read_text().replace("Second = 0..=3", "Second = 0..=7"))
    yield client, [("narrowed", probe("widened", [4], True, [7, 0, 1, 4]))]


def check(source, rows):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        reference(work, rows, source)
        fields = dict.fromkeys((name for name, _ in rows), ("tag", "x", "y", "z"))
        fields["projected"] = ("score",)
        native(work, rows, source, fields=fields,
               blank=(987654321, 987654322, 987654323, 987654324))


def main():
    check(CLIENT, list(cases()))
    with tempfile.TemporaryDirectory() as directory:
        for source, rows in changes(Path(directory)):
            check(source, rows)


if __name__ == "__main__":
    main()
