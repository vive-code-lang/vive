"""Replay big-endian field operations and AIFF FORM headers against frozen answers."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.byte_tape import Case, Entry, main


def field_entries():
    data = json.loads((HERE / "cases.json").read_text())
    entries = {name: Entry(name, "write" in name, 2, [])
               for name in ("read", "write", "window_read", "window_write")}
    for row in data["fields"]:
        wire = bytes.fromhex(row["hex"])
        name, width, value = row["id"], row["width"], row["value"]
        source = wire + b"\xb5\x80"
        dest = b"\xc7" * width + b"\xdc\x05"
        entries["read"].cases.extend([
            Case(name, source, (width,), (0, value), source),
            Case(name + "-short", wire[:-1], (width,), (1, 0), wire[:-1])])
        entries["write"].cases.extend([
            Case(name, dest, (width, value), (0, width), wire + dest[width:]),
            Case(name + "-short", dest[:width - 1], (width, value), (1, 0), dest[:width - 1])])
    for row in data["bounds"]:
        outcome = row["expected"]
        words = None if outcome[0] == "trap" else (int(outcome[0] == "Err"), outcome[1])
        inputs = tuple(row[k] for k in ("first", "last", "width", "value") if row[k] is not None)
        entries[row["op"]].cases.append(Case(row["id"], bytes.fromhex(row["data"]), inputs,
                                              words, bytes.fromhex(row["final"])))
    return list(entries.values())


def form_entry():
    cases = []
    for row in json.loads((HERE / "FORM.json").read_text()):
        data = bytes.fromhex(row["hex"])
        words = (1, *row["answer"]) if row["answer"] is not None else (0, 0, 0)
        cases.append(Case(row["id"], data, (), words, data))
    return Entry("observe", False, 3, cases)


if __name__ == '__main__':
    main([(HERE/'client.vive', field_entries()), (HERE/'aiff.vive', [form_entry()])])
