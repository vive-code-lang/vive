"""Check the vendored std.be module and its AIFF FORM consumer with their frozen answers."""
import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.byte_tape import Case, Entry, check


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
    return Entry("parse", False, 3, cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", help="native C compiler, defaults to CC or clang")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-std-be-") as directory:
        root = Path(directory)
        (root / "std").mkdir()
        shutil.copyfile(ROOT / "surface/std/be.vive", root / "std/be.vive")
        for name, entries in (("client", field_entries()), ("aiff", [form_entry()])):
            project = root / (name + ".vive")
            shutil.copyfile(HERE / project.name, project)
            check(project, entries, root / name, lake=args.lake, cc=args.cc)


if __name__ == "__main__":
    main()
