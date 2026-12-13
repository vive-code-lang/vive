"""Exercise composed Surface document-index keys with the frozen public wire bytes."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.byte_tape import Case, Entry, main


def cases():
    result = []
    for row in json.loads((HERE / "keys.json").read_text()):
        key = bytes.fromhex(row["key"])
        inputs = row["id"], int(row["alias"])
        name = f"{inputs[0]}-{inputs[1]}"
        destination = b"\xb6" * len(key)
        for suffix in (b"", b"\x09\xff"):
            case = name + ("-tail" if suffix else "-exact")
            result.append(Case(case, destination + suffix, inputs, (0, len(key)), key + suffix))
        short = destination[:-1]
        result.append(Case(name + "-short", short, inputs, (1, 0), short))
    unchanged = b"\x6a" * 16
    result.append(Case("alias-outside-domain", unchanged, (1, 2), None, unchanged))
    return result


if __name__ == "__main__":
    main([(HERE / "source.vive", [Entry("build", True, 2, cases())])])
