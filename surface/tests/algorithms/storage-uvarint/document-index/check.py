"""Exercise composed Surface document-index keys with the frozen public wire bytes."""
import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.byte_tape import Case, Entry, check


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-document-index-") as directory:
        root = Path(directory)
        (root / "std").mkdir()
        shutil.copyfile(ROOT / "surface/std/be.vive", root / "std/be.vive")
        shutil.copyfile(ROOT / "surface/tests/stdlib/be/keys.vive", root / "be_storage_keys.vive")
        source = root / "document_key.vive"
        shutil.copyfile(HERE / "source.vive", source)
        check(source, [Entry("build", True, 2, cases())], root / "outputs", lake=args.lake, cc=args.cc)


if __name__ == "__main__":
    main()
