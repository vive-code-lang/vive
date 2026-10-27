"""Return a nested owner from removal and settle every original descriptor."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from aggregate import CORE, HERE, MASK, NATIVE, expected


def main(sanitize):
    cases = [(2, index, 0) for index in (0, 1, 2, 3, MASK)]
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        source = HERE / "aggregate.vive"
        (tmp / "unit.c").write_bytes(subprocess.check_output([NATIVE, "export", source, "nested_remove", "vive_aggregate"]))
        flags = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"] if sanitize else []
        executable = tmp / "nested"
        subprocess.run([os.getenv("CC", "cc"), "-O2", "-std=c11", *flags, "-I", CORE / "runtime", "-I", tmp,
                        HERE / "aggregate.c", "-o", executable], check=True)
        inputs = "".join(" ".join(map(str, row)) + "\n" for row in cases)
        rows = subprocess.check_output([executable], input=inputs, text=True).splitlines()
        for args, row in zip(cases, rows, strict=True):
            digest, attempts, events = expected(*args)
            fields = row.split()
            assert list(map(int, fields[:3])) == [1, digest, attempts], (args, row, digest, attempts)
            assert [tuple(map(int, field.split(","))) for field in fields[3:]] == events, (args, row, events)
            ref = json.loads(subprocess.check_output([NATIVE, "reference", source, "nested_remove", *map(str, args)]))
            assert ref == {"status": "ok", "result": digest}, (args, ref, digest)
    print("5 nested removal/native/Reference custody cases passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    main(parser.parse_args().sanitize)
