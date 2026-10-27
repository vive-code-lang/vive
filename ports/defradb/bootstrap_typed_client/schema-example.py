"""Declare a schema, refuse a two-row batch, and read both original Booleans."""
from pathlib import Path
import subprocess
import sys
import tempfile


def request(body):
    return bytes([len(body)]) + body


def exchange(executable, journal, commands):
    stream = b"".join(map(request, commands))
    result = subprocess.run([executable, "--journal", journal], input=stream,
                            capture_output=True, check=True)
    return result.stdout


if __name__ == "__main__":
    executable = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory() as directory:
        journal = str(Path(directory) / "collection")
        declaration = bytes.fromhex("01 08 04 00 01 01 02 02 03 03 03")
        insert = bytes.fromhex("01 01 00 01 02 02 00")
        right = bytes.fromhex("01 01 01 01 02 02 01")
        change = bytes.fromhex("01 07 00 01 02 02 01")
        wrong_kind = bytes.fromhex("01 07 01 01 02 03 78")
        batch = bytes([1, 6, 2]) + request(change) + request(wrong_kind)
        assert exchange(executable, journal, [declaration, insert, right, batch]) == (
            bytes.fromhex("02 00 00") * 3 + bytes.fromhex("02 00 0e"))
        assert exchange(executable, journal, [
            bytes([1, 2, 0, 1]), bytes([1, 2, 1, 1])
        ]) == bytes.fromhex("04 00 00 02 00 04 00 00 02 01")
