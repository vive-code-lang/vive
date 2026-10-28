"""Exercise the block inspector built from the checked Vive exports."""

import subprocess
import sys
import tempfile
from pathlib import Path


def main(executable):
    frame = bytes.fromhex("017112205ca0fadae50e08554eb1a77f57b2eb839e9c1f6a7adcd40a976743da45ce54fc")
    tagged = bytes.fromhex("d82a582500") + frame
    with tempfile.TemporaryDirectory() as tmp:
        block = Path(tmp) / "block.cbor"

        def inspect(body, *steps):
            block.write_bytes(body)
            return subprocess.run([executable, block, *steps], capture_output=True, text=True)

        # {"data": h'3818', "heads": [tag42(frame), tag42(frame)]}
        body = bytes.fromhex("a2646461746142381865686561647382") + tagged * 2
        assert inspect(body, ".data", "@cbor").stdout == "7\t9\t9\tint\t-25\n"
        assert inspect(body, ".heads", "[1]", "@42").stdout == f"57\t59\t98\tcid\t{frame.hex()}\n"
        bad_sibling = body[:-len(tagged)] + tagged[:4] + b"\x01" + frame
        for malformed in (bad_sibling, body[:-1], body + b"\x00"):
            result = inspect(malformed, ".heads", "[0]", "@42")
            assert result.returncode == 1 and not result.stdout
        for bad_data in (bytes.fromhex("421817"), bytes.fromhex("420102")):
            assert inspect(bad_data, "@cbor").returncode == 1


if __name__ == "__main__":
    main(sys.argv[1])
