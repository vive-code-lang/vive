"""Check hexadecimal word operands, including the edge of the 64-bit domain."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

VIVE = Path(__file__).resolve().parents[2] / ".lake/build/bin/vive"
SOURCE = """import storage
proc bits in out?:word ok out err -
  xor out 0X0f 0xF0
  add out out CONSTANT
  return ok
end
"""
with TemporaryDirectory() as directory:
    path = Path(directory) / "bits.vive"
    path.write_text(SOURCE.replace("CONSTANT", "0xffffffffffffffff"))
    actual = json.loads(subprocess.check_output([VIVE, "run", path, "bits"], text=True))
    assert actual == {"status": "ok", "result": 254}, actual
    for literal, why in [("0x10000000000000000", "out of range"), ("0x", "malformed hexadecimal"),
                         ("0x_f", "malformed hexadecimal"), ("0xefg", "malformed hexadecimal")]:
        path.write_text(SOURCE.replace("CONSTANT", literal))
        run = subprocess.run([VIVE, "check", path], text=True, capture_output=True)
        assert run.returncode == 1 and why in run.stderr and literal in run.stderr, run.stderr
print("hexadecimal word masks, max-word overflow arithmetic, and invalid literals passed")
