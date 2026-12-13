"""Check physical word operands and Surface code values at their width limits."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

VIVE = Path(__file__).resolve().parents[3] / ".lake/build/bin/vive"
SOURCE = """pub proc bits in out?:word ok out err -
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

    catalog = """codes Edge = Last=0xFFFF_FFFF_FFFF_FFFF
codes Labels columns byte:u8=0x7F
  First
pub fn bits():word => Edge::Last +% Labels::First.byte
"""
    path.write_text(catalog)
    assert json.loads(subprocess.check_output([VIVE, "run", path, "bits"])) == {"status": "ok", "result": 126}
    for old, new in [("0xFFFF_FFFF_FFFF_FFFF", "0X1"), ("0x7F", "0X7F"),
                     ("0xFFFF_FFFF_FFFF_FFFF", "0x1_0000_0000_0000_0000"), ("0x7F", "0x100")]:
        path.write_text(catalog.replace(old, new))
        run = subprocess.run([VIVE, "check", path], text=True, capture_output=True)
        assert run.returncode == 1, (new, run.stdout, run.stderr)
print("hexadecimal word masks, code values, column defaults and invalid literals passed")
