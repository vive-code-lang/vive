"""Exercise additive exit declarations through the Core checker and interpreter."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CORE = Path(__file__).resolve().parents[2]
VIVE = CORE / ".lake/build/bin/vive"
DIMS = """import storage
proc dimensions in packed:word w?:word h?:word ok = w h err =
  eq packed 0 -> missing ready
ready:
  and w packed 255
  shr h packed 8
  return ok
missing:
  return err
end
proc area in packed:word out?:word ok = out err =
  locals w:word h:word
  call dimensions packed w h else missing
  mul out w h
  return ok
missing:
  return err
end
"""


def reject(path, source, error):
    path.write_text(source)
    result = subprocess.run([VIVE, "check", path], capture_output=True, text=True)
    assert result.returncode == 1 and error in result.stderr, (error, result.stderr)


def main():
    with TemporaryDirectory() as directory:
        path = Path(directory) / "dimensions.vive"
        path.write_text(DIMS)
        for packed, expected in [(773, {"status": "ok", "result": 15}), (0, {"status": "err", "result": None})]:
            actual = subprocess.check_output([VIVE, "run", path, "area", str(packed)], text=True)
            assert json.loads(actual) == expected, actual
        no_import = DIMS.removeprefix("import storage\n")
        reject(path, no_import, "line 1: dimensions: initially vacant slot 'w?:word' "
                                "uses the typed storage profile. Add 'import storage'.")
        reject(path, no_import.replace("w?:word", "w??:word"), "invalid name 'w??'")
        reject(path, DIMS.replace("ok = w h", "ok = packed w h"), "duplicate exit slot")
        reject(path, DIMS.replace("ok = w h", "ok = w w h"), "duplicate exit slot")
        reject(path, DIMS.replace("ok = w h", "ok = w missing"), "unknown exit slot 'missing'")
        reject(path, DIMS.replace("  shr h packed 8\n", ""), "'h' is not definitely live")
    print("value syntax: additive multi-result exits, clean refusal, invalid names and missing initialization passed")


if __name__ == "__main__":
    main()
