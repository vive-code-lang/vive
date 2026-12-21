"""Compare a place and a nested parameter with a source-level expectation."""

import ctypes as c
import json
from pathlib import Path
import subprocess
import tempfile

import vive


# The alias is declared before the callback parameter enters scope. Read both
# values in one result so accidentally swapping the two is observable as well.
SOURCE = """frame Batch count:word
fn unit():word => 1
proc stamp(%Batch,code?:word) ok(=,code) err(=)
  place original = count
  pack := fn({parameter}:word):word
    next := 0
    add(next,original,unit())
    return next *% 100 +% {parameter}
  code = pack(23)
pub fn inspect(seed:word):word
  count := seed
  invoke stamp(count,code)?
  return code
"""

# Include a deliberate collision: it cannot detect accidental capture by itself.
EXPECTED = {0: 123, 6: 723, 23: 2423, 41: 4223}
WORD = c.c_uint64


def native(directory, unit, compiler):
    output = directory / f"{unit.stem}-{compiler}.so"
    subprocess.run([compiler, "-O2", "-std=c11", "-fPIC", "-shared", "-I", vive.runtime,
                    unit, "-o", output], check=True)
    worker = c.CDLL(str(output)).vive_observe
    worker.argtypes = [WORD, c.POINTER(WORD)]
    worker.restype = c.c_bool
    return worker


def observe(directory, parameter):
    source = directory / f"{parameter}.vive"
    source.write_text(SOURCE.format(parameter=parameter))
    unit = source.with_suffix(".c")
    unit.write_bytes(subprocess.check_output([vive.compiler, "export", source, "inspect", "vive_observe"]))
    workers = {cc: native(directory, unit, cc) for cc in ("clang", "gcc")}
    for seed, expected in EXPECTED.items():
        reply = json.loads(subprocess.check_output([vive.compiler, "run", source, "inspect", str(seed)]))
        values = {"reference": reply.get("result") if reply["status"] == "ok" else reply["status"]}
        for cc, worker in workers.items():
            result = WORD()
            values[cc] = result.value if worker(seed, c.byref(result)) else "refused"
        yield {"parameter": parameter, "seed": seed, "expected": expected, "observed": values,
               "matches": all(value == expected for value in values.values())}


def main():
    with tempfile.TemporaryDirectory() as work:
        rows = [row for name in ("extra", "count") for row in observe(Path(work), name)]
    print(json.dumps(rows, indent=2))
    return 0 if all(row["matches"] for row in rows) else 1


if __name__ == "__main__":
    raise SystemExit(main())
