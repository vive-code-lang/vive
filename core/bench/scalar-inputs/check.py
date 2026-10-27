"""Exercise scalar call inputs in the reference machine and generated C."""
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TOOL = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parents[1] / ".lake/build/bin/nativeC"
SOURCE = HERE / "inputs.vive"


def invoke(*args):
    return subprocess.run([TOOL, *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


observations = [
    ("repeated", 0, None), ("repeated", 17, 1), ("integer", 1, 0),
    ("integer", 2**64-1, 1), ("looped", 35, 0), ("float_bits", 0x40000000, 0x40800000),
    ("float_bits", 2**32, None),
]
for name, input_word, expected in observations:
    result = invoke("reference", SOURCE, name, str(input_word))
    assert result.stdout, result.stderr
    output = json.loads(result.stdout)
    assert output["status"] == ("err" if expected is None else "ok") and output.get("result") == expected, output

with tempfile.TemporaryDirectory() as scratch:
    temp = Path(scratch)
    units = []
    for name in ("repeated", "integer", "looped", "float_bits", "double_bits", "windowed", "byte_alias"):
        unit = temp / f"{name}.c"
        with unit.open("w") as output:
            subprocess.run([TOOL, "export", SOURCE, name, "vive_" + name], stdout=output, check=True)
        units.append(unit)
    executable = temp / "caller"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", *shlex.split(os.environ.get("CFLAGS", "-O2")),
                    "-I", HERE.parents[1] / "runtime", HERE / "native.c", *units, "-lm", "-o", executable], check=True)
    subprocess.run([executable], check=True)

    path = temp / "writes.vive"
    path.write_text(SOURCE.read_text().replace("bytes.load out data at ?", "bytes.load at data at ?\n  set out at"))
    result = invoke("export", path, "byte_alias", "vive_test")
    assert result.returncode == 1 and "'put_byte.at' may write back" in result.stderr, result.stderr

    for written in ("a", "b"):
        for edge in ("ok", "err"):
            change_exit = "set out b\n  return ok" if edge == "ok" else "return err"
            helper = f"""import storage
private proc choose in a:word b:word out?:word ok = out err =
  eq a 0 -> change unchanged
change: set {written} 3
  {change_exit}
unchanged: set out b
  return ok
end
proc entry in x:word out?:word ok = out err =
  locals other:word
  set other x
"""
            for args, allowed in (("x other", True), ("x x", False),
                                  (("2 other" if written == "a" else "x 2"), False)):
                path.write_text(helper + f"  call choose {args} out ?\n  return ok\nend\n")
                result = invoke("export", path, "entry", "vive_test")
                assert result.returncode == (0 if allowed else 1), result.stderr
                if not allowed:
                    assert f"'choose.{written}' may write back" in result.stderr, result.stderr

    reader = """private proc read in a:word b:word out?:word ok = out err =
  add out a b
  return ok
end
"""
    forward = """private proc choose in a:word b:word out?:word ok = out err =
  call read a b out ?
  return ok
end
"""
    foreign = "private foreign trusted nounwind proc choose c vf_reader in a:word b:word out?:word ok = out err =\n"
    for declaration, grants in ((reader + forward, []), (foreign, ["--trust-foreign-module", path])):
        for actuals, allowed in (("x other", True), ("x x", False), ("0 other", False)):
            path.write_text("import storage\n" + declaration + f"""proc entry in x:word out?:word ok = out err =
  locals other:word
  set other x
  call choose {actuals} out ?
  return ok
end
""")
            result = invoke("export", path, "entry", "vive_test", *grants)
            assert result.returncode == (0 if allowed else 1), result.stderr
            if not allowed:
                assert "'choose.a' may write back" in result.stderr, result.stderr
print("7 reference outcomes, 6 controls and 13 rejected scalar aliases/literals")
