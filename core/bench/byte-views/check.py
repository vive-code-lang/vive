"""Run the Core byte-view reference, capability rejections, and native host checks."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
WRITER = """proc writer in a:mutbytes b:mutbytes ok a b err a b
  bytes.store a 0 1 else no
  return ok
no: return err
end
"""
REJECTED = {
    "shared_write": ("expected mutbytes, found bytes", """
        proc bad in src:bytes ok src err src
          bytes.store src 0 12 else no
          return ok
        no: return err
        end"""),
    "mutable_call_alias": ("duplicate slot in call", WRITER + """
        proc bad in dst:mutbytes ok dst err dst
          call writer dst dst else no
          return ok
        no: return err
        end"""),
    "mixed_call_alias": ("duplicate slot in call", """
        proc both in first:bytes second:mutbytes ok = err =
          return ok
        end
        proc bad in dst:mutbytes ok = err =
          call both dst dst else refused
          return ok
        refused: return err
        end"""),
    "capability_upgrade": ("expected mutbytes, found bytes", WRITER + """
        proc bad in src:bytes dst:mutbytes ok src dst err src dst
          call writer src dst else no
          return ok
        no: return err
        end"""),
    "stored_in_record": ("borrowed byte view cannot be stored", "record Escaped v:bytes"),
    "stored_in_collection": ("borrowed byte view cannot be stored", """
        proc bad in table:slots<mutbytes> ok table err table
          return ok
        end"""),
    "generic_argument": ("borrowed byte view cannot be stored or used as a type argument", """
        proc identity<T> in a:T ok a err a
          return ok
        end
        proc bad in v:bytes ok v err v
          call identity<bytes> v else no
          return ok
        no: return err
        end"""),
    "consumed": ("borrowed parameter cannot be dropped", """
        proc bad in dst:mutbytes ok dst err dst
          drop dst
          return ok
        end"""),
    "lost_on_refusal": ("must remain live on both exits", """
        proc bad in dst:mutbytes ok dst err -
          return ok
        end"""),
    "forged_local": ("must be a borrowed parameter", """
        proc bad in - ok - err -
          locals escaped:bytes
          return ok
        end"""),
}


def main():
    subprocess.run(["lake", "build", "vive", "nativeC"], cwd=CORE, check=True)
    subprocess.run(["lake", "env", "lean", "--run", HERE / "Reference.lean"], cwd=CORE, check=True)
    with TemporaryDirectory() as tmp:
        for name, (diagnostic, text) in REJECTED.items():
            path = Path(tmp) / (name + ".vive")
            path.write_text("import storage\n" + text.strip() + "\n")
            run = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], text=True, capture_output=True)
            if run.returncode != 1 or diagnostic not in run.stderr:
                raise AssertionError(f"{name}: expected {diagnostic!r}, got {run.stdout + run.stderr!r}")
    print(f"byte views: rejected {len(REJECTED)} capability or ownership errors", flush=True)
    subprocess.run([sys.executable, HERE / "packed.py", *sys.argv[1:]], cwd=CORE, check=True)
    subprocess.run([sys.executable, HERE / "packed-write.py", *sys.argv[1:]], cwd=CORE, check=True)
    subprocess.run([sys.executable, HERE / "native.py", *sys.argv[1:]], cwd=CORE, check=True)


if __name__ == "__main__":
    main()
