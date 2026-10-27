"""Check tabulation declarations and the concrete effects of their helpers."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

VIVE = Path(__file__).resolve().parents[2] / ".lake/build/bin/vive"
PROGRAM = """import storage
private proc identity<T> in x:word ok = err =
  locals spare:T
  return ok
end
private proc recursive in x:word ok = err =
  eq x 0 -> base step
step:
  sub x x 1
  call recursive x else refused
  add x x 1
base:
  call identity<word> x else refused
  return ok
refused:
  return err
end
proc transform in x:word ok = err =
  tabulate u8 16
  call recursive x else refused
  return ok
refused:
  return err
end
"""


def check(path, source, error=None):
    path.write_text(source)
    result = subprocess.run([VIVE, "check", path], text=True, capture_output=True)
    if error is None:
        assert result.returncode == 0, result.stderr
    else:
        assert result.returncode == 1 and error in result.stderr, (error, result.stderr)


def main():
    with TemporaryDirectory() as directory:
        path = Path(directory) / "table.vive"
        check(path, PROGRAM)
        procedure = "proc transform in x:word ok = err ="
        directive = "tabulate u8 16"
        for replacement, error in [
            ("tabulate u24 16", "unsupported table width"),
            ("tabulate u8 0x10", "expected a decimal table count"),
            ("tabulate u8 0", "between 1 and 65536"),
            ("tabulate u8 65537", "between 1 and 65536"),
            (directive + "\n  " + directive, "duplicate tabulate directive"),
            ("set x 1\n  " + directive, "must precede instructions and labels"),
        ]:
            check(path, PROGRAM.replace(directive, replacement), error)
        check(path, PROGRAM.replace(directive, "tabulate u64 65536"))
        check(path, PROGRAM.replace(procedure, procedure.replace("transform", "transform<T>")),
              "requires a non-generic in-place word")
        check(path, PROGRAM.replace(procedure, procedure.replace("x:word", "x:word y:word")),
              "requires one in-place word argument")
        missing_exit = f"import storage\nproc transform in x:word ok = err -\n  {directive}\n  return ok\nend\n"
        check(path, missing_exit, "kept live on both exits")
        with_owner = PROGRAM.replace("identity<word>", "identity<owner>")
        check(path, with_owner, "table 'transform': tabulate reaches 'identity' with non-word slot 'spare': owner")
        # Visiting the word-only instance must not hide another instance of the same helper.
        mixed = with_owner.replace("  call identity<owner> x else refused",
                                   "  call identity<owner> x else refused\n  call identity<word> x else refused")
        check(path, mixed, "non-word slot 'spare': owner")
        # The later source call has priority even when control flow visits it first.
        diamond = PROGRAM.replace("  call identity<word> x else refused",
                                  "  eq x 0 -> later earlier\nearlier:\n  call identity<buffer<word>> x else refused\n"
                                  "  return ok\nlater:\n  call identity<owner> x else refused")
        check(path, diamond, "non-word slot 'spare': owner")
        # The same helper is permitted in a separate region that table execution cannot reach.
        unreachable = with_owner.replace("  call identity<owner>", "  return ok\n  call identity<owner>")
        check(path, unreachable)
    print("tabulate: source directives, scalar exits, count limits and recursive helper effects passed")


if __name__ == "__main__":
    main()
