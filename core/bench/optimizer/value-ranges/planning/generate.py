"""Vary the number of reachable byte scans while keeping each worker below the pass limit."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path)
out = parser.parse_args().output
out.mkdir(parents=True, exist_ok=True)
for size in (1, 8, 32):
    workers = []
    calls = []
    for i in range(size):
        workers.append(f"""private proc scan_{i} in src:bytes stop:word acc:word ok = err =
  locals i:word value:word
  bytes.len stop src
  set i 0
next:
  lt i stop -> read done
read:
  bytes.load value src i else failed
  add acc acc value
  add i i 1
  jump next
done:
  return ok
failed:
  return err
end""")
        calls.append(f"  call scan_{i} src stop acc else failed")
    entry = "\n".join(["proc run in src:bytes stop:word out?:word ok = out err =", "  locals acc:word", "  set acc 0", *calls, "  set out acc", "  return ok", "failed:", "  return err", "end"])
    (out / f"scan-{size}.vive").write_text("import storage\n\n" + "\n\n".join([*workers,entry]) + "\n")
