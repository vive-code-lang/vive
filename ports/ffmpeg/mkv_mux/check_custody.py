"""Exercise an external Vive client's access to a queued packet and its writer."""
import argparse
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "recode"))
from custody_check import run


def check(bins):
    session = HERE / "session.vive"
    cases = {
        "transfer": ("""proc forward in packet:MkvQueuedPacket out?:MkvQueuedPacket ok out err packet
  move packet out
  return ok
end""", None),
        "forge_writer": ("""proc forge in address:word writer?:MkvWriter ok writer err address
  pack writer address
  return ok
end""", "'MkvWriter' is private to its module"),
        "separate_writer": ("""proc take in packet:MkvQueuedPacket writer?:MkvWriter address?:word ok writer address err packet
  unpack packet writer address
  return ok
end""", "'MkvQueuedPacket' is private to its module"),
        "drop_pending": ("""proc abandon in packet:MkvQueuedPacket ok - err packet
  drop packet
  return ok
end""", "resource"),
        "transfer_twice": ("""proc twice in packet:MkvQueuedPacket a?:MkvQueuedPacket b?:MkvQueuedPacket ok a b err packet
  move packet a
  move packet b
  return ok
end""", "'packet' is not definitely live"),
    }
    report = {}
    with TemporaryDirectory(prefix="vive-mkv-custody-") as tmp:
        work = Path(tmp).resolve()
        for name, (body, reason) in cases.items():
            path = work / (name + ".vive")
            path.write_text(f"import {os.path.relpath(session, work)}\n\n{body}\n")
            report[name] = run([bins / "vive", "check", path], reason).replace(str(path), path.name)
    for entry in ("mkv_drain", "mkv_finish"):
        args = [bins / "nativeC", "export", session, entry, "vive_" + entry]
        reason = "requires host trust for declaring module"
        report[entry] = run(args, reason)
        assert "bool vive_" + entry + "(" in run([*args, "--trust-foreign-module", session])
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", required=True, type=Path)
    print(json.dumps(check(parser.parse_args().bin_dir.resolve()), indent=2))
