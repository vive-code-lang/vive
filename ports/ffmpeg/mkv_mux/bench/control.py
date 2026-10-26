"""Relink a measured application with its original FFmpeg Matroska writer enabled."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

MUX = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(MUX))
from check_scope import ENTRIES

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("build-journal", "output", "receipt"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    final = json.loads(args.build_journal.read_text())["commands"][-1]
    command = list(final["argv"])
    i = command.index("-o") + 1
    candidate = Path(command[i])
    omitted = {str(candidate.parent / (name + ".o")) for name in ENTRIES}
    adapter, = (arg for arg in command if arg.endswith("/mkv_mux/adapter.c"))
    omitted.update((adapter, "-DVIVE_MKV_MUX"))
    assert omitted <= set(command)
    command[i] = str(args.output.resolve())
    command = [arg for arg in command if arg not in omitted]
    subprocess.run(command, cwd=final["cwd"], check=True)
    args.receipt.write_text(json.dumps({"candidate": str(candidate), "omitted": sorted(omitted),
                                       "argv": command, "cwd": final["cwd"]}, indent=2) + "\n")
