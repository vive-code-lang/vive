#!/usr/bin/env python3
"""Collect the original named silencedetect or marked volumedetect Callgrind region."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    selected, executable, n, fmt, channels, mode, clip = sys.argv[1:]
    with tempfile.TemporaryDirectory(prefix="vive-filter-callgrind-") as tmp:
        profile = Path(tmp) / "profile"
        args = ["valgrind", "--tool=callgrind", "--collect-atstart=no",
                "--callgrind-out-file="+str(profile), "--log-file="+str(Path(tmp)/"log")]
        if selected == "silencedetect":
            args.append("--toggle-collect=silencedetect_"+fmt)
        result = subprocess.run([*args, executable, n, fmt, channels, mode, "2", clip],
                                text=True, capture_output=True, check=True)
        rows = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
        count = int(next(line.split()[1] for line in profile.read_text().splitlines()
                         if line.startswith("summary:")))
    print(json.dumps({"guest_instructions": count, "guest_instructions_per_scalar": count/(int(n)*int(channels)*10),
                      "observed_totals": [row[1] for row in rows]}))


if __name__ == "__main__":
    main()
