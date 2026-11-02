#!/usr/bin/env -S python3 -I -S -B
"""Capture the Regolith test link and optionally retain its marker symbol."""
import json
import os
from pathlib import Path
import sys

command = sys.argv[1:]
if "--test" in command and "--crate-name" in command and command[command.index("--crate-name") + 1] == "regolith":
    if os.environ["REGOLITH_KEEP_SYMBOLS"] == "1":
        command.extend(("-C", "strip=none"))
    command.extend(("-C", "link-arg=-Wl,-Map," + os.environ["REGOLITH_LINK_MAP"]))
    Path(os.environ["REGOLITH_RUSTC_COMMAND"]).write_text(json.dumps(command, indent=2) + "\n")
os.execv(command[0], command)
