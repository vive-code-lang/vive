"""Record the original application builder's subprocess arguments and working directories."""
import json
import os
from pathlib import Path
import runpy
import sys


def main():
    trace, script = map(Path, sys.argv[1:3])
    commands = []

    def observe(event, arguments):
        if event == "subprocess.Popen":
            _, argv, cwd, _ = arguments
            commands.append({"argv": [os.fsdecode(arg) for arg in argv], "cwd": os.fsdecode(cwd) if cwd else os.getcwd()})

    sys.addaudithook(observe)
    sys.path.insert(0, str(script.parent))
    sys.argv = [str(script), *sys.argv[3:]]
    runpy.run_path(str(script), run_name="__main__")
    trace.write_text(json.dumps(commands, indent=2) + "\n")


if __name__ == "__main__":
    main()
