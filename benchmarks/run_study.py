"""Run a study with its sibling modules and the Vive checkout on the import path."""
from pathlib import Path
import runpy
import sys


if __name__ == "__main__":
    script = Path(sys.argv.pop(1)).resolve()
    sys.argv[0] = str(script)
    sys.path[:0] = [str(script.parent), str(Path(__file__).resolve().parents[1])]
    runpy.run_path(str(script), run_name="__main__")
