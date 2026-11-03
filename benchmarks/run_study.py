"""Run a study with its sibling modules and the Vive checkout on the import path."""
import importlib.util
from pathlib import Path
import runpy
import sys


def load_script(name, path):
    """Execute the selected source file in its own module namespace."""
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


if __name__ == "__main__":
    script = Path(sys.argv.pop(1)).resolve()
    sys.argv[0] = str(script)
    sys.path[:0] = [str(script.parent), str(Path(__file__).resolve().parents[1])]
    runpy.run_path(str(script), run_name="__main__")
