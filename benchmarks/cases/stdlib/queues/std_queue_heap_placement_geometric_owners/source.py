from pathlib import Path
import runpy


def write_source(root, work):
    sources = runpy.run_path(str(Path(__file__).resolve().parents[1] / "std_queue_common/sources.py"))
    return sources["heap_placement"](root, work, "geometric", "owners")
