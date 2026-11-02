from pathlib import Path
import runpy


def write_source(root, work):
    sources = runpy.run_path(str(Path(__file__).resolve().parents[1] / "std_queue_common/sources.py"))
    return sources['trace'](root, work, 'deque-filter', 'owner')


def write_fixtures(root, work, prepared):
    sources = runpy.run_path(str(Path(__file__).resolve().parents[1] / "std_queue_common/sources.py"))
    sources["marked_controls"](root, prepared, 'deque-filter', 'owner')
