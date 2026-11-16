"""Launch a declaration observer and its compiler from the same published revision."""
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.surface.history_source import historical_view


def replay(script, revision):
    observer = Path(script).resolve().relative_to(ROOT)
    with historical_view(ROOT, revision, ('core', 'surface', 'docs/spec/results')) as source:
        script = source / observer
        env = os.environ.copy()
        env['PYTHONPATH'] = os.pathsep.join(str(p) for p in (script.parent, source, source / 'surface'))
        return subprocess.run([sys.executable, script, *sys.argv[1:]], env=env).returncode
