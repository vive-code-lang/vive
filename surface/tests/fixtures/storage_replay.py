"""Run the retired Surface storage experiments with their original Python compiler."""
from contextlib import contextmanager
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

from surface.tests.retained_evidence.core_source import for_replay

ROOT = Path(__file__).resolve().parents[3]
LAST_PYTHON = '357e1f21343e527fad9361569a3654a19cde0374'
REGRESSED_BUDGET = 'ea6d26e35ddfd0892582ae5c6bcc8fcf5cae9a45'
FIXED_BUDGET = '11bdac21b8a6ffd50438cacf419f456265acde77'
PEER_BUDGET = '4b1b6cd50b72a5d9ad61b3096c77127d6a41bdd8'


@contextmanager
def compiler_snapshot(script, revision=LAST_PYTHON):
    """Materialize the caller, emitter and its source-level dependencies together."""
    script = Path(script).resolve().relative_to(ROOT)
    paths = ['surface/compiler', 'surface/tools', 'surface/vive', str(script)]
    if 'temporary-words' in script.parts:
        paths.append('surface/tests/temporary-words/terminal-drops/transform.py')
    with tempfile.TemporaryDirectory(prefix='vive-python-storage-') as folder:
        tree = Path(folder)
        archive = subprocess.check_output(['git', 'archive', revision, *paths], cwd=ROOT)
        with tarfile.open(fileobj=io.BytesIO(archive)) as snapshot:
            snapshot.extractall(tree, filter='data')
        # Qualification uses the caller's real Core toolchain and provider files.
        (tree / 'core').symlink_to(ROOT / 'core', target_is_directory=True)
        yield tree / script


def replay_core(historical):
    """Retain the original output and adapt its retired import for today's Core loader."""
    text = historical.read_text()
    current = historical.with_suffix('.replay.vive')
    current.write_text(for_replay(text))
    return current


def emitter_command(original, argv):
    # Some historical emitters let Diagnostic escape. Use their own diagnostic
    # class and record, so both successful products and budget refusals are observable.
    driver = """import json, runpy, sys
from pathlib import Path
script = Path(sys.argv.pop(1))
sys.path.insert(0, str(next(p for p in script.parents if (p/'surface/compiler').is_dir())))
from surface.compiler.frontend import Diagnostic
sys.argv[0] = str(script)
try:
    runpy.run_path(str(script), run_name='__main__')
except Diagnostic as error:
    print(json.dumps({'status':'rejected','diagnostic':error.record()}), file=sys.stderr)
    raise SystemExit(2)
"""
    return [sys.executable, '-E', '-c', driver, str(original), *argv]


def replay(script, argv, revision=LAST_PYTHON, *, record_revision=False):
    """Forward the original outcome and identify the compiler in its JSON receipt."""
    with compiler_snapshot(script, revision) as original:
        result = subprocess.run(emitter_command(original, argv), capture_output=True, text=True)
    if not record_revision:
        sys.stdout.write(result.stdout)
        sys.stderr.write(result.stderr)
        return result.returncode
    for stream, output in ((sys.stdout, result.stdout), (sys.stderr, result.stderr)):
        if not output:
            continue
        try:
            record = json.loads(output)
        except ValueError:
            stream.write(output)
        else:
            if isinstance(record, dict):
                record['storage_compiler_revision'] = revision
                stream.write(json.dumps(record) + '\n')
            else:
                stream.write(output)
    return result.returncode
