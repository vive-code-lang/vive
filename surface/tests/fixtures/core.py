"""Replay Core calls and read checked provider declarations."""
import json
from pathlib import Path
import subprocess

BIN = Path(__file__).resolve().parents[3] / 'core/.lake/build/bin'


def _run(tool, *args):
    run = subprocess.run([BIN / tool, *args], capture_output=True, text=True, timeout=120)
    if run.returncode:
        raise AssertionError(f'{tool} {args} exited with {run.returncode}\n{run.stdout}{run.stderr}')
    return run.stdout


def collection_rows(path, cases, *, entry='surface_export'):
    """Replay allocation attempts against a named worker in Core Reference."""
    arguments = [','.join(map(str, case['inputs'])) + '/' + str(case.get('deny_allocation', -1))
                 for case in cases]
    return [json.loads(line) for line in _run('collectionCases', path, '--entry', entry, *arguments).splitlines()]


def provider_interface(path):
    return json.loads(_run('declarations', '--snapshot', path))['interface']
