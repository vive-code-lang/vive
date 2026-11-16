"""Restore an operation research receiver at its specified compiler/tools revision."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def replay(script, root, revision, lake, artifacts):
    """Run the original receiver and its matching Core tools in an isolated checkout."""
    root = Path(root)
    revision = subprocess.check_output(
        ['git', 'rev-parse', '--verify', revision + '^{commit}'], cwd=root, text=True).strip()
    with tempfile.TemporaryDirectory(prefix='vive-operation-replay-') as directory:
        checkout = Path(directory) / 'source'
        subprocess.run(['git', 'worktree', 'add', '--detach', '--quiet', checkout, revision],
                       cwd=root, check=True)
        try:
            original = checkout / Path(script).resolve().relative_to(root)
            if not (checkout / 'surface/compiler/operation_calls.py').is_file():
                raise SystemExit(f'{revision} does not contain the historical operation planner')
            lake = Path(lake).absolute()
            # Old declaration targets can schedule their shared projection twice in one build.
            subprocess.run([lake, 'build', '+Vive.Values.Declarations:olean'],
                           cwd=checkout / 'core', check=True)
            subprocess.run([lake, 'build', 'vive', 'declarations', 'nativeC'],
                           cwd=checkout / 'core', check=True)
            # Keep caller-selected paths valid when the receiver switches to its revision.
            args = list(sys.argv[1:])
            for flag, value in [('--artifacts', Path(artifacts).absolute()),
                                ('--lake', lake), ('--core-tools-built-from', revision)]:
                if flag in args:
                    args[args.index(flag) + 1] = str(value)
                else:
                    args = [flag + '=' + str(value) if a.startswith(flag + '=') else a for a in args]
            run = subprocess.run([sys.executable, original, *args], cwd=checkout,
                                 env={**os.environ, 'PYTHONPATH': str(checkout)})
            return run.returncode
        finally:
            subprocess.run(['git', 'worktree', 'remove', '--force', checkout], cwd=root, check=True)
