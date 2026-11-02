"""Materialize pinned benchmark inputs and Lean compiler sources in a shared cache."""
from contextlib import contextmanager
import fcntl
import io
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile


@contextmanager
def issuer_lock(target: Path):
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.with_name(target.name + '.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def archive(repo: Path, revision: str, paths: list[str], destination: Path):
    data = subprocess.check_output(['git', '-C', repo, 'archive', revision, '--', *paths])
    with tarfile.open(fileobj=io.BytesIO(data)) as files:
        files.extractall(destination, filter='data')


def restore_program(repo: Path, revision: str, source: str, destination: Path, *, unified=False):
    """Restore a Vive input and its relative imports at the same Git revision."""
    seen = set()

    def materialize(name):
        if name in seen:
            return
        seen.add(name)
        body = subprocess.check_output(['git', '-C', repo, 'show', f'{revision}:{name}'], text=True)
        for child in re.findall(r'^import\s+(\S+\.vive)(?=\s|$)', body, flags=re.MULTILINE):
            materialize(os.path.normpath(str(Path(name).parent / child)))
        path = destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body.replace('import storage\n', '') if unified else body)

    materialize(source)
    return destination / source


def prepare_core(repo: Path, cache: Path, revision: str, *, base: str | None = None,
                 patch: Path | None = None) -> Path:
    """Restore a Core issuer, optionally applying its retained Git diff to a public base."""
    target = cache / 'issuers' / revision
    with issuer_lock(target):
        if not target.is_dir():
            source_revision = base or revision
            names = subprocess.check_output(
                ['git', '-C', repo, 'ls-tree', '--name-only', source_revision + ':core'], text=True
            ).splitlines()
            roots = {'Vive', 'runtime', 'std', 'lean-toolchain'}
            paths = ['core/' + name for name in names if name in roots or name.endswith(('.lean', '.toml', '.json'))]
            with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
                source = Path(scratch) / 'source'
                source.mkdir()
                archive(repo, source_revision, paths, source)
                if patch:
                    subprocess.run(['git', 'apply', patch.resolve()], cwd=source, check=True)
                    resolved = revision
                else:
                    resolved = subprocess.check_output(['git', '-C', repo, 'rev-parse', revision], text=True).strip()
                (source / 'revision').write_text(resolved + '\n')
                source.rename(target)
    return target / 'core'
