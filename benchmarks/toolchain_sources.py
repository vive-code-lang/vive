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

from benchmarks.source_patches import apply_patch, patch_environment


@contextmanager
def issuer_lock(target: Path):
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.with_name(target.name + '.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def public_bytes(repo, requests):
    """Read named revision/path pairs in one Git batch, including partial source stores."""
    if not requests:
        return {}
    names = ["%s:%s" % tuple(value) for value in requests.values()]
    commands = "".join(f"contents {name}\n" for name in names) + "flush\n"
    reply = subprocess.check_output(["git", "-C", repo, "cat-file", "--batch-command", "--buffer"],
                                    input=commands.encode())
    stream = io.BytesIO(reply)
    bodies = {}
    for key, name in zip(requests, names, strict=True):
        header = stream.readline().split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"Missing public Git witness {name} in {repo}")
        bodies[key] = stream.read(int(header[2]))
        stream.readline()
    return bodies


def archive(repo: Path, revision: str, paths: list[str], destination: Path):
    data = subprocess.check_output(['git', '-C', repo, 'archive', revision, '--', *paths])
    with tarfile.open(fileobj=io.BytesIO(data)) as files:
        files.extractall(destination, filter='data')


def restore_recipe(repo: Path, recipe: dict, destination: Path):
    """Restore a selected source graph from its public Git base and retained delta."""
    destination.mkdir(parents=True, exist_ok=True)
    paths = subprocess.check_output(
        ['git', '-C', repo, 'ls-tree', '-r', '--name-only', recipe['base'], '--', *recipe['paths']], text=True
    ).splitlines()
    if paths:
        archive(repo, recipe['base'], paths, destination)
    if recipe.get('patch'):
        apply_patch(destination, recipe['patch'].encode(), '--whitespace=nowarn')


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


def _retained_patch_applied(source: Path, patch: Path) -> bool:
    marker = source / 'retained-patch-applied'
    if marker.is_file():
        return True
    checked = subprocess.run(['git', 'apply', '--reverse', '--check', patch.resolve()],
                             cwd=source, env=patch_environment(source),
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if checked.returncode:
        return False
    marker.write_text(patch.name + '\n')
    return True


def retained_product_cache(cache: Path, patches, product: Path) -> Path:
    """Select a fresh product directory when a worktree cache may have skipped its patch."""
    replacement = cache / 'source-reissues'
    if (replacement / product.relative_to(cache)).exists():
        return replacement
    for revision, patch in patches:
        source = cache / 'issuers' / revision
        if (replacement / 'issuers' / revision).is_dir():
            return replacement
        with issuer_lock(source):
            if source.is_dir():
                if not _retained_patch_applied(source, patch):
                    return replacement
            elif product.exists():
                worktree = subprocess.run(['git', '-C', cache, 'rev-parse', '--is-inside-work-tree'],
                                          capture_output=True, text=True)
                if worktree.stdout.strip() == 'true':
                    return replacement
    return cache


def prepare_core(repo: Path, cache: Path, revision: str, *, base: str | None = None,
                 patch: Path | None = None) -> Path:
    """Restore a Core issuer, optionally applying its retained Git diff to a public base."""
    target = cache / 'issuers' / revision
    replacement = cache / 'source-reissues'
    if patch and (replacement / 'issuers' / revision).is_dir():
        return prepare_core(repo, replacement, revision, base=base, patch=patch)
    with issuer_lock(target):
        if patch and target.is_dir() and not _retained_patch_applied(target, patch):
            # A compiler or observer can still be using the existing tree and its binaries.
            return prepare_core(repo, replacement, revision, base=base, patch=patch)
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
                    apply_patch(source, patch)
                    (source / 'retained-patch-applied').write_text(patch.name + '\n')
                    resolved = revision
                else:
                    resolved = subprocess.check_output(['git', '-C', repo, 'rev-parse', revision], text=True).strip()
                (source / 'revision').write_text(resolved + '\n')
                source.rename(target)
    return target / 'core'

def build_issuer(repo, cache, pin, lake, *, base=None, patch=None):
    """Materialize and compile one pinned nativeC source tree in the shared cache."""
    from .build import build_compiler

    core = prepare_core(repo, cache, pin, base=base, patch=patch)
    with issuer_lock(core.parent):
        build_compiler(core, lake, immutable=True)
    return core


def rust_interface(core):
    """Use the Rust interface belonging to the selected current or historical compiler."""
    bindings = core / "tools/rust_host.py"
    if bindings.is_file():
        return bindings, "nativeC", ["-L", f"native={os.environ.get('VIVE_RUST_LIB_DIR', core / '.lake/build/rust-host')}"]
    return core / ".lake/build/bin/nativeRust", "nativeRust", []
