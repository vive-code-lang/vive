"""Stage the original benchmark program and the adapter for each compiler."""
import shutil
import subprocess
import tempfile
from pathlib import Path

from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

BEFORE = 'b5df8260c36f9208b1617c1a51c9fc84aace0bed'
AFTER = 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'
OPT = 'core/bench/optimizer'
COLLECTIONS = 'core/bench/collections'
LOOPS = OPT + '/loop-version'


def source_view(repo, cache, panel, driver):
    revision = panel['source_revision']
    target = cache / 'views' / panel['family'] / revision / driver
    with issuer_lock(target):
        if target.is_dir():
            return target
        with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
            view = Path(scratch) / 'source'
            view.mkdir()
            common = [OPT + '/bench.py', OPT + '/containers.py', COLLECTIONS + '/run.py']
            if panel['family'] == 'collections':
                adapters = [OPT + '/workloads/collection-' + f for f in ('adapter.c', 'clock.c')]
                controls = [COLLECTIONS + '/containers.' + ext for ext in ('cpp', 'rs')]
                programs = [COLLECTIONS + '/' + case + '.vive' for case in ('vector', 'deque', 'map')]
            else:
                names = subprocess.check_output(
                    ['git', '-C', repo, 'ls-tree', '-r', '--name-only', driver, LOOPS], text=True).splitlines()
                adapters = [name for name in names if name.endswith(('.py', '.c'))]
                controls = [LOOPS + '/transform.' + ext for ext in ('cpp', 'rs')]
                original = subprocess.check_output(
                    ['git', '-C', repo, 'ls-tree', '-r', '--name-only', revision, LOOPS], text=True).splitlines()
                programs = [name for name in original if name.endswith(('/transform.vive', '/owned-prefix.vive'))]
            archive(repo, driver, common + adapters, view)
            archive(repo, revision, controls, view)
            for program in programs:
                restore_program(repo, revision, program, view, unified=(driver == AFTER))
            view.rename(target)
    return target


def compiler(repo, cache, revision, supplied=None):
    core = supplied.resolve() if supplied else prepare_core(repo, cache, revision)
    backend = core / '.lake/build/bin/nativeC'
    targets = [] if backend.is_file() else ['nativeC']
    if revision == AFTER and not backend.with_name('optimizerFrame').is_file():
        source = 'core/bench/optimizer/FrameEntry.lean'
        if not (core.parent / source).is_file():
            archive(repo, revision, [source], core.parent)
        targets.append('optimizerFrame')
    if targets:
        with issuer_lock(core.parent / 'optimizer-size-build'):
            subprocess.run(['lake', 'build', *targets], cwd=core, check=True)
    return core


def tool_directory(out, clang, clangxx, rustc):
    root = out / 'toolchain'
    root.mkdir(exist_ok=True)
    for name, executable in [('clang', clang), ('clang++', clangxx), ('rustc', rustc)]:
        destination = root / name
        resolved = Path(shutil.which(executable) or executable).absolute()
        if destination.is_symlink():
            destination.unlink()
        destination.symlink_to(resolved)
    return root
