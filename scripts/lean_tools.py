"""Select Lean for nested commands while keeping the host C compiler and linker."""
from contextlib import contextmanager
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile


def module_name(path):
    """Spell a Lean source path relative to its module root as a Lake module name."""
    return '.'.join(p if p.isidentifier() else f'«{p}»' for p in path.with_suffix('').parts)


def main_checkout(root):
    """Find shared tools in the main checkout of a linked worktree."""
    if not (root / '.git').is_file():
        return root
    common = subprocess.check_output(['git', 'rev-parse', '--path-format=absolute', '--git-common-dir'],
                                     cwd=root, text=True).strip()
    return Path(common).parent


def lake_for(project, requested):
    """Find the selected Lake, or the pinned toolchain cached by the main checkout."""
    lake = requested or os.environ.get('VIVE_BENCH_LAKE') or shutil.which('lake')
    if lake:
        return lake
    version = (project / 'lean-toolchain').read_text().strip().split(':v')[-1]
    target = platform.system().lower()
    if platform.machine().lower() in {'aarch64', 'arm64'}:
        target += '_aarch64'
    here = project.resolve()
    root = next((p for p in (here, *here.parents) if (p / '.git').exists()), None)
    if root:
        cached = main_checkout(root) / '.research-cache/toolchains' / f'lean-{version}-{target}/bin/lake'
        if cached.is_file():
            return str(cached)
    raise ValueError(f'Install Lean {version} with elan or pass --lake /path/to/lake')


@contextmanager
def lean_tools(lake):
    lake = Path(shutil.which(str(lake)) or lake).absolute()
    with tempfile.TemporaryDirectory(prefix='vive-lean-') as directory:
        tools = Path(directory)
        (tools / 'lake').symlink_to(lake)
        lean = lake.with_name('lean')
        if lean.is_file():
            (tools / 'lean').symlink_to(lean)
        yield lake, {**os.environ, 'PATH': directory + os.pathsep + os.environ['PATH']}
