"""Run historical observers that inspect their Git revision and clean input paths."""
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from benchmarks.studies.defradb.fifo_build import git_archive


@contextmanager
def historical_view(repository, revision, directories, prepared=None):
    if prepared is not None:
        tree = prepared / revision[:8]
        actual = subprocess.check_output(["git", "-C", tree, "rev-parse", "HEAD"], text=True).strip()
        if actual != revision:
            raise ValueError(f"Expected {revision} in {tree}, found {actual}")
        yield tree
        return
    with TemporaryDirectory(prefix="vive-surface-history-") as temporary:
        tree = Path(temporary) / "source"
        subprocess.run(["git", "-C", repository, "worktree", "add", "--detach", "--no-checkout", tree, revision],
                       check=True, stdout=sys.stderr)
        try:
            subprocess.run(["git", "-C", tree, "sparse-checkout", "set", *directories], check=True, stdout=sys.stderr)
            subprocess.run(["git", "-C", tree, "checkout", "--detach", revision], check=True, stdout=sys.stderr)
            yield tree
        finally:
            subprocess.run(["git", "-C", repository, "worktree", "remove", "--force", tree], check=True, stdout=sys.stderr)


def prepare_core_tools(repository, view, source, cache_root, lake, jobs):
    target = view / "core/.lake"
    if all((target / "build/bin" / name).is_file() for name in ("nativeC", "vive", "declarations")):
        return
    tree_id = subprocess.check_output(["git", "-C", repository, "rev-parse", source + ":core"], text=True).strip()
    cache = cache_root / tree_id
    if not (cache / "core/lean-toolchain").is_file():
        git_archive(repository, source, cache, "core")
    built = cache / "core/.lake"
    if not all((built / "build/bin" / name).is_file() for name in ("nativeC", "vive", "declarations")):
        subprocess.run([lake, "build", "vive", "nativeC", "declarations"], cwd=cache / "core", check=True,
                       stdout=sys.stderr, env=os.environ | {"LEAN_NUM_THREADS": str(jobs)})
    target.mkdir(exist_ok=True)
    for item in built.iterdir():
        link = target / item.name
        if not link.exists():
            link.symlink_to(item.resolve(), target_is_directory=item.is_dir())
