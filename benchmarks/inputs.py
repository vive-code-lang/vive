"""Locate the application revisions behind the benchmarks and historical studies."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from .catalog import ROOT
from .toolchain_sources import issuer_lock


PINS = {
    "ffmpeg": "b48c52d1534eb903101668aa93a3b3ebf72ef4a5",
    "defradb": "2003d646972e561ca0f04167f3d849affe341455",
}


def repository(project):
    # The media cases measure the original compiler corpus at its last in-tree revision.
    repo = "vive" if project == "ffmpeg" else project
    return f"https://github.com/vive-code-lang/{repo}.git"


def source_store(project):
    return ROOT / ".research-cache" / "benchmark-inputs" / project


def git(store, *args):
    result = subprocess.run(["git", "--git-dir", store, *args], text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr.strip() or result.stdout.strip())
    return result.stdout.strip()


def installed_revision(store):
    if store.is_dir():
        return git(store, "for-each-ref", "--format=%(objectname)", "refs/inputs/current") or None
    return None


def install(project):
    """Check out only the project's subtree using its own Git index."""
    revision = PINS[project]
    subtree = f"{revision}:ports/{project}"
    store = source_store(project)
    source = ROOT / "ports" / project
    with issuer_lock(store):
        if not store.is_dir():
            git(store, "init", "--bare", "--quiet")
        if installed_revision(store) != revision:
            git(store, "fetch", "--depth=1", "--no-tags", "--no-recurse-submodules",
                repository(project), revision)
        if source.is_dir():
            # Merge through the existing index, preserving unrelated local work.
            git(store, "--work-tree", source, "read-tree", "-m", "-u", subtree)
        else:
            source.parent.mkdir(exist_ok=True)
            with TemporaryDirectory(dir=source.parent) as temp:
                staged = Path(temp) / project
                staged.mkdir()
                git(store, "--work-tree", staged, "read-tree", "--reset", "-u", subtree)
                staged.rename(source)
        git(store, "update-ref", "refs/inputs/current", revision)
    return source


def require_inputs(missing):
    if missing:
        raise ValueError(
            "Fetch the selected application sources with ./benchmarks/bench inputs " + " ".join(missing)
        )


def tracked_paths(projects, pattern):
    """Enumerate installed application files through their own Git indexes."""
    require_inputs([name for name in projects
                    if not (ROOT / "ports" / name).is_dir() or not source_store(name).is_dir()])
    for name in projects:
        store = source_store(name)
        with issuer_lock(store):
            paths = git(store, "ls-files", "--", pattern).splitlines()
        for path in paths:
            yield f"ports/{name}/{path}"


def provenance(projects):
    """Record which application revisions the selected kernels actually use."""
    names = sorted(set(projects))
    require_inputs([name for name in names if not (ROOT / "ports" / name).is_dir()])
    inputs = {}
    for name in names:
        store = source_store(name)
        with issuer_lock(store):
            revision = installed_revision(store)
            # A locally supplied tree has no known application revision.
            dirty = revision is None or bool(
                git(store, "--work-tree", ROOT / "ports" / name, "diff", "--name-only", f"{revision}:ports/{name}")
            )
            inputs[name] = {"repository": repository(name), "revision": revision, "dirty": dirty}
    return inputs
