"""Materialize the application sources used by the compiler performance suite."""

from pathlib import Path
import shutil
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


def migrate_sources(kernels, applications, destination, lake):
    """Read selected historical programs against the draft SDK and retain their 1.x source."""
    if not applications:
        return {}
    from scripts.migrate491.build import REVISION, observer
    from scripts.migrate491.driver import propose

    roots, wrappers = set(), set()
    for k in kernels:
        if not k.application:
            continue
        if k.application_imports:
            roots.update(Path("ports", k.application, p) for p in k.application_imports)
            wrappers.add(Path(k.source))
        else:
            roots.add(Path(k.source))
        roots.update(Path(dst) for _, dst in k.module_choices)

    with issuer_lock(ROOT / ".research-cache/draft491"), TemporaryDirectory() as temp:
        draft = observer(lake=lake)
        stage = Path(temp).resolve()
        # Relative imports in the pinned trees must reach the original SDK.
        (stage / "core").symlink_to(draft / "core", target_is_directory=True)
        for project in applications:
            for path in (ROOT / "ports" / project).rglob("*.vive"):
                copy = stage / path.relative_to(ROOT)
                copy.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, copy)
        files, converted = propose([stage / p for p in sorted(roots)], draft)
        for src in files.values():
            if src.issues:
                raise ValueError("\n".join(src.issues))
        programs = {p.relative_to(stage): text for p, text in converted.items()}
    programs.update((p, (ROOT / p).read_text()) for p in wrappers)
    for path, text in programs.items():
        target = destination / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)
    for app in applications.values():
        app["migration_base"] = REVISION
    return {ROOT / p: destination / p for p in programs}
