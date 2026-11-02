"""Apply retained diffs relative to a staged source tree, including caches inside Git."""
import filecmp
from itertools import combinations
import os
from pathlib import Path
import subprocess


def patch_environment(directory, env=None):
    environment = dict(os.environ if env is None else env)
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE", "GIT_PREFIX"):
        environment.pop(key, None)
    environment["GIT_CEILING_DIRECTORIES"] = str(Path(directory).resolve().parent)
    return environment


def apply_patch(directory, patch, *options):
    data = patch if isinstance(patch, bytes) else Path(patch).read_bytes()
    subprocess.run(["git", "apply", *options, "-"], cwd=directory, env=patch_environment(directory),
                   input=data, check=True)


def skipped_patch(directory, patch, *options):
    """A surviving preimage admits the forward edit and refuses the reverse."""
    if not directory.is_dir():
        return False
    data = patch if isinstance(patch, bytes) else Path(patch).read_bytes()
    check = ["git", "apply", "--no-index", "--check", "--whitespace=nowarn", *options]
    args = dict(cwd=directory, env=patch_environment(directory), input=data, capture_output=True)
    return (subprocess.run([*check, "--reverse", "-"], **args).returncode != 0
            and subprocess.run([*check, "-"], **args).returncode == 0)


def source_cache(cache, family, patches):
    """Keep a proven stale source and its derived products available to existing readers."""
    replacement = cache / "source-reissues" / family
    if replacement.exists() or any(skipped_patch(tree, patch, *flags) for tree, patch, *flags in patches):
        return replacement
    return cache


def compiler_cache(cache, family, roles, base_source=None):
    """Distinct historical compilers must not retain the same unpatched executable."""
    replacement = cache / "source-reissues" / family
    if replacement.exists():
        return replacement
    binaries = [cache / role / "nativeC" for role in roles]
    if base_source is not None:
        binaries.append(Path(base_source) / "core/.lake/build/bin/nativeC")
    present = [binary for binary in binaries if binary.is_file()]
    if any(filecmp.cmp(a, b, shallow=False) for a, b in combinations(present, 2)):
        return replacement
    return cache
