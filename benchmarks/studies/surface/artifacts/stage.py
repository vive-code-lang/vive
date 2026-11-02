#!/usr/bin/env python3
"""Materialize the public source revisions used by the Surface size observers."""
import argparse
from io import BytesIO
from pathlib import Path
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[4]
SHARING = "c7d3bd5b6810c1fda2bd4b8c8d1ed65e7ac68653"
EXPORT_CORE = "7d2c2708b9d3e6176f108a540abfccfe109b8442"
PUBLIC_GROUP = "90874081102d3a8cd4e885dcbb7007e0af6af4ba"
DEFERRED_GROUP = "a0f787fa320246848a729877a81c6431471354ec"
DISPATCH_GROUP = "e30e2448e5f34e6e7aeb565ef34b7638489490e4"
PROVIDER_BEFORE = "f6d33b76dc40e813a66fa8d11d2948b9dbd874ba"
PROVIDER_AFTER = "2ff9ccb29a08845bc88cd768e491eed3b8800f2d"
PROVIDER_FIXTURES = "a798341306207444bb741b81e1ac20c0f52ad707"
PINS = {"call-sharing": [SHARING], "public-exports": [EXPORT_CORE, PUBLIC_GROUP, DEFERRED_GROUP, DISPATCH_GROUP],
        "provider-tool": [PROVIDER_BEFORE, PROVIDER_AFTER, PROVIDER_FIXTURES]}
TARGETS = {SHARING: ["nativeC"], EXPORT_CORE: ["vive", "nativeC"],
           PROVIDER_BEFORE: ["declarations"], PROVIDER_AFTER: ["declarations"]}


def files(repo, pin):
    tree = subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", "--name-only", pin,
                                    "--", "core", "surface", "LICENSE", "NOTICE"], text=True).splitlines()
    result = []
    for name in tree:
        if name in ("LICENSE", "NOTICE"):
            result.append(name)
        elif pin == PROVIDER_FIXTURES and (name == "surface/authoring/provider-edits/tasks.json" or
                name.startswith(("surface/tests/editing/provider-snapshot/fixtures/", "surface/tests/editing/physical-files/"))
                and name.endswith(".vive")):
            result.append(name)
        elif pin in TARGETS and (name in ("core/lakefile.toml", "core/lake-manifest.json", "core/lean-toolchain",
                                           "core/bench/declarations/finite-float.vive") or
                name.startswith(("core/Vive/", "core/tools/")) and name.endswith(".lean") or
                name.startswith("core/") and name.count("/") == 1 and name.endswith(".lean") or
                name.startswith("core/runtime/") and name.endswith((".h", ".c")) or
                name.startswith("core/std/") and name.endswith(".vive")):
            result.append(name)
        elif pin in (SHARING, PUBLIC_GROUP, DEFERRED_GROUP, DISPATCH_GROUP) and (
                name in ("surface/vive", "surface/__init__.py", "surface/tests/call_sharing.py",
                         "surface/tests/compiler_sources.py") or
                name.startswith(("surface/compiler/", "surface/tools/")) and name.endswith((".py", ".json")) or
                name.startswith("surface/tests/export-groups/") and name.endswith((".vive", ".json"))):
            result.append(name)
    return result


def stage(repo, output, studies):
    output.mkdir(parents=True, exist_ok=True)
    for pin in dict.fromkeys(pin for study in studies for pin in PINS[study]):
        target = output / pin[:9]
        if (target / "revision").is_file():
            continue
        archive = subprocess.check_output(["git", "-C", repo, "archive", "--format=tar", pin, "--", *files(repo, pin)])
        with tempfile.TemporaryDirectory(dir=output) as scratch:
            staged = Path(scratch) / pin[:9]
            staged.mkdir()
            with tarfile.open(fileobj=BytesIO(archive)) as source:
                source.extractall(staged, filter="data")
            (staged / "revision").write_text(pin + "\n")
            if not (target / "revision").is_file():
                staged.rename(target)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("studies", nargs="*", help="call-sharing, public-exports or provider-tool")
    a = p.parse_args()
    if set(a.studies) - PINS.keys():
        p.error("unknown study")
    stage(a.repo, a.output, a.studies or PINS)


if __name__ == "__main__":
    main()
