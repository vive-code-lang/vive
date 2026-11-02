"""Prepare the published compiler sources used by the incremental build studies."""
import io
from pathlib import Path
import subprocess
import tarfile

from benchmarks.source_patches import apply_patch, source_cache

from .organization import FAMILIES, HISTORICAL_COMPILERS


# Each pair contains the original producer and its source-organization trial.
PAIRS = {
    "png": ("0337c7b0e", "a5a5849ac"),
    "record-fields": ("28fbc264", "5cbb7afec"),
    "remaining": ("2f836883", "fd3cd34e"),
    "remaining-import": ("ece952c1", "38611105"),
    "record-declarations": ("50366e5e", "8b0adb45"),
    "slice-instruction": ("50366e5e", "8b0adb45"),
}
PAIRS.update({name: pair for name, (pair, edits) in FAMILIES.items()})
TARGETS = {
    "png": ("nativeC",),
    "record-fields": ("nativeC", "Vive.Values.Native.RecordFieldsProof"),
    "remaining": ("nativeC", "Vive.Values.RemainingBounds"),
    "remaining-import": ("nativeC", "Vive.Values.RemainingBounds"),
    "record-declarations": ("nativeC",),
    "slice-instruction": ("nativeC",),
}
TARGETS.update({name: ("nativeC",) for name in FAMILIES})
TARGETS["reference-memory-release"] = ("nativeC", "vive", "Vive.Values.Run")


def materialize(repo, cache, pin):
    """Export one exact source capsule without a compiler or prebuilt Lake traces."""
    base, retained, change = HISTORICAL_COMPILERS.get(pin, (pin, None, None))
    patch = Path(__file__).parent / "history" / change if change else None
    if patch:
        cache = source_cache(cache, "dev-loop-" + pin, [(cache / pin, patch)])
    target = cache / pin
    if (target / "revision").exists():
        return target
    top = subprocess.check_output(
        ["git", "-C", repo, "ls-tree", "--name-only", f"{base}:core"], text=True
    ).splitlines()
    files = [f"core/{name}" for name in top if name.endswith(".lean")]
    files.extend(f"core/{name}" for name in (
        "Vive", "std", "runtime", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    ))
    files.extend((
        "core/bench/owned-collections", "core/bench/optimizer/remaining-bounds",
        "core/bench/owned-vector/ownership.vive", "core/bench/owned-vector/ownership_driver.c",
    ))
    port_files = subprocess.check_output(
        ["git", "-C", repo, "ls-tree", "--name-only", f"{base}:ports/ffmpeg"], text=True
    ).splitlines()
    files.extend(f"ports/ffmpeg/{name}" for name in port_files
                 if Path(name).suffix in {".py", ".vive", ".c", ".h"})
    if pin in {x for pair, _ in FAMILIES.values() for x in pair}:
        files.extend(("core/bench/foreign", "core/bench/concurrency/joined-bytes", "core/bench/resource/fault-stack"))
    present = subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", "--name-only", base, "--", *files], text=True).splitlines()
    archive = subprocess.check_output(["git", "-C", repo, "archive", base, "--", *present])
    target.mkdir(parents=True, exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as source:
        source.extractall(target, filter="data")
    if patch:
        apply_patch(target, patch)
    revision = retained or subprocess.check_output(["git", "-C", repo, "rev-parse", base], text=True).strip()
    (target / "revision").write_text(revision + "\n")
    return target


def warm(root, targets, lake):
    return subprocess.run([lake, "build", *targets], cwd=root / "core",
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
