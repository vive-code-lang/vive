"""Prepare the published compiler sources used by the incremental build studies."""
import io
from pathlib import Path
import subprocess
import tarfile


# Each pair contains the original producer and its source-organization trial.
PAIRS = {
    "png": ("0337c7b0e", "a5a5849ac"),
    "record-fields": ("28fbc264", "5cbb7afec"),
    "remaining": ("2f836883", "fd3cd34e"),
    "remaining-import": ("ece952c1", "38611105"),
    "record-declarations": ("50366e5e", "8b0adb45"),
    "slice-instruction": ("50366e5e", "8b0adb45"),
}
TARGETS = {
    "png": ("nativeC",),
    "record-fields": ("nativeC", "Vive.Values.Native.RecordFieldsProof"),
    "remaining": ("nativeC", "Vive.Values.RemainingBounds"),
    "remaining-import": ("nativeC", "Vive.Values.RemainingBounds"),
    "record-declarations": ("nativeC",),
    "slice-instruction": ("nativeC",),
}


def materialize(repo, cache, pin):
    """Export one exact source capsule without a compiler or prebuilt Lake traces."""
    target = cache / pin
    if (target / "revision").exists():
        return target
    top = subprocess.check_output(
        ["git", "-C", repo, "ls-tree", "--name-only", f"{pin}:core"], text=True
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
        ["git", "-C", repo, "ls-tree", "--name-only", f"{pin}:ports/ffmpeg"], text=True
    ).splitlines()
    files.extend(f"ports/ffmpeg/{name}" for name in port_files
                 if Path(name).suffix in {".py", ".vive", ".c", ".h"})
    archive = subprocess.check_output(["git", "-C", repo, "archive", pin, "--", *files])
    target.mkdir(parents=True, exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as source:
        source.extractall(target, filter="data")
    revision = subprocess.check_output(["git", "-C", repo, "rev-parse", pin], text=True).strip()
    (target / "revision").write_text(revision + "\n")
    return target


def warm(root, targets, lake):
    return subprocess.run([lake, "build", *targets], cwd=root / "core",
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
