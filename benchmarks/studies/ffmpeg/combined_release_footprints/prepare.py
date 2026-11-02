"""Restore the historical source and build a selected complete FFmpeg release image."""
import argparse
import fcntl
import gzip
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

from products import build_application, build_sdk
from run import HERE, image_key, original


ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch, source_cache


def apply_step(repo, destination, step):
    for name in step.get("remove", []):
        (destination / name).unlink()
    for revision, paths in step.get("restore", {}).items():
        with tempfile.TemporaryFile() as payload:
            subprocess.run(["git", "-C", str(repo), "archive", revision, "--", *paths], stdout=payload, check=True)
            payload.seek(0)
            with tarfile.open(fileobj=payload) as bundle:
                bundle.extractall(destination, filter="data")
    if step.get("patch"):
        patch = lzma.decompress((HERE / "sources" / step["patch"]).read_bytes())
        apply_patch(destination, patch, "--whitespace=nowarn")


def release_cache(cache, release, treatment, manifest):
    """Keep the source and linked images from a skipped historical delta together."""
    stages = {s["release"]: s for s in manifest["editions"]}
    probes = []
    for edition in dict.fromkeys(("original", treatment)):
        target = cache / "sources" / release / edition
        if not (target / "source.json").is_file():
            continue
        step = stages[release] if edition == "original" else manifest["corrections"][release + "/" + edition]
        if step.get("patch"):
            probes.append((target, lzma.decompress((HERE / "sources" / step["patch"]).read_bytes())))
    return source_cache(cache, "combined-release-" + release, probes)


def stage_source(repo, cache, release, treatment="original"):
    manifest = json.loads(gzip.decompress((HERE / "sources" / "manifest.json.gz").read_bytes()))
    cache = release_cache(cache, release, treatment, manifest)
    target = cache / "sources" / release / treatment
    target.parent.mkdir(parents=True, exist_ok=True)
    with (target.parent / (treatment + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if (target / "source.json").is_file():
            return target
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "tree"
            tree.mkdir()
            for step in manifest["editions"]:
                apply_step(repo, tree, step)
                if step["release"] == release:
                    break
            else:
                raise ValueError(f"Unknown release {release}")
            if treatment != "original":
                apply_step(repo, tree, manifest["corrections"][release + "/" + treatment])
            (tree / "source.json").write_text(json.dumps({"release": step["revision"], "treatment": treatment}) + "\n")
            tree.rename(target)
    return target


def compiler(source, lean_bin):
    core = source / "core"
    executable = core / ".lake/build/bin/nativeC"
    with (source / "issuer.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not executable.is_file():
            env = dict(os.environ)
            if lean_bin:
                env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
            subprocess.run(["lake", "build", "nativeC"], cwd=core, env=env, check=True)
    return executable


def upstream_archive(cache, revision):
    archive = cache / ("FFmpeg-" + revision + ".tar.gz")
    if not archive.is_file():
        with tempfile.TemporaryDirectory(dir=cache) as directory:
            temp = Path(directory) / "source.tar.gz"
            urllib.request.urlretrieve("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + revision, temp)
            temp.replace(archive)
    return archive


def record(cache, rows, files, revision):
    path = cache / "products.json"
    with (cache / "catalog.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        catalog = json.loads(path.read_text()) if path.is_file() else {"images": {}}
        for row in rows:
            product = files[row["program"]]
            catalog["images"][image_key(row)] = {"path": str(product.relative_to(cache)), "origin": "source build", "source": revision}
        temp = path.with_suffix(".tmp")
        temp.write_text(json.dumps(catalog, indent=2) + "\n")
        temp.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT, help="Public Vive Git checkout or bare repository with the source witnesses.")
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_FFMPEG_RELEASE_CACHE", Path(tempfile.gettempdir()) / "vive-ffmpeg-combined-releases")))
    parser.add_argument("--release", choices=tuple(original()["releases"]), default="0dd68e59")
    parser.add_argument("--profile", choices=("builtin", "checked", "external", "application"), default="checked")
    parser.add_argument("--arm", choices=("stock", "vive"), default="stock")
    parser.add_argument("--treatment", default="original")
    parser.add_argument("--program", action="append", help="Select one or more application programs.")
    parser.add_argument("--stage-only", action="store_true", help="Restore sources without building an SDK.")
    parser.add_argument("--archive", type=Path, help="Prepared upstream FFmpeg 8.1.1 Git source archive.")
    parser.add_argument("--native-c", type=Path, help="Prepared nativeC for this original source revision.")
    parser.add_argument("--lean-bin", type=Path, help="Directory containing Lean and Lake 4.19.0.")
    parser.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 8))
    args = parser.parse_args()
    cache = args.cache.resolve()
    data = original()
    revision = data["releases"][args.release]
    source = stage_source(args.repo.resolve(), cache, args.release, args.treatment)
    if args.stage_only:
        print(source)
        return
    arm = "vive" if args.profile == "application" else args.arm
    rows = [row for row in data["sizes"] if row["release"] == args.release and row["profile"] == args.profile
            and row["treatment"] == args.treatment and row["arm"] == arm and (not args.program or row["program"] in args.program)]
    if not rows:
        raise SystemExit("The retained release did not measure this selection.")
    build_cache = source.parents[2]
    source_original = stage_source(args.repo.resolve(), build_cache, args.release)
    native = args.native_c.resolve() if args.native_c else source_original / "core/.lake/build/bin/nativeC"
    if arm == "vive" and not args.native_c:
        native = compiler(source_original, args.lean_bin)
    output = build_cache / "products" / args.release / args.treatment / args.profile
    reports = build_cache / "receipts"
    reports.mkdir(parents=True, exist_ok=True)
    if args.profile == "application":
        builtin = build_cache / "products" / args.release / "original/builtin"
        if any("registered" in row["program"] for row in rows) and not (builtin / "vive/ffmpeg").is_file():
            archive = args.archive.resolve() if args.archive else upstream_archive(cache, data["upstream"])
            build_sdk(source_original, builtin, native, archive, revision, "builtin", "vive", args.jobs, reports / (args.release + "-builtin-vive.json"))
        files = {row["program"]: build_application(source, output / row["program"], native, builtin / "vive", row["program"]) for row in rows}
    else:
        archive = args.archive.resolve() if args.archive else upstream_archive(cache, data["upstream"])
        receipt = reports / ("-".join((args.release, args.treatment, args.profile, arm)) + ".json")
        files = build_sdk(source, output, native, archive, revision, args.profile, arm, args.jobs, receipt)
    record(cache, rows, files, revision)
    print(cache / "products.json")


if __name__ == "__main__":
    main()

