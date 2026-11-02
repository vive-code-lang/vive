import shutil
import subprocess


def _sources(directory):
    return directory / "client/core/bench/owned-collections"


def write_source(root, directory):
    source = root / "core/bench/owned-collections"
    dest = _sources(directory)
    dest.mkdir(parents=True)
    for name in ("set.vive", "collections.cpp", "collections.rs"):
        shutil.copyfile(source / name, dest / name)
    (dest / "records.vive").symlink_to(source / "records.vive")
    (directory / "client/core/std").symlink_to(root / "core/std", target_is_directory=True)
    subprocess.run(["git", "apply", str(source / "set-diagnostics/shuffled-workload.patch")],
                   cwd=directory / "client", check=True)
    return dest / "set.vive"


def write_fixtures(root, directory, dest):
    for extension in ("cpp", "rs"):
        shutil.copyfile(_sources(directory) / f"collections.{extension}", dest / f"baseline.{extension}")
