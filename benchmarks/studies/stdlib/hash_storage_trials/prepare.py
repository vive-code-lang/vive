"""Recover the exact measured hash-library and compiler inputs from public Git bases."""
from contextlib import contextmanager
import fcntl
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch, source_cache


def inventory(name):
    return json.loads(gzip.decompress((HERE / "recovery" / (name + ".json.gz")).read_bytes()))


@contextmanager
def cache_lock(cache, name):
    locks = cache / "locks"
    locks.mkdir(parents=True, exist_ok=True)
    with (locks / name).open("a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        yield


def stage(repo, cache, label, spec):
    with cache_lock(cache, "source-" + label):
        return restore_source(repo, cache, label, spec)


def restore_source(repo, cache, label, spec):
    target = cache / "source" / label
    if (target / "source.json").is_file():
        return target
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
        tree = Path(temporary) / "source"
        tree.mkdir()
        objects = [spec["public_base"] + ":" + path for path in spec["base_paths"]]
        # Large batch output can fill the stdout pipe while Git still reads the request.
        with tempfile.TemporaryFile() as requests:
            requests.write(("\n".join(objects) + "\n").encode())
            requests.seek(0)
            data = subprocess.check_output(["git", "-C", repo, "cat-file", "--batch"], stdin=requests)
        cursor = 0
        for path in spec["base_paths"]:
            end = data.index(b"\n", cursor)
            _, kind, length = data[cursor:end].split()
            if kind != b"blob":
                raise ValueError("Expected a Git blob for " + path)
            cursor = end + 1
            destination = tree / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data[cursor:cursor+int(length)])
            cursor += int(length) + 1
        if spec.get("patch"):
            original = gzip.decompress((HERE / "recovery" / spec["patch"]).read_bytes())
            apply_patch(tree, original, "--binary", "--whitespace=nowarn")
        metadata = cache / "public-base" / (label + ".git")
        metadata.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git","init","-q","--bare",metadata], check=True)
        common = subprocess.check_output(["git","-C",repo,"rev-parse","--path-format=absolute",
                                          "--git-common-dir"], text=True).strip()
        (metadata/"objects/info/alternates").write_text(str(Path(common)/"objects")+"\n")
        subprocess.run(["git","--git-dir",metadata,"update-ref","HEAD",spec["public_base"]], check=True)
        (tree/".git").write_text("gitdir: "+str(metadata.resolve())+"\n")
        (tree/"source.json").write_text(json.dumps({"historical_revision":spec["revision"],
                                                    "public_base":spec["public_base"]},indent=2)+"\n")
        tree.rename(target)
    return target

