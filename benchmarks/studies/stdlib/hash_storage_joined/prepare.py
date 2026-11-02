"""Stage the original public compiler, two-clock operator, paired tapes and C++ control."""
import gzip
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def pins():
    return json.loads(gzip.decompress((HERE / "inputs.json.gz").read_bytes()))


def restore(repo, revision, paths, target):
    for destination, source in paths.items():
        path = target / destination
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("wb") as output:
            subprocess.run(["git", "-C", repo, "show", f"{revision}:{source}"], stdout=output, check=True)


def stage(repo, cache):
    target = cache / "source"
    if (target / "inputs.json").is_file():
        return target
    cache.mkdir(parents=True, exist_ok=True)
    spec = pins()
    with tempfile.TemporaryDirectory(dir=cache, prefix="hash-stage-") as directory:
        temporary = Path(directory) / "source"
        restore(repo, spec["source"], {p:p for p in spec["original_paths"]}, temporary)
        restore(repo, spec["report"], {p:p for p in spec["history_paths"]}, temporary)
        restore(repo, spec["cpp"], spec["cpp_paths"], temporary / "cpp")
        restore(repo, spec["cpp_word"], {"clock.cpp": spec["cpp_word_path"]}, temporary / "cpp")
        (temporary / "inputs.json").write_text(json.dumps(spec, indent=2) + "\n")
        temporary.rename(target)
    return target


def pin_directory(repo, cache):
    """Give the unmodified original builder a Git HEAD for its source attribution."""
    target = cache / "source-revision.git"
    if not target.is_dir():
        subprocess.run(["git", "init", "-q", "--bare", target], check=True)
    common = subprocess.check_output(["git", "-C", repo, "rev-parse", "--path-format=absolute",
                                      "--git-common-dir"], text=True).strip()
    (target / "objects/info/alternates").write_text(str(Path(common) / "objects") + "\n")
    subprocess.run(["git", "--git-dir", target, "update-ref", "HEAD", pins()["source"]], check=True)
    return target
