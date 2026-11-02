"""Restore the original compiler, runtime, normal library and four-credit treatment."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
SOURCE = HERE / "source"


def recipe():
    return json.loads(gzip.decompress((SOURCE / "revisions.json.gz").read_bytes()))


def apply(folder, name):
    subprocess.run(["git", "apply", "--whitespace=nowarn", SOURCE / name], cwd=folder, check=True,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(folder.resolve())})


def stage(repo, cache):
    target = cache / "source"
    if (target / "revisions.json").is_file():
        return target
    cache.mkdir(parents=True, exist_ok=True)
    revisions = recipe()
    with tempfile.TemporaryDirectory(dir=cache, prefix="rank-source-") as directory:
        temporary = Path(directory) / "source"
        normal = temporary / "normal"
        normal.mkdir(parents=True)
        for name in revisions["base_paths"]:
            path = normal / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("wb") as output:
                subprocess.run(["git", "-C", repo, "show", f"{revisions['base']}:{name}"],
                               stdout=output, check=True)
        apply(normal, "normal.patch")
        selected = temporary / "selected"
        shutil.copytree(normal / "core/std", selected / "core/std")
        apply(selected, "four-credit.patch")
        (temporary / "revisions.json").write_text(json.dumps(revisions, indent=2) + "\n")
        temporary.rename(target)
    return target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, required=True)
    args = parser.parse_args()
    print(stage(args.repo.resolve(), args.cache.resolve()))


if __name__ == "__main__":
    main()
