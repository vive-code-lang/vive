"""Restore the original two Git commits and their selected public inputs."""
from contextlib import contextmanager
import fcntl
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


@contextmanager
def locked(cache, name):
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / (name + ".lock")).open("a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield


def git(directory, *args, data=None):
    return subprocess.check_output(["git", "-C", directory, *args], input=data)


def stage(repo, cache):
    spec = json.loads((HERE / "sources.json").read_text())
    target = cache / "source"
    with locked(cache, "stage"):
        if (target / "source-stage.json").is_file():
            return target
        with tempfile.TemporaryDirectory(dir=cache) as temporary:
            tree = Path(temporary) / "tree"
            subprocess.run(["git", "init", "-q", tree], check=True)
            common = Path(git(repo, "rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip())
            (tree / ".git/objects/info/alternates").write_text(str(common / "objects") + "\n")
            base = spec["public_base"]
            git(tree, "read-tree", base)
            paths = spec["paths"]
            objects = "\n".join(base + ":" + path for path in paths) + "\n"
            data = git(repo, "cat-file", "--batch", data=objects.encode())
            offset = 0
            for path in paths:
                end = data.index(b"\n", offset)
                _, kind, size = data[offset:end].split()
                if kind != b"blob":
                    raise ValueError("Missing public Git input " + path)
                offset = end + 1
                dest = tree / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data[offset:offset + int(size)])
                offset += int(size) + 1
            for original in spec["changes"]:
                patch = (HERE / original["patch"]).read_bytes()
                git(tree, "apply", "--cached", "--whitespace=nowarn", data=patch)
                git(tree, "apply", "--whitespace=nowarn", data=patch)
                tree_id = git(tree, "write-tree", "--missing-ok").decode().strip()
                author = "Mogball <15016832+Mogball@users.noreply.github.com> {} {}".format(
                    original["epoch"], original["offset"])
                commit = "tree {}\nparent {}\nauthor {}\ncommitter {}\n\n{}\n".format(
                    tree_id, original["parent"], author, author, original["subject"])
                revision = git(tree, "hash-object", "-w", "-t", "commit", "--stdin",
                               data=commit.encode()).decode().strip()
                if (tree_id, revision) != (original["tree"], original["commit"]):
                    raise ValueError("Original Git revision differs: " + revision)
                git(tree, "update-ref", "HEAD", revision)
            (tree / "source-stage.json").write_text(json.dumps({
                "public_base": base, "source": revision, "tree": tree_id,
                "inputs": len(paths), "issuer_inputs": len(spec["issuer"]["identical_inputs"]),
            }, indent=2) + "\n")
            tree.rename(target)
    return target
