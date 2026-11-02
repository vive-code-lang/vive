"""Stage the five original application trees, both nativeC issuers and the full media SDK."""
import argparse
import ast
from functools import lru_cache
import json
from pathlib import Path
import posixpath
import re
import subprocess
import tempfile

REVIEW = "6595b274281b30b1040286e5544fcbbff9714bdb"
CORE = "07ba3363cd5da14675a82a273c0977d19c17fa09"
CALLBACK_CORE = "4f0088599786dac617866c53603416c915ac46da"
CALLBACKS = "3a706b671ac88f1f662216808af63671bb4c86a1"
IMAGE2 = "ebfb94e4ede324d0a9fa570ef467f38efadcd393"
UPSTREAM = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
ROLES = {"before-flip": "58450412c838a3e33d4b22b0227e13429923bbc1",
         "hflip": "9e5bd7eff6890479ecba83b62c3e1c100e28e1a7",
         "video-parent": "3c591e1cf2491e70331ba884e8ab30452a9e63e4",
         "two-stream": "b9d23b1eea1487a30895d9713829ff247cdb302d",
         "duration": "00f9b0215ad8bffc90def27bb54fe9c3012fb82f"}
AV = "ports/ffmpeg/results/recode/av"
RELEASE = AV + "/00f9b02/linux/admission/release-review.json"
LIBRARIES = "ports/ffmpeg/results/recode/parallel/c2be66d/linux/library-comparison.json"
PROVENANCE = AV + "/b9d23b1/linux/admission/release-provenance.json"
REPO = Path(__file__).resolve().parents[6]


@lru_cache(maxsize=None)
def data(repo, revision, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{revision}:{path}"])


def tree(repo, revision):
    return set(subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", "--name-only", revision,
                                        "core", "ports/ffmpeg", "LICENSE", "NOTICE"], text=True).splitlines())


def extract(repo, revision, paths, destination):
    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryFile() as package:
        subprocess.run(["git", "-C", repo, "archive", revision, *sorted(paths)], stdout=package, check=True)
        package.seek(0)
        subprocess.run(["tar", "-x", "-C", destination], stdin=package, check=True)


def issuer(repo, revision, destination):
    available = tree(repo, revision)
    paths = {"core/lakefile.toml", "core/lake-manifest.json", "core/lean-toolchain", "core/std/structural_keys.vive"}
    pending = ["core/NativeMain.lean"]
    while pending:
        name = pending.pop()
        if name in paths:
            continue
        paths.add(name)
        text = data(repo, revision, name).decode()
        imports = re.findall(r"^import\s+([\w.]+)", text, re.M)
        pending += [candidate for module in imports if (candidate := "core/" + module.replace(".", "/") + ".lean") in available]
    extract(repo, revision, paths | (available & {"LICENSE", "NOTICE"}), destination)
    return sorted(paths)


def vive_sources(repo, revision, paths):
    pending = [path for path in paths if path.endswith(".vive")]
    result = set()
    while pending:
        path = pending.pop()
        if path in result:
            continue
        result.add(path)
        for dependency in re.findall(r"^import\s+(\S+\.vive)\s*$", data(repo, revision, path).decode(), re.M):
            pending.append(posixpath.normpath(posixpath.join(posixpath.dirname(path), dependency)))
    return result


def include_headers(repo, revision, paths, available):
    pending = [p for p in paths if p.endswith((".c", ".h"))]
    while pending:
        path = pending.pop()
        for name in re.findall(r'^\s*#\s*include\s+"([^"]+)"', data(repo, revision, path).decode(), re.M):
            for parent in (Path(path).parent, Path("ports/ffmpeg"), Path("core/runtime")):
                candidate = posixpath.normpath(str(parent / name))
                if candidate in available and candidate not in paths:
                    paths.add(candidate)
                    pending.append(candidate)


def application(repo, revision, recorded, destination):
    available = tree(repo, revision)
    recorded = {name for name in recorded if not name.endswith(".py") or name == "ports/ffmpeg/build.py"}
    paths = (recorded | {"ports/ffmpeg/avclient.py", "LICENSE", "NOTICE"}) & available
    paths |= python_sources(repo, revision, [p for p in paths if p.endswith(".py")])
    paths |= {p for p in available if p.startswith("core/runtime/") and p.endswith(".h")}
    include_headers(repo, revision, paths, available)
    paths |= vive_sources(repo, revision, paths)
    extract(repo, revision, paths, destination)
    return sorted(paths)


def python_sources(repo, revision, initial):
    root = Path("ports/ffmpeg")
    available = tree(repo, revision)
    pending = list(initial)
    selected = set()
    while pending:
        path = pending.pop()
        if path in selected:
            continue
        selected.add(path)
        syntax = ast.parse(data(repo, revision, path))
        parents = [parent for parent in Path(path).parents if parent == root or root in parent.parents]
        for call in ast.walk(syntax):
            if isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute) and call.func.attr == "insert":
                for part in ast.walk(call):
                    if (isinstance(part, ast.BinOp) and isinstance(part.op, ast.Div) and isinstance(part.left, ast.Name)
                            and part.left.id == "PORT" and isinstance(part.right, ast.Constant) and isinstance(part.right.value, str)):
                        parents.append(root / part.right.value)
        for node in ast.walk(syntax):
            if isinstance(node, ast.Import):
                modules = [a.name for a in node.names]
            elif isinstance(node, ast.ImportFrom) and node.module:
                modules = [node.module, *(node.module + "." + a.name for a in node.names)]
            else:
                continue
            for module in modules:
                relative = module.replace(".", "/") + ".py"
                pending += [str(parent / relative) for parent in parents if str(parent / relative) in available]
    return selected


def stage_media(repo, cache):
    source = cache / "sources"
    libraries = json.loads(data(repo, REVIEW, LIBRARIES))
    callback_issuer = issuer(repo, CALLBACK_CORE, source / "callback-issuer")
    checked = {row["path"] for key in ("compared_modules_and_patches", "compared_support_inputs") for row in libraries[key]}
    checked.update(("ports/ffmpeg/reference.py", "ports/ffmpeg/upstream/build.py", "core/std/md5.vive",
                    "ports/ffmpeg/main.c", "ports/ffmpeg/flac_output.c", "ports/ffmpeg/wav_stream.c"))
    checked |= vive_sources(repo, CALLBACKS, checked)
    checked |= python_sources(repo, CALLBACKS, [p for p in checked if p.endswith(".py")])
    available = tree(repo, CALLBACKS)
    checked |= {p for p in available if p.startswith("core/runtime/") and p.endswith(".h")}
    checked |= available & {"LICENSE", "NOTICE"}
    include_headers(repo, CALLBACKS, checked, available)
    extract(repo, CALLBACKS, checked, source / "callbacks")
    fixes = {"ports/ffmpeg/upstream/media_build.py", "ports/ffmpeg/upstream/img2dec-local-close.patch"}
    extract(repo, IMAGE2, fixes, source / "callbacks")
    (source / "historical-config.json").write_bytes(data(repo, REVIEW, PROVENANCE))
    return {"compiler_sources": {"callback-issuer": callback_issuer}, "callback_sources": sorted(checked),
            "fix_sources": sorted(fixes)}


def stage(repo, cache):
    source = cache / "sources"
    release = json.loads(data(repo, REVIEW, RELEASE))
    media = stage_media(repo, cache)
    issued = {"app-issuer": issuer(repo, CORE, source / "app-issuer"), **media["compiler_sources"]}
    apps = {name: application(repo, pin, set(release["source_files_equal_to_git"]), source / name)
            for name, pin in ROLES.items()}
    grader = python_sources(repo, ROLES["duration"], ["ports/ffmpeg/recode/" + name for name in
                           ("parallel_check.py", "hflip_check.py", "av/check.py", "av/duration.py")])
    extract(repo, ROLES["duration"], grader, source / "grader")
    provenance = {"grader_sources": sorted(grader), "review": REVIEW, "application_issuer": CORE, "callback_issuer": CALLBACK_CORE,
                  "callback_source": CALLBACKS, "image2_fix": IMAGE2, "ffmpeg": UPSTREAM,
                  "revisions": ROLES, **media, "compiler_sources": issued, "application_sources": apps}
    (source / "original-table.md").write_bytes(data(repo, REVIEW, "ports/ffmpeg/recode/av/README.md"))
    (source / "sources.json").write_text(json.dumps(provenance, indent=2) + "\n")
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, required=True)
    args = parser.parse_args()
    print(stage(args.repo.resolve(), args.cache.resolve()))


if __name__ == "__main__":
    main()
