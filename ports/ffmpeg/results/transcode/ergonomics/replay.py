"""Replay the 73f8847 media forwarding A/B using separate source trees and real FFmpeg clients."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
from io import BytesIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile

import tiktoken

SOURCE = "73f88470bd5d2c50b5ba9bceca22060922732b5d"
CHECKS = "b8bb7a2b7137409ec3eb619f341c12693254105a"
COMPILER = "a1b0682235cc38ab818062cecc247e7ddc0b7e1c"
HERE = Path(__file__).resolve().parent
SECTIONS = ("fixtures", "successes", "rejections", "injected_refusals")


def run(cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)


def interface_probe(repo, directory):
    revision = "92adcb674d2d3e2ded49af897c6c1d0cfd3dc5c3"
    path = "ports/ffmpeg/results/transcode/ergonomics/Interfaces.lean"
    probe = directory / "Interfaces.lean"
    probe.write_bytes(subprocess.check_output(["git", "show", f"{revision}:{path}"], cwd=repo))
    return probe


def source_tree(repo, work, label, control):
    tree = work / label / "tree"
    tree.mkdir(parents=True)  # A fresh work directory avoids reusing generated outputs.
    archive = subprocess.check_output(["git", "archive", SOURCE, "core", "ports/ffmpeg"], cwd=repo)
    with tarfile.open(fileobj=BytesIO(archive)) as tar:
        tar.extractall(tree, filter="data")
    media = tree / "ports/ffmpeg/transcode"
    for script in ("check.py", "custody_check.py"):
        (media / script).write_bytes(subprocess.check_output(["git", "show", f"{CHECKS}:ports/ffmpeg/transcode/{script}"], cwd=repo))
    if label == "candidate":
        delta = HERE / "research" / (control + ".patch") if control else HERE / "media-forwarding.patch"
        run(["patch", "-s", "-p1", "-i", delta], cwd=tree)
        source = media / "media.vive"
        shutil.copyfile(source, work / label / "authored-media.vive")
        if control and control.startswith("proposed-"):
            spec = importlib.util.spec_from_file_location("research_lower", HERE / "research/lower.py")
            lowering = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(lowering)
            source.write_text(lowering.lower(source.read_text()))
    return tree


def source_counts(path):
    data = path.read_bytes()
    return dict(bytes=len(data), **{enc: len(tiktoken.get_encoding(enc).encode(data.decode(), disallowed_special=()))
                                    for enc in ("o200k_base", "cl100k_base")})


def main(args):
    work = args.work.resolve()
    trees = {label: source_tree(args.repo, work, label, args.control) for label in ("baseline", "candidate")}
    probe = interface_probe(args.repo, work) if args.lean else None
    driver = lambda tree: tree / "ports/ffmpeg/transcode/driver.vive"
    module = lambda tree: driver(tree).with_name("media.vive")
    results = {}
    for label, tree in trees.items():
        out = work / label
        cmd = [args.native_c, "export", driver(tree), "transcode", "vive_transcode"]
        denied = subprocess.run(cmd, capture_output=True)
        assert denied.returncode and not denied.stdout and b"requires host trust" in denied.stderr
        code = subprocess.check_output([*cmd, "--trust-foreign-module", module(tree)])
        (out / "driver.c").write_bytes(code)
        assert sum(line.startswith(b"extern bool vt_") for line in code.splitlines()) == 19
        run([os.sys.executable, "-B", module(tree).with_name("custody_check.py"), "--compiler", args.checker,
             "--report", out / "custody.json"])
        authored = out / "authored-media.vive" if label == "candidate" else module(tree)
        results[label] = {"media": source_counts(authored), "checked_media": source_counts(module(tree)), "loop": source_counts(driver(tree)),
                          "generated_c_bytes": len(code)}
        if args.lean:
            env = dict(os.environ, LEAN_PATH=str(args.native_c.parent.parent / "lib/lean"))
            (out / "public-interface.txt").write_bytes(subprocess.check_output(
                [args.lean, "--run", probe, driver(tree)], env=env))
    code = (work / "baseline/driver.c").read_bytes()
    c_identical = code == (work / "candidate/driver.c").read_bytes()
    same_expansion = args.control in (None, "error-forwarding-only", "proposed-acquire-consume")
    assert c_identical == same_expansion
    if args.lean:
        assert (work / "baseline/public-interface.txt").read_bytes() == (work / "candidate/public-interface.txt").read_bytes()

    # A common input pathname keeps source-location instrumentation comparable in the object files.
    scratch = work / "transcode.c"
    object_identity = {}
    for mode, extra in (("normal", []), ("sanitized", ["-fsanitize=address,undefined",
                                                       "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"])):
        objects = []
        for label, tree in trees.items():
            scratch.write_bytes((work / label / "driver.c").read_bytes())
            obj = work / label / (mode + ".o")
            run([args.cc, "-std=c11", "-O3", "-fPIC", "-I", trees["baseline"] / "core/runtime",
                 *extra, "-c", scratch, "-o", obj])
            objects.append(obj.read_bytes())
        object_identity[mode] = objects[0] == objects[1]
        assert object_identity[mode] == (mode == "normal" or same_expansion)

    def build(job):
        label, mode = job
        tree = trees[label]
        out = work / label / mode
        cmd = [os.sys.executable, "-B", tree / "ports/ffmpeg/build.py", "--native-c", args.native_c,
               "--cc", args.cc, "--ffmpeg-build", args.hybrid_build, "--out", out]
        if "sanitized" in mode:
            cmd += ["--sanitize"]
        if "diagnostic" in mode:
            cmd += ["--transcode-test-hooks"]
        with (work / label / (mode + "-build.log")).open("w") as log:
            run(cmd, stdout=log, stderr=subprocess.STDOUT)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(build, [(label, mode) for label in trees for mode in
                              ("public", "diagnostic", "sanitized-public", "sanitized-diagnostic")]))
    for san in (False, True):
        prefix = "sanitized-" if san else ""
        reports = []
        for label, tree in trees.items():
            out = work / label
            path = out / (prefix + "qa.json")
            run([os.sys.executable, "-B", tree / "ports/ffmpeg/transcode/check.py",
                 "--stock-build", args.stock_build, "--ffmpeg-build", args.hybrid_build,
                 "--public", out / (prefix + "public") / "vive-ffmpeg",
                 "--diagnostic", out / (prefix + "diagnostic") / "vive-ffmpeg", "--report", path,
                 "--source-revision", SOURCE + (" + " + (args.control or "media-forwarding") + ".patch" if label == "candidate" else ""),
                 *(["--sanitize"] if san else [])])
            reports.append(json.loads(path.read_text()))
        assert all(reports[0][k] == reports[1][k] for k in SECTIONS)
        results[prefix + "raw_qa_equal"] = True
    results.update(source_revision=SOURCE, compiler_revision=COMPILER, qualification_revision=CHECKS, control=args.control,
                   generated_c_identical=c_identical, ordinary_object_identical=object_identity["normal"],
                   sanitizer_object_identical=object_identity["sanitized"])
    (work / "comparison.json").write_text(json.dumps(results, indent=2) + "\n")
    print(work / "comparison.json")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=Path.cwd())
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--native-c", type=Path)
    p.add_argument("--checker", type=Path)
    p.add_argument("--lean", type=Path, help="optionally compare the parsed public resource/procedure contracts")
    p.add_argument("--stock-build", type=Path)
    p.add_argument("--hybrid-build", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--control", choices=sorted(f.stem for f in (HERE / "research").glob("*.patch")),
                   help="replay a named research patch in place of the adoption")
    p.add_argument("--jobs", type=int, default=2)
    a = p.parse_args()
    a.repo = a.repo.resolve()
    cache = a.repo / ".research-cache/ffmpeg"
    a.native_c = (a.native_c or cache / "releases" / COMPILER / "core/.lake/build/bin/nativeC").resolve()
    a.checker = (a.checker or a.native_c.with_name("vive")).resolve()
    a.stock_build = (a.stock_build or cache / "vive-media-twelve-builtin/stock").resolve()
    a.hybrid_build = (a.hybrid_build or cache / "vive-media-twelve-builtin/vive").resolve()
    main(a)
