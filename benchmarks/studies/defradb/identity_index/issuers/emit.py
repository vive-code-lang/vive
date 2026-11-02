"""Stage and build the historical Core issuers, then re-emit their native providers."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[4]))
from benchmarks.source_patches import apply_patch, source_cache
PUBLIC = "57226074dfa62f2e4939db2f5d5390127c83d2c6"
SOURCES = {
    "0839": ("0839b9e46711bdc8f53a4bda8e4ebcfc3cce2b74", ()),
    "8d72": ("8d72c9b1658e93fd65fd6f6dc99a36518b500380", ()),
    "49f2": ("49f2cb83a63e67119260d2809f1989b4fa24b9ed", ()),
    "333a": (PUBLIC, ("333a",)),
    "0415": (PUBLIC, ("333a", "0415")),
    "9dba": (PUBLIC, ("333a", "0415", "9dba")),
}
IDENTITY = {
    "8d72": (("docid_v5/uuid.vive", "docid_v5", "vive_docid_v5", "uuid-8d72.c"),),
    "49f2": (("docid_v5/uuid.vive", "docid_v5", "vive_docid_v5", "uuid-49f2.c"),),
    "333a": (("docid_v5/uuid.vive", "docid_v5", "vive_docid_v5", "uuid-333a.c"),
             ("cid_text/encode.vive", "encode", "vive_cid_text", "text-registered.c")),
    "0415": (("cid_text/encode.vive", "encode", "vive_cid_text", "text-forwarded.c"),),
    "9dba": (("cid_text/encode.vive", "encode", "vive_cid_text", "text-periodic.c"),),
}
RANK = {"703": ("rank_step", "rank_finish"), "0839": ("rank_select",),
        "6236": ("rank_select",), "cc86": ("rank_select", "rank_equal"), "bb92": ("rank_select", "rank_equal")}


def recovered_work(work):
    probes = [(work / "issuers" / name, HERE / (patch + ".patch"))
              for name, (_, patches) in SOURCES.items() for patch in patches]
    probes.append((work / "public/rank/cc86", HERE.parent / "source/selector/cc86/rank-source.patch"))
    return source_cache(work, "identity-index", probes)


def stage(repo, work):
    paths = ("core/Vive", "core/NativeMain.lean", "core/lakefile.toml", "core/lake-manifest.json",
             "core/lean-toolchain", "core/std", "LICENSE", "NOTICE")
    for name, (public, patches) in SOURCES.items():
        dest = work / "issuers" / name
        if (dest / "staged").is_file():
            continue
        dest.mkdir(parents=True, exist_ok=True)
        with subprocess.Popen(["git", "-C", repo, "archive", public, *paths], stdout=subprocess.PIPE) as archive:
            subprocess.run(["tar", "-xf", "-", "-C", dest], stdin=archive.stdout, check=True)
            archive.stdout.read()
            if archive.wait():
                raise RuntimeError(f"Could not stage public issuer {public}")
        for patch in patches:
            apply_patch(dest, HERE / (patch + ".patch"), "--whitespace=nowarn")
        (dest / "staged").write_text(public + "\n")


def build(work, lake, name):
    core = work / "issuers" / name / "core"
    exe = core / ".lake/build/bin/nativeC"
    if not exe.is_file():
        subprocess.run([lake, "build", "nativeC"], cwd=core, check=True)
    return exe


def emit(exe, std, source, procedure, symbol, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("wb") as stream:
        subprocess.run([exe, "export", source, procedure, symbol], stdout=stream,
                       env=dict(os.environ, VIVE_STDLIB=str(std)), check=True)


def generate(work, lake, names):
    inputs = work / "public"
    emitted = work / "emitted"
    for name in names:
        exe = build(work, lake, name)
        std = work / "issuers" / name / "core/std"
        if name == "0839":
            for arm, roots in RANK.items():
                source = (inputs / "rank/cc86/ports/defradb/index_ranker/rank.vive" if arm in ("cc86", "bb92")
                          else inputs / "rank" / arm / "rank.vive")
                for root in roots:
                    symbol = "vive_" + root
                    emit(exe, std, source, root, symbol, emitted / "selector" / arm / (symbol + ".c"))
        else:
            for source, proc, symbol, filename in IDENTITY[name]:
                emit(exe, std, inputs / source, proc, symbol, emitted / "identity" / filename)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("step", choices=("stage", "emit"))
    p.add_argument("--repo", type=Path, default=HERE.parents[4])
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--lake", default="lake")
    p.add_argument("--issuer", action="append", choices=SOURCES)
    a = p.parse_args()
    a.work = recovered_work(a.work.resolve())
    if a.step == "stage":
        stage(a.repo, a.work.resolve())
    else:
        generate(a.work.resolve(), a.lake, a.issuer or SOURCES)
