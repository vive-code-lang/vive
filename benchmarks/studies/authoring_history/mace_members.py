"""Reopen the public QuickTime MACE products and measure their codec members."""
import argparse
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
MACE = HERE.parent / "ffmpeg/mace"
ORIGINAL = json.loads((HERE / "sources/mace-products/sizes.json").read_text())
FIXTURE = json.loads((MACE / "study.json").read_text())["fixtures"][0]


def combined(args):
    product = args.combined or args.work / "combined"
    if (product / "vive/ffprobe").is_file():
        return product
    spec = importlib.util.spec_from_file_location("mace_source", MACE / "prepare.py")
    build = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(build)
    source = args.work / "sources" / ("combined-media-" + ORIGINAL["source"][:9])
    build.source(args.repo, ORIGINAL["source"], ["ports/ffmpeg", "core/std", "core/runtime"], source)
    archive = args.release_archive or args.work / "ffmpeg-8.1.1.tar.xz"
    build.download("https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz", archive)
    product.mkdir(parents=True, exist_ok=True)
    for arm in ("stock", "vive"):
        target = product / ("src-" + arm)
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=product) as tmp:
                with tarfile.open(archive) as source_archive:
                    source_archive.extractall(tmp, filter="data")
                shutil.move(Path(tmp) / "ffmpeg-8.1.1", target)
    core = build.core(args, "historical")
    operator = source / "ports/ffmpeg/upstream/media_build.py"
    subprocess.run([sys.executable, operator, "--profile", "checked", "--mode", "both",
                    "--archive", archive, "--out", product, "--cc", args.cc,
                    "--native-c", core / ".lake/build/bin/nativeC", "--jobs", str(args.jobs),
                    "--vive-revision", ORIGINAL["source"], "--report", product / "build.json"],
                   env={**os.environ, "VIVE_STDLIB": str(source / "core/std")},
                   stdout=sys.stderr, check=True)
    return product


def registry(exe):
    groups = {}
    for kind in ORIGINAL["combined_registry"]:
        output = subprocess.check_output([exe, "-hide_banner", "-" + kind], text=True)
        if kind == "bsfs":
            groups[kind] = sorted(output.split("Bitstream filters:\n", 1)[1].split())
        else:
            rows = output.split("--\n", 1)[1].splitlines()
            groups[kind] = sorted(line.split()[1] for line in rows if line.strip())
    return groups


def measure(args, products, origin):
    pcm = None
    rows = []
    samples = args.samples or (args.retained_tree or args.work) / "samples"
    movie = samples / "qt-surge-suite" / FIXTURE["file"]
    with tempfile.TemporaryDirectory(prefix="vive-mace-member-") as tmp:
        for sdk, directory in products.items():
            previous = None
            for arm in ("stock", "vive"):
                base = directory / arm
                if args.retained_tree:
                    member = base / "mace.o"
                else:
                    member = Path(tmp) / (sdk + "-" + arm + ".o")
                    lib = base / "libavcodec/libavcodec.a"
                    member.write_bytes(subprocess.check_output(["ar", "p", lib, "mace.o"]))
                names = subprocess.check_output(["nm", "--defined-only", member], text=True).splitlines()
                if not {"ff_mace3_decoder", "ff_mace6_decoder"} <= {line.split()[-1] for line in names}:
                    raise ValueError(f"{sdk}/{arm} lacks the two registered MACE decoders")
                undefined = subprocess.check_output(["nm", "-u", member], text=True).splitlines()
                imports = sorted(line.split()[-1] for line in undefined if "vive_mace_" in line)
                expected = ORIGINAL["profiles"][sdk][arm]
                if imports != sorted(expected["mace_imports"]):
                    raise ValueError(f"{sdk}/{arm} has different checked-provider imports")
                ffmpeg, ffprobe = base / "ffmpeg", base / "ffprobe"
                components = registry(ffmpeg)
                if registry(ffprobe) != components or (previous is not None and previous != components):
                    raise ValueError(f"{sdk}/{arm} has a different component registry")
                previous = components
                counts = {name: len(entries) for name, entries in components.items()}
                if sdk == "combined" and counts != ORIGINAL["combined_registry"]:
                    raise ValueError(f"combined profile has different component counts: {counts}")
                output = subprocess.check_output([ffmpeg, "-nostdin", "-v", "error", "-i", movie,
                                                  "-map", "0:a:0", "-f", "s16le", "-"])
                if pcm is None:
                    pcm = output
                if not output or output != pcm:
                    raise ValueError(f"{sdk}/{arm} has different complete PCM")
                rows.append({"profile": sdk, "arm": arm, "mace_archive_member_bytes": member.stat().st_size,
                             "ffmpeg_bytes": ffmpeg.stat().st_size, "ffprobe_bytes": ffprobe.stat().st_size,
                             "registered_counts": counts, "mace_imports": imports, "pcm_bytes": len(output),
                             "original": expected})
    return {"source": ORIGINAL["source"], "issuer": ORIGINAL["issuer"], "origin": origin,
            "fixture": FIXTURE["file"], "rows": rows}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work", type=Path, default=REPO / ".research-cache/benchmarks/mace")
    p.add_argument("--repo", type=Path, default=REPO)
    p.add_argument("--combined", type=Path, help="prepared original checked media build")
    p.add_argument("--retained-tree", type=Path, help="retained recovery directory containing apps/ and samples/")
    p.add_argument("--samples", type=Path)
    p.add_argument("--release-archive", type=Path)
    p.add_argument("--git-archive", type=Path)
    p.add_argument("--historical-core", type=Path)
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--lake", default="lake")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if args.retained_tree:
        products = {sdk: args.retained_tree / "apps" / sdk for sdk in ORIGINAL["profiles"]}
        origin = "supplied FFmpeg ELF programs and separately retained codec members"
    else:
        args.work.mkdir(parents=True, exist_ok=True)
        if not (args.work / "products/git/vive/ffprobe").is_file():
            cmd = [sys.executable, MACE / "prepare.py", "--study", "history", "--work", args.work,
                   "--repo", args.repo, "--cc", args.cc, "--lake", args.lake, "--jobs", str(args.jobs)]
            for option in ("samples", "git_archive", "release_archive", "historical_core"):
                if value := getattr(args, option):
                    cmd.extend(["--" + option.replace("_", "-"), value])
            subprocess.run(cmd, check=True, stdout=sys.stderr)
        products = {sdk: args.work / "products" / sdk for sdk in ("official", "git")}
        with (args.work / "mace-combined.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            products["combined"] = combined(args)
        origin = "source-built official, Git and combined FFmpeg programs and libavcodec.a members"
    result = json.dumps(measure(args, products, origin), indent=2) + "\n"
    if args.out:
        args.out.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
