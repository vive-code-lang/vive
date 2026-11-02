"""Build registered SCC SDKs from the FFmpeg release and the matching Git commit."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "ports/ffmpeg"))
from scc import build as registered

FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
PORT = "79a79d79d9d1b58a3ae5dfbf9366500594d8071d"
PORT_FILES = ("ports/ffmpeg/scc", "ports/ffmpeg/avutil/decimal.vive",
              "ports/ffmpeg/avutil/scanf_integer.vive", "core/std")
OPTIONS = ("--disable-everything --disable-autodetect --disable-doc --disable-debug --disable-ffplay "
           "--enable-ffmpeg --enable-ffprobe --enable-protocol=file,pipe --enable-demuxer=scc,ass "
           "--enable-muxer=scc,ass,rcwt --enable-decoder=ccaption,ass --enable-encoder=ass --enable-version3").split()
UNITS = {"read": "sccdec", "write": "sccenc"}


def output(argv, cwd=None):
    return subprocess.check_output([str(arg) for arg in argv], cwd=cwd, text=True).strip()


def port_snapshot(cache):
    root = cache / "port"
    if not root.exists():
        root.mkdir()
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["git", "-C", ROOT, "archive", PORT, *PORT_FILES], stdout=archive, check=True)
            archive.seek(0)
            subprocess.run(["tar", "-x", "-C", root], stdin=archive, check=True)
    return root


def export_library(issuer, source, out, cc):
    _, revision, core = issuer
    native = Path(core).resolve() / ".lake/build/bin/nativeC"
    out.mkdir(parents=True, exist_ok=True)
    probe = source / "ports/ffmpeg/avutil/decimal.vive"
    proc = next(line.split()[1] for line in probe.read_text().splitlines() if line.startswith("proc "))
    result = subprocess.run([native, "export", probe, proc, "vive_scc_source_probe"],
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    removed = []
    if result.returncode:
        if "got 'storage'" not in result.stderr:
            raise RuntimeError(result.stderr)
        # The unified frontend provides storage directly. Preserve every historical procedure body.
        view = out / "source"
        shutil.copytree(source, view, dirs_exist_ok=True)
        pending = [view / "ports/ffmpeg/scc" / name for name in ("input.vive", "reader.vive", "writer.vive")]
        seen = set()
        while pending:
            module = pending.pop().resolve()
            if module in seen:
                continue
            seen.add(module)
            text = module.read_text()
            pending.extend(module.parent / line.removeprefix("import ") for line in text.splitlines()
                           if line.startswith("import ") and line.endswith(".vive"))
            if "import storage\n" in text:
                module.write_text(text.replace("import storage\n", ""))
                removed.append(str(module.relative_to(view)))
        source = view
    library = registered.library(out, native, cc, Path(core).resolve() / "runtime",
                                 source=source / "ports/ffmpeg/scc")
    return {"revision": revision, "library": str(library), "implicit_storage_source_files": sorted(removed)}


def patched_source(origin, src, cache, port):
    tree = cache / "sources" / origin
    if tree.exists():
        return tree
    tree.parent.mkdir(exist_ok=True)
    if origin == "git":
        subprocess.run(["git", "-C", src, "worktree", "add", "--quiet", "--detach", tree, FFMPEG], check=True)
    else:
        shutil.copytree(src, tree, symlinks=True)
    for patch in (port / "ports/ffmpeg/scc/ffmpeg.patch", ROOT / "ports/ffmpeg/upstream/subtitle-decoder-header.patch"):
        subprocess.run(["git", "apply", "--whitespace=nowarn", patch], cwd=tree,
                       env={**os.environ, "GIT_CEILING_DIRECTORIES": str(tree.parent)}, check=True)
    return tree


def build_sdk(job, jobs, cc):
    src, build, exports = job
    build.mkdir(parents=True, exist_ok=True)
    if (build / "ffprobe").exists() and (build / "ffmpeg").exists():
        return
    extra = [] if exports is None else ["--enable-libvive-scc", f"--extra-cflags=-I{exports}",
                                        f"--extra-ldflags=-L{exports}"]
    with (build / "build.log").open("w") as log:
        for argv in ([src / "configure", f"--cc={cc}", *OPTIONS, *extra],
                     ["make", "-s", f"-j{jobs}", "ffmpeg", "ffprobe"]):
            if subprocess.run(argv, cwd=build, stdout=log, stderr=subprocess.STDOUT).returncode:
                raise RuntimeError(f"FFmpeg SDK build failed; inspect {build / 'build.log'}")


def link_client(build, target, original_unit=None):
    source = (build / "src").resolve()
    rows = output(["make", "-snW", "libavformat/libavformat.a", "V=1", "ffprobe_g"], build).splitlines()
    driver, = (shlex.split(row) for row in rows if " -o ffprobe_g " in row and " -lavformat" in row)
    target.parent.mkdir(parents=True, exist_ok=True)
    argv = [*driver[:driver.index("-o")], f"-I{source}", f"-I{build}", HERE / "lifetime.c", "-o", target]
    if original_unit:
        argv.append(original_unit)
    subprocess.run([*argv, *driver[driver.index("-lavdevice"):]], cwd=build, check=True)
    return str(target)


def sdk_clients(builds, dest):
    arms, imports = {}, {}
    for name, build in builds.items():
        units = {job: build / "libavformat" / (unit + ".o") for job, unit in UNITS.items()}
        references = {job: sorted(line.split()[-1] for line in output(["nm", "-u", unit]).splitlines()
                                  if line.split()[-1].startswith("vive_scc_")) for job, unit in units.items()}
        checked = name not in ("stock", "stock-repeat")
        expected = {job: sorted("vive_" + sym for sym in registered.CALLERS["libavformat/" + unit]) if checked else []
                    for job, unit in UNITS.items()}
        if references != expected:
            raise ValueError(f"{name} SCC registration {references} differs from {expected}")
        imports[name] = references
        path = link_client(build, dest / name / "lifetime")
        arms[name] = dict.fromkeys(UNITS, path)
        if checked:
            arms["native-unit-" + name] = {
                job: link_client(build, dest / ("native-unit-" + name) / job,
                                 builds["stock"] / "libavformat" / (unit + ".o"))
                for job, unit in UNITS.items()}
    return arms, imports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True, help="VIVE_FFMPEG_CACHE directory")
    parser.add_argument("--release-source", type=Path, required=True, help="extracted ffmpeg-8.1.1.tar.xz")
    parser.add_argument("--git-source", type=Path, required=True, help="checkout of the FFmpeg n8.1.1 tag")
    parser.add_argument("--sample", type=Path, required=True, help="upstream FATE sub/witch.scc")
    parser.add_argument("--issuer", nargs=3, action="append", required=True, metavar=("NAME", "REVISION", "CORE"),
                        help="checked Core issuer, e.g. before, after, or historical")
    parser.add_argument("--port-root", type=Path, help="pre-extracted SCC source at the retained Vive revision")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--prepare-only", action="store_true", help="stop after SDK builds, before linking clients")
    args = parser.parse_args()
    cache = args.cache.resolve() / "scc-lifetime"
    cache.mkdir(parents=True, exist_ok=True)
    source = args.port_root.resolve() if args.port_root else port_snapshot(cache)
    roots = {"official": args.release_source.resolve(), "git": args.git_source.resolve()}
    if (roots["official"] / "RELEASE").read_text().strip() != "8.1.1" or output(["git", "-C", roots["git"], "rev-parse", "HEAD"]) != FFMPEG:
        raise ValueError("expected the published FFmpeg 8.1.1 archive and the matching n8.1.1 Git checkout")
    compilers = {issuer[0]: export_library(issuer, source, cache / "exports" / issuer[1], args.cc)
                 for issuer in args.issuer}
    sdks, jobs = {}, []
    for origin, src in roots.items():
        selected = patched_source(origin, src, cache, source)
        builds = {}
        for name in ("stock", "stock-repeat", *compilers):
            compiler = compilers.get(name)
            build = cache / "build" / origin / (f"{name}-{compiler['revision'][:12]}" if compiler else name)
            builds[name] = build
            jobs.append((selected if compiler else src, build, Path(compiler["library"]).parent if compiler else None))
        sdks[origin] = builds
    workers = min(len(jobs), max(1, args.jobs // 2))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(lambda job: build_sdk(job, max(1, args.jobs // workers), args.cc), jobs))
    if args.prepare_only:
        return
    sample = args.sample.resolve(strict=True)
    report = {"ffmpeg_revision": FFMPEG, "port_revision": PORT, "sample": str(sample), "compilers": compilers,
              "options": OPTIONS, "sdks": {}, "builds": {}, "imports": {}, "origins": {}}
    for origin, builds in sdks.items():
        report["sdks"][origin], report["imports"][origin] = sdk_clients(builds, cache / "clients" / origin)
        report["builds"][origin] = {name: str(build) for name, build in builds.items()}
        report["origins"][origin] = {"source": str(roots[origin]), "ffprobe": str(builds["stock"] / "ffprobe"),
                                     "ffmpeg": str(builds["stock"] / "ffmpeg"),
                                     "version": output([builds["stock"] / "ffprobe", "-version"]).splitlines()[0]}
    (cache / "build.json").write_text(json.dumps(report, indent=2) + "\n")
    print(cache / "build.json")


if __name__ == "__main__":
    main()
