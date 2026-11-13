"""Link a normal Surface worker into FFmpeg's registered ICO demuxer and compare complete packets."""
import argparse
import json
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from media import container, histories

ROOT = HERE.parents[3]
CORE = ROOT / "core"


def run(argv, **kwargs):
    return subprocess.run(argv, check=True, **kwargs)


def link(options, build, obj, output):
    archives = [build / f"lib{lib}/lib{lib}.a" for lib in ("avformat", "avcodec", "avutil")]
    variables = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                     if line.startswith("EXTRALIBS-"))
    libraries = [arg for lib in ("avformat", "avcodec", "avutil")
                 for arg in shlex.split(variables["EXTRALIBS-" + lib])]
    run([*options, HERE / "demux.c", *obj, *archives, *libraries, "-o", output])


def receivers(work, source, build, cc, entry):
    options = [cc, "-std=c17", "-O2", "-I", build, "-I", source, "-I", HERE]
    stock = work / "stock"
    link(options, build, [], stock)
    yield "stock", stock
    patch_root = work / "patch"
    (patch_root / "libavformat").mkdir(parents=True)
    shutil.copyfile(source / "libavformat/icodec.c", patch_root / "libavformat/icodec.c")
    run(["git", "apply", HERE / "registered.patch"], cwd=patch_root)
    demuxer = work / "ico.o"
    run([*options, "-DHAVE_AV_CONFIG_H", "-DBUILDING_avformat", "-I", source / "libavformat",
         "-c", patch_root / "libavformat/icodec.c", "-o", demuxer])
    for mode in ("inline", "shared"):
        graph = work / (mode + ".vive")
        run([ROOT / "surface/vive", "emit-core-export", entry,
             "--entry", "rewrite", "--calls", mode, "--output", graph])
        unit = work / (mode + ".c")
        with unit.open("w") as out:
            run([CORE / ".lake/build/bin/nativeC", "export", graph, "surface_export",
                 "vive_ico_rewrite"], stdout=out)
        worker = work / (mode + ".o")
        run([cc, "-std=c11", "-O3", "-I", CORE / "runtime", "-include", HERE / "ico_rewrite.h",
             "-c", unit, "-o", worker])
        exe = work / mode
        link([*options, "-DVIVE_ICO"], build, [demuxer, worker], exe)
        yield mode, exe


def check(work, source, build, cc, entry, report):
    expected = histories()
    for name, images in expected.items():
        (work / (name + ".ico")).write_bytes(container(images))
    records = {}
    for route, exe in receivers(work, source, build, cc, entry):
        results = {}
        for name, images in expected.items():
            call = run([exe, work / (name + ".ico")], capture_output=True, text=True)
            lines = call.stdout.splitlines()
            packets = [bytes.fromhex(line.split()[-1]) for line in lines if line.startswith("packet ")]
            if packets != [i.expected for i in images if i.expected is not None]:
                raise ValueError((route, name, "unexpected packet bytes"))
            refused = sum(i.refused for i in images)
            failed = refused or any(i.short for i in images)
            # These public libavutil error numbers distinguish EOF from INVALIDDATA.
            terminal = -1094995529 if failed else -541478725
            if lines[0] != "open 0" or f"end {terminal}" not in lines:
                raise ValueError((route, name, lines))
            counts = None
            if route != "stock":
                if lines != records["stock"][name]["observations"]:
                    raise ValueError((route, name, "stock stream or status mismatch"))
                counts = next(line for line in call.stderr.splitlines() if line.startswith("vive-ico "))
                calls = sum(not i.data.startswith(b"\x89PNG") and not i.short for i in images)
                if counts != f"vive-ico {calls} {refused} 0":
                    raise ValueError((route, name, counts))
            results[name] = dict(exit_code=call.returncode, observations=lines, counts=counts)
        records[route] = results
        if report:
            report.write_text(json.dumps(records, indent=2) + "\n")
        print(f"{route}: {len(results)} ICO histories, complete packets, stream fields and terminal statuses matched", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("ffmpeg_source", type=Path)
    p.add_argument("ffmpeg_build", type=Path, help="pinned static build with ico demuxer and file protocol")
    p.add_argument("--cc", default="cc")
    p.add_argument("--source", type=Path, default=HERE / "source.vive",
                   help="Surface entry providing the registered bitmap rewrite")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-ico-demux-") as directory:
        check(Path(directory), args.ffmpeg_source.resolve(), args.ffmpeg_build.resolve(), args.cc,
              args.source.resolve(), args.report)


if __name__ == "__main__":
    main()
