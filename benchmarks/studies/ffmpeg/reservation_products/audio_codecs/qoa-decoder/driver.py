"""Rebuild the checked and repaired C registrations used by the two QOA studies."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

from model import Job
from reservation_products.issued_sdk import configure, export_source, link_client
from reservation_products.sdk import compile_unit, link_tool
from . import fixtures


ORIGINALS = ("coin_48_1_152", "vibra_44_2_278", "banjo_48_2_303")
STREAMS = ("rate", "mixed", "drift")


def changed_format(study, args, origin):
    dest = study.output(args.cache) / origin / "stream/source"
    unit = dest / "libavformat/qoadec.c"
    if unit.is_file():
        return dest
    unit.parent.mkdir(parents=True, exist_ok=True)
    archive = args.archive if origin == "git" else args.tools.get("release-archive", args.cache / "ffmpeg-8.1.1.tar.xz")
    with tarfile.open(archive) as bundle:
        name = next(m for m in bundle if m.name.endswith("/libavformat/qoadec.c"))
        unit.write_bytes(bundle.extractfile(name).read())
    patch = study.source(args.sources, "stream") / "ports/ffmpeg/qoa/ffmpeg.patch"
    subprocess.run(["git", "apply", "--include=libavformat/qoadec.c", patch], cwd=dest, check=True,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES":str(dest.parent)})
    return dest


def actors(study, args, origin, sdk, role, stream):
    out = study.output(args.cache)
    upstream = out / "upstream" / origin / role
    checked = role == "checked"
    arm = "vive" if checked else "c"
    for mode in ("packet", "stream"):
        dest = out / origin / mode / arm
        dest.mkdir(parents=True, exist_ok=True)
        controls = study.directory / "controls"
        objects = []
        if not checked:
            for unit in ("libavformat/qoadec", "libavcodec/qoadec"):
                layer = "stream" if mode == "stream" and unit.startswith("libavformat/") else "packet"
                obj = dest / (unit.split("/")[0] + ".o")
                compile_unit(sdk, upstream, controls / layer, unit, obj, (), dest / "build.log")
                objects.append(obj)
        elif mode == "stream":
            obj = dest / "libavformat.o"
            compile_unit(sdk, upstream, changed_format(study, args, origin), "libavformat/qoadec", obj,
                         ["-I" + str(stream)], dest / "build.log")
            objects = [obj, *(stream / (name + ".o") for name in ("qoa_probe", "qoa_read_stream", "qoa_read_packet"))]
        link_tool(sdk, "ffmpeg", dest / "ffmpeg", objects, (), dest / "build.log")
        client = "bench" if mode == "packet" else "observe"
        link_client(sdk, upstream, controls / (client + ".c"), dest / client, args.cc, objects)


def build(study, args):
    source = study.source(args.sources, "packet")
    packet = export_source(study, args, "packet", source, "qoa")
    stream = export_source(study, args, "stream", study.source(args.sources, "stream"), "qoa")
    def sdk(cell):
        origin, role = cell
        tree = configure(study, args, source, origin, role, packet, max(1, args.jobs // 4))
        actors(study, args, origin, tree, role, stream)
    with ThreadPoolExecutor(max_workers=min(4, args.jobs)) as pool:
        list(pool.map(sdk, ((o,r) for o in ("official", "git") for r in ("stock", "checked"))))
    fixtures.write(study, args, study.output(args.cache) / "media")


def jobs(study, products, work):
    media = study.output(products.cache) / "media"
    shapes = (("packet", "registered", ORIGINALS), ("packet", "file", ORIGINALS),
              ("packet", "stdin", ORIGINALS), ("packet", "multichannel", ("generated-8ch",)),
              ("stream", "resident", STREAMS), ("stream", "file", STREAMS), ("stream", "stdin", STREAMS))
    result = []
    for origin in ("official", "git"):
        for mode, kind, names in shapes:
            name = f"{origin}-{mode}-{kind}"
            if products.requested_jobs and name not in products.requested_jobs:
                continue
            programs = {arm:study.exe(products, f"{origin}-{mode}-{arm}") for arm in ("c", "vive")}
            def commands(action):
                return {arm:[sys.executable, "-I", study.directory/"receiver.py", action, mode, kind, exe,
                             study.directory/"study.json", work / (name+"-"+arm+".s16"),
                             *(media / (sound+".qoa") for sound in names)] for arm,exe in programs.items()}
            inner = kind in ("registered", "multichannel")
            units = 2 * sum(study.manifest["media"][sound]["frames"] for sound in names) if inner else len(names)
            result.append(Job(name, commands("time"), Path.read_bytes, units, "packet" if inner else "movie",
                              qualification=commands("qualify"), inner_timer=lambda p:json.loads(p.read_text())))
    return result
