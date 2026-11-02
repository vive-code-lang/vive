"""Link each historical MACE provider into the same real FFmpeg decoder client."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import urllib.request

from model import Job
from reservation_products.issued_sdk import configure, export_source, link_client
from reservation_products.sdk import compile_unit


def actors(study, args, origin, providers):
    out = study.output(args.cache)
    source = study.source(args.sources, "signed")
    existing = args.tools.get("mace-products")
    if existing:
        sdk = existing / origin / "stock"
        upstream = existing / origin / "src-stock"
    else:
        sdk = configure(study, args, source, origin, "stock", None, max(1,args.jobs//2))
        upstream = out / "upstream" / origin / "stock"
    overlay = out / origin / "adapter"
    unit = overlay / "libavcodec/mace.c"
    if not unit.is_file():
        unit.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(upstream/"libavcodec/mace.c", unit)
        patch = source/"ports/ffmpeg/mace/ffmpeg.patch"
        subprocess.run(["git","apply","--include=libavcodec/mace.c",patch], cwd=overlay, check=True,
                       env={**os.environ,"GIT_CEILING_DIRECTORIES":str(overlay.parent)})
    selected = overlay / "selected.h"
    selected.write_text('#include "config.h"\n#undef CONFIG_LIBVIVE_MACE\n#define CONFIG_LIBVIVE_MACE 1\n')
    adapter = overlay / "mace.o"
    compile_unit(sdk, upstream, overlay, "libavcodec/mace", adapter,
                 ["-include",selected,"-I"+str(providers["signed"])], overlay/"build.log")
    for arm in ("native", *providers):
        objects = [] if arm == "native" else [adapter, providers[arm]/"libvive_mace.a"]
        link_client(sdk, upstream, study.directory/"held.c", out/origin/arm/"held", args.cc, objects, ["-g"])


def build(study, args):
    providers = {arm:export_source(study, args, arm, study.source(args.sources, arm), "mace",
                                   script=study.directory/"export.py") for arm in study.manifest["providers"]}
    with ThreadPoolExecutor(max_workers=min(2,args.jobs)) as pool:
        list(pool.map(lambda origin:actors(study,args,origin,providers), ("official","git")))
    samples = study.output(args.cache)/"samples"
    samples.mkdir(parents=True, exist_ok=True)
    for fixture in study.manifest["fixtures"]:
        path = samples/fixture["file"]
        provided = args.inputs.get(fixture["case"])
        if provided:
            shutil.copy2(provided,path)
        elif not path.is_file():
            urllib.request.urlretrieve(fixture["url"],path)
        if hashlib.sha256(path.read_bytes()).hexdigest() != fixture["sha256"]:
            raise ValueError(f"original MACE movie differs: {path.name}")


def jobs(study, products, work):
    result = []
    for origin in ("official","git"):
        for fixture in study.manifest["fixtures"]:
            name = origin+"-"+fixture["case"]
            if products.requested_jobs and name not in products.requested_jobs:
                continue
            movie = study.output(products.cache)/"samples"/fixture["file"]
            def commands(action):
                return {arm:[sys.executable,"-I",study.directory/"profile.py",action,
                             study.exe(products,origin+"-"+arm),movie,work/(name+"-"+arm+".callgrind"),
                             fixture["held_sha256"]] for arm in ("native",*study.manifest["providers"])}
            result.append(Job(name,commands("count"),Path.read_bytes,577,"decoded frame",
                              qualification=commands("qualify"),inner_timer=lambda p:json.loads(p.read_text())))
    return result
