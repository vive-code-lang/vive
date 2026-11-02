"""Build and measure the original FITS controller at its registered FFmpeg boundary."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess

from reservation_products import studies
from reservation_products.image_rows import build as images
from reservation_products.image_rows.fits import command_job, region_job
from reservation_products.prepare import stage
from reservation_products.sdk import compile_unit, recipe


UNITS = ("libavcodec/fitsenc", "libavcodec/fits", "libavcodec/fitsdec",
         "libavformat/fitsdec", "libavformat/fitsenc")


def product(study, args, prior, origin, role, provider):
    cell = study.output(args.cache) / origin / role
    cell.mkdir(parents=True, exist_ok=True)
    overlay = cell / "source"
    upstream = prior / "upstream" / origin / "stock"
    sdk = prior / origin / "r56"
    if not overlay.exists():
        targets = ["configure", "libavcodec/Makefile", *(unit + ".c" for unit in UNITS)]
        for target in targets:
            (overlay / target).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(upstream / target, overlay / target)
        patch = study.source(args.sources, role) / "ports/ffmpeg/fits/ffmpeg.patch"
        subprocess.run(["git", "apply", "--whitespace=nowarn", patch], cwd=overlay, check=True,
                       env={**os.environ, "GIT_CEILING_DIRECTORIES":str(overlay.parent)})
    objects = []
    for unit in UNITS:
        obj = cell / (unit.replace("/", "-") + ".o")
        compile_unit(sdk, upstream, overlay, unit, obj, ["-I" + str(provider / "include")], cell / "build.log")
        objects.append(str(obj))
    for tool in ("ffmpeg", "ffprobe", "registered"):
        original = "ffprobe" if tool == "registered" else tool
        command = recipe(sdk, original + "_g", "fftools/" + original + ".o")
        command[command.index("-o") + 1] = str(cell / tool)
        command[command.index("-lvive_fits")] = str(provider / "libvive_fits.a")
        command[1:1] = objects
        if tool == "registered":
            command = [arg for arg in command if not (arg.startswith("fftools/") and arg.endswith(".o"))]
            command.insert(1, str(prior / origin / "r56/registered.o"))
        subprocess.run(command, cwd=sdk, check=True)


def build(study, args):
    signed = studies()["fits-signed16"]
    prior = signed.output(args.cache)
    if not (prior / "inputs.json").is_file():
        stage(signed, args.repo, args.sources)
        images.fits(signed, args)
    out = study.output(args.cache)
    providers = {role:images.export_source(study, args, role, study.source(args.sources, role), "fits")
                 for role in ("first", "final")}
    with ThreadPoolExecutor(max_workers=min(4, args.jobs)) as pool:
        list(pool.map(lambda entry:product(study, args, prior, *entry, providers[entry[1]]),
                      ((origin, role) for origin in ("official", "git") for role in providers)))
    for origin in ("official", "git"):
        for name, original in (("stock", "stock"), ("matched-c", "matched-c"), ("r57", "candidate")):
            alias = out / origin / name
            if not alias.exists():
                alias.symlink_to(os.path.relpath(prior / origin / original, alias.parent))
    shutil.copy2(prior / "inputs.json", out / "inputs.json")


def jobs(study, products, work):
    saved = json.loads((study.output(products.cache) / "inputs.json").read_text())
    path = products.inputs.get("x0cj") or Path(saved["x0cj"])
    result = []
    for origin in ("official", "git"):
        programs = {arm:study.exe(products, origin + "-" + arm) for arm in ("stock", "matched-c", "r57", "final")}
        registered = {arm:ffmpeg.with_name("registered") for arm, ffmpeg in programs.items()}
        result.append(region_job(origin + "-registered", registered,
                                 lambda arm:["decode", path, 512, 512, "gray16le", 0, 8], 8, work))
        for medium in ("file", "stdin"):
            result.append(command_job(origin + "-" + medium, programs, path, medium, True))
        first = {"stock":programs["stock"], "first":study.exe(products, origin + "-first")}
        result.append(command_job(origin + "-first-file", first, path, "file", True))
    return result
