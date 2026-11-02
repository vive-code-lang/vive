"""Build and count the registered R37 audio sample-frame callback."""
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from reservation_products.frame_sdk import stock
from reservation_products.filters.build import GIT, OFFICIAL, retrieve
from reservation_products.guest import Case, Region
from reservation_products.sdk import recipe

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "original"))
import grade

NAMES = ("u8-one", "s16-unpadded", "s16-padded", "fltp-exact", "s16p-ten-short",
         "s16p-ten-batch1", "s16p-ten-pad", "u8p-disabled")
REGION = Region.callback("observed_asetnsamples_activate")


def witness(path, expected):
    output = path.read_bytes()
    if output != expected:
        raise ValueError(f"registered event output differs from the original for {path}")
    return output


def guest_cases(study, products, work):
    history = json.loads((HERE / "history.json").read_text())["origins"]
    outputs = json.loads(gzip.decompress((HERE / "fixtures/profile-events.json.gz").read_bytes()))
    cases = []
    for origin, values in history.items():
        for name, record, expected in zip(NAMES, values["profile"]["stock"], outputs, strict=True):
            label = origin + "-" + name
            if products.requested_jobs and label not in products.requested_jobs:
                continue
            argv = [*map(str, record["case"]), "none", "none", "-1"]
            commands = {role: [study.exe(products, origin + "-" + role), *argv]
                        for role in ("native", "checked")}
            cases.append(Case(label, commands, REGION, record["activations"], "registered activation",
                              observe=lambda path, expected=expected.encode(): witness(path, expected)))
    return cases


def sdk_for(args, origin):
    existing = args.tools.get(origin + "-sdk")
    if existing:
        return existing
    if origin == "git":
        archive = args.inputs.get("git-archive", args.archive)
        url = GIT
    else:
        archive = args.inputs.get("official-archive", args.cache / "ffmpeg-8.1.1.tar.xz")
        url = OFFICIAL
    retrieve(url, archive)
    _, cfg = stock(args.cache, origin, archive, "clang-18", args.jobs)
    return cfg


def profile_actor(cfg, role, directory, link):
    member = directory / "af_asetnsamples.o"
    counted = directory / "profile"
    counted.mkdir(exist_ok=True)
    new_member = counted / member.name
    subprocess.run(["objcopy", "--redefine-sym", "activate=" + REGION.name, member, new_member], check=True)
    lib = counted / "libavfilter.a"
    shutil.copyfile(directory / lib.name, lib)
    subprocess.run(["ar", "rcs", lib, new_member], check=True)
    command = [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    command[1:1] = [directory / "actor.o"]
    command[command.index("ffprobe_g")] = directory / "profile-actor"
    index = command.index("-lavfilter")
    extra = [directory / "provider/libvive_asetnsamples.a"] if role == "checked" else []
    command[index:index+1] = [lib, *extra]
    subprocess.run(command, cwd=cfg, check=True)


def build(study, args):
    source = study.source(args.sources, "port")
    output = study.output(args.cache)
    for origin in ("git", "official"):
        choices = ("native", "checked", "native-pad", "checked-pad", "native-ready", "checked-ready")
        selected = [role for role in choices if (not args.arm and role in ("native", "checked"))
                    or role in args.arm or origin + "-" + role in args.arm]
        if not selected:
            continue
        cfg = sdk_for(args, origin)
        home = output / origin
        home.mkdir(parents=True, exist_ok=True)
        issuer = home / "issuer"
        (issuer / "builtin").mkdir(parents=True, exist_ok=True)
        if not (issuer / "builtin/stock").exists():
            (issuer / "builtin/stock").symlink_to(cfg, target_is_directory=True)
        links = {name: [recipe(cfg, name + "_g", "fftools/" + name + ".o")]
                 for name in ("ffmpeg", "ffprobe")}
        (issuer / "program-link-recipes.json").write_text(json.dumps({"links":{"stock": links}}))
        project = home / "project"
        shutil.copytree(source / "ports", project / "ports", dirs_exist_ok=True)
        (project / "core").mkdir(exist_ok=True)
        if not (project / "core/runtime").exists():
            (project / "core/runtime").symlink_to(args.core / "runtime", target_is_directory=True)
        for role in selected:
            destination = home / role
            if (destination / "complete").is_file():
                continue
            with tempfile.TemporaryDirectory(dir=home) as tmp:
                stage = Path(tmp) / role
                previous = os.environ.get("GIT_CEILING_DIRECTORIES")
                os.environ["GIT_CEILING_DIRECTORIES"] = tmp
                try:
                    grade.build(project, issuer, args.native_c, role.replace("native", "stock"), stage)
                finally:
                    if previous is None:
                        os.environ.pop("GIT_CEILING_DIRECTORIES", None)
                    else:
                        os.environ["GIT_CEILING_DIRECTORIES"] = previous
                if role in ("native", "checked"):
                    profile_actor(cfg, role, stage, links["ffprobe"][0])
                (stage / "complete").write_text(study.manifest["sources"]["port"]["revision"] + "\n")
                stage.rename(destination)


def jobs(study, products, work):
    raise ValueError("Use the registered ffmpeg-asetnsamples-registered-instructions study for callback counters or --conformance for whole FFTools callers.")
