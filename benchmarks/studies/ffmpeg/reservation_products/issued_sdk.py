"""Issue checked source libraries and build their matched FFmpeg SDKs."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import urllib.request

from reservation_products.sdk import recipe


def run(command, cwd=None, log=None, env=None):
    subprocess.run(command, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT if log else None, check=True)


def export_source(study, args, name, source, port, *, script=None, extra=()):
    out = study.output(args.cache) / "providers" / name
    out.mkdir(parents=True, exist_ok=True)
    script = script or Path(__file__).with_name("export_port.py")
    env = {**os.environ, "VIVE_STDLIB":str(source/"core/std")}
    run([sys.executable, "-I", script, port, source, out, args.native_c, args.cc, *extra],
        cwd=source/"core", env=env)
    return out


def ffmpeg_source(args, study, origin, target):
    if target.exists():
        return target
    if origin == "git":
        archive = args.archive
    else:
        archive = args.tools.get("release-archive",args.cache/"ffmpeg-8.1.1.tar.xz")
        if not archive.is_file():
            archive.parent.mkdir(parents=True,exist_ok=True)
            urllib.request.urlretrieve("https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz",archive)
    target.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as temp:
        run(["tar","-xf",archive,"-C",temp])
        tree, = Path(temp).iterdir()
        tree.rename(target)
    return target


def configure(study, args, source, origin, role, provider, jobs):
    out = study.output(args.cache)
    build = out/origin/role
    if (build/"ffmpeg").is_file() and (build/"ffprobe").is_file():
        return build
    build.mkdir(parents=True,exist_ok=True)
    upstream = ffmpeg_source(args,study,origin,out/"upstream"/origin/role)
    patch_root = source/"ports/ffmpeg"
    configured = study.manifest["ffmpeg_patches"]
    patches = [*configured.get("common", ()), *configured.get(role, ())]
    git_env={**os.environ,"GIT_CEILING_DIRECTORIES":str(upstream.parent)}
    for name,*options in patches:
        reverse = subprocess.run(["git","apply","--reverse","--check",*options,patch_root/name],cwd=upstream,env=git_env,
                                 stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        if reverse.returncode:
            run(["git","apply","--whitespace=nowarn",*options,patch_root/name],cwd=upstream,env=git_env)
    flags = [f.replace("{provider}",str(provider)) for f in study.manifest["configure"][role]]
    with (build/"build.log").open("wb") as log:
        run([upstream/"configure","--cc="+args.cc,"--prefix="+str(build/"install"),*flags],cwd=build,log=log)
        run(["make","-j"+str(jobs),"ffmpeg","ffprobe"],cwd=build,log=log)
    return build


def link_client(build, upstream, source, target, cc, objects=(), flags=(), libraries=None):
    """Link a public AVCodec or AVFormat client against exactly this configured SDK."""
    target.parent.mkdir(parents=True, exist_ok=True)
    obj = target.with_suffix(".o")
    run([cc, "-O2", *flags, "-I", build, "-I", upstream, "-c", source, "-o", obj])
    command = recipe(build, "ffprobe_g", "fftools/ffprobe.o")
    command = [arg for arg in command if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    command[command.index("-o") + 1] = str(target)
    command[1:1] = [str(obj), *map(str, objects)]
    if libraries:
        command = [str(libraries.get(arg, arg)) for arg in command]
    run(command, cwd=build)
