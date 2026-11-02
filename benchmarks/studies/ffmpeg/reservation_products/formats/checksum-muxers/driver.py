"""Build the three registered AVFormat members and the original packet observer."""
import fcntl
import json
from pathlib import Path
import tempfile

from model import Job
from reservation_products import sdk
from reservation_products.prepare import source_exporter
from . import fixtures, provider

HERE = Path(__file__).resolve().parent
MEMBERS = ("libavformat/hashenc", "libavformat/framehash", "libavformat/framecrcenc")
ROLES = ("stock", "checked", "before", "after")


def host_sdk(study, args, origin):
    existing = args.tools.get(origin+"-sdk")
    if existing:
        return (existing/"src").resolve(), existing
    name, url = fixtures.UPSTREAM[origin]
    archive = args.tools.get(origin+"-archive") or fixtures.download(args.cache/"assets"/name, url)
    flags = json.loads((HERE/"sdk-flags.json").read_text())
    return sdk.configured(args.cache/"historical/checksum-sdk"/origin, archive, args.cc, flags, args.jobs)


def compiler(study, args, role):
    key = "historical" if role == "checked" else role
    core = args.tools.get(key+"-core")
    if core:
        native = core/".lake/build/bin/nativeC"
    else:
        name = "issuer" if role == "checked" else role+"-issuer"
        native = source_exporter(study, args, name)
        core = study.source(args.sources, name)/"core"
    project = study.source(args.sources, "provider")
    runtime = (project/"core" if role == "checked" else core)/"runtime"
    return native, runtime


def resident(source, upstream, build, out, cc, objects, archives):
    obj = out/"resident.o"
    log = out/"build.log"
    sdk.command([cc, "-std=c11", "-D_GNU_SOURCE", "-O2", "-I", build, "-I", upstream,
                 "-c", source, "-o", obj], build, log)
    command = sdk.recipe(build, "ffmpeg_g", "fftools/ffmpeg.o")
    command = [s for s in command if not (s.startswith("fftools/") and s.endswith(".o"))]
    command[command.index("-o")+1] = out/"resident"
    command[1:1] = [obj, *objects, *archives]
    sdk.command(command, build, log)


def registration(study, args, origin, role, upstream, build, out):
    project = study.source(args.sources, "provider")
    host = project/"ports/ffmpeg/hashenc"
    objects, archives = [], []
    if role != "stock":
        native, runtime = compiler(study, args, role)
        local = origin == "git"
        library = provider.emit(project, out/"provider", native, runtime, args.cc, current=role=="after", local=local)
        flags = ["-DCONFIG_LIBVIVE_HASHENC=1", "-I"+str(library.parent), "-I"+str(runtime)]
        objects = sdk.registered_units(build, upstream, out, MEMBERS, [host/"ffmpeg.patch"], flags)
        archives = [library]
    sdk.link_tool(build, "ffmpeg", out/"ffmpeg", objects, archives, out/"build.log")
    resident(host/"resident.c", upstream, build, out, args.cc, objects, archives)
    (out/"build.json").write_text(json.dumps({"origin":origin, "role":role, "source":study.manifest["sources"]["provider"]["revision"],
        "compiler":None if role=="stock" else study.manifest["sources"]["issuer" if role=="checked" else role+"-issuer"]["issuer"],
        "members":[] if role=="stock" else MEMBERS, "local_exports":origin=="git" and role!="stock"}, indent=2)+"\n")


def build(study, args):
    for origin in ("archive", "git"):
        roles = [role for role in ROLES if not args.arm or origin+"-"+role in args.arm]
        if not roles:
            continue
        upstream, stock = host_sdk(study, args, origin)
        for role in roles:
            target = study.output(args.cache)/origin/role
            target.parent.mkdir(parents=True, exist_ok=True)
            with (target.parent/(role+".lock")).open("a") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                if (target/"build.json").is_file():
                    continue
                with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
                    out = Path(tmp)/"product"
                    out.mkdir()
                    registration(study, args, origin, role, upstream, stock, out)
                    out.rename(target)


def jobs(study, products, work):
    film = fixtures.film(products.cache, products.inputs.get("film"))
    cases, wires = fixtures.clock_cases(), fixtures.wires()
    rows = []
    for origin in ("archive", "git"):
        for fmt in fixtures.FORMATS:
            for mode in ("file", "pipe"):
                name = "-".join((origin, fmt, mode))
                if products.requested_jobs and name not in products.requested_jobs:
                    continue
                args = [film if v=="@film" else v for v in cases[fmt+"/"+mode]["argv"]]
                programs = {role:[study.exe(products, origin+"-"+role), *args] for role in ROLES}
                expected = wires[fmt+"-"+mode]
                def observe(path, expected=expected, name=name):
                    output = path.read_bytes()
                    if output != expected:
                        raise ValueError(f"{name} differs from the original complete wire")
                    return output
                rows.append(Job(name, programs, observe, 1, "complete FFmpeg command",
                                stdin_files={role:film for role in ROLES} if mode=="pipe" else None))
    return rows
