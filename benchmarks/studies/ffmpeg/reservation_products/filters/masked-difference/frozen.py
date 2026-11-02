"""Replace only the checked pixel archive in an already registered FFmpeg product."""
import json
from pathlib import Path
import subprocess

from .checked_rows import write_program
from reservation_products.filters import registered


def requested(args, origin, name):
    return not args.arm or name in args.arm or origin + "-" + name in args.arm


def build(study, args, original, kind, origin, role, core):
    checked = "saturated" if kind == "threshold" else "clamp-positive"
    spec = original.manifest["registered"]
    control = study.output(args.cache) / origin / checked
    if not (control/"build.json").is_file():
        registered.build_actor(original, args, registered.sdk(args, origin), origin, checked, spec["actors"][checked])
    info = json.loads((control/"build.json").read_text())
    destination = study.output(args.cache) / origin / role
    destination.mkdir(parents=True, exist_ok=True)
    name = "threshold_row" if kind == "threshold" else "clamp_row"
    package = "maskedthreshold" if kind == "threshold" else "maskedclamp"
    row_source = destination/"source"
    row_source.mkdir(exist_ok=True)
    source = write_program(study.directory/"source"/(name+".vive"), row_source)
    if role.endswith("before"):
        source.write_text("import storage\n" + source.read_text())
    c = destination/(name+".c")
    c.write_bytes(subprocess.check_output([core/".lake/build/bin/nativeC", "export", source, name, "vive_"+name], cwd=core))
    obj, archive = destination/(name+".o"), destination/("libvive_"+package+".a")
    header = control/"provider/include"/(package+"_vive.h")
    subprocess.run([args.cc, "-std=c11", "-O2", "-fPIC", "-I", core/"runtime", "-include", header,
                    "-c", c, "-o", obj], check=True)
    subprocess.run(["ar", "rcs", archive, obj], check=True)
    previous = str(control/"provider"/archive.name)
    for client in spec["clients"]:
        cmd = info["commands"][client].copy()
        cmd[cmd.index(previous)] = str(archive)
        cmd[cmd.index("-o")+1] = str(destination/client)
        subprocess.run(cmd, cwd=info["sdk"], check=True)
    (destination/"build.json").write_text(json.dumps({"role": role, "issuer": str(core), "row": name,
        "fixed_registration": checked, "fixed_clients": list(spec["clients"]),
        "source_expansion": "checked_rows.write_program"}, indent=2)+"\n")
