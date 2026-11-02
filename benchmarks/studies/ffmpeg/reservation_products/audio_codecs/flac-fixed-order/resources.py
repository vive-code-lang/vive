"""Inspect the compiled FLAC leaf and count a fresh Core export at the original boundary."""
import json
from pathlib import Path
import shutil
import subprocess
import sys


def footprint(provider):
    obj=provider/"flac_frame.o"
    section=next(line.split() for line in subprocess.check_output(["size","-A",obj],text=True).splitlines()
                 if line.split() and line.split()[0]==".text")
    return {"generated_c_bytes":(provider/"flac_frame.c").stat().st_size,"object_bytes":obj.stat().st_size,
            "elf_text_bytes":int(section[1]),
            "size_text_bytes":int(subprocess.check_output(["size",obj],text=True).splitlines()[-1].split()[0]),
            "archive_bytes":(provider/"libvive_flac.a").stat().st_size}


def main():
    task,root,role,work=sys.argv[1:]
    root,work=Path(root),Path(work)
    provider=root/"providers"/role
    if task=="footprint":
        print(json.dumps(footprint(provider)))
        return
    config=json.loads((root/"export-inputs.json").read_text())
    source=Path(config["sources"][role])
    common=work/"export-input"
    shutil.copytree(source/"ports",common/"ports",dirs_exist_ok=True)
    if (source/"core/std").exists():
        shutil.copytree(source/"core/std",common/"core/std",dirs_exist_ok=True)
    command=[config["native_c"],"export",str(common/"ports/ffmpeg/flac.vive"),"flac_frame","vive_flac_frame"]
    profile=work/(role+"-export.callgrind")
    if task=="export":
        command=["valgrind","--quiet","--tool=callgrind","--cache-sim=no","--branch-sim=no",
                 "--callgrind-out-file="+str(profile),*command]
    c=subprocess.check_output(command)
    if c!=(provider/"flac_frame.c").read_bytes():
        raise ValueError("fresh nativeC export differs from its registered provider")
    if task=="qualify":
        print("FLAC export matches the linked provider")
        return
    rows=dict(line.split(": ",1) for line in profile.read_text().splitlines()
              if line.startswith(("events: ","totals: ")))
    ir=dict(zip(rows["events"].split(),map(int,rows["totals"].split())))["Ir"]
    if not 0<ir<2**63:
        raise ValueError("invalid Core exporter instruction count")
    print(json.dumps({"export_guest_instructions":ir,**footprint(provider)}))


if __name__=="__main__":
    main()
