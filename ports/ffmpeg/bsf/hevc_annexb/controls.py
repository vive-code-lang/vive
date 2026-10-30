"""Exercise the registered HEVC caller after single checked-source interventions."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.annexb_controls import actual_config, archive, registration, relink
from bsf.hevc_annexb.check import send, unit, units

CHANGES = {
    "length_width": ("wire.vive", "add length length 1", "add length length 0"),
    "start_code": ("../nal_framing.vive", "bytes.write dst 0 u32be 1", "bytes.write dst 0 u32be 2"),
    "irap_insertion": ("wire.vive", "candidate: call irap kind -> insert check_ps", "candidate: call irap kind -> grow check_ps"),
    "earlier_parameter_set": ("wire.vive", "found: set seen prior", "found: set seen 0"),
    "prefix_sei_array": ("wire.vive", "sei: eq kind 39", "sei: eq kind 38"),
}


def changed(path, old, new):
    data = path.read_text()
    assert data.count(old) == 1, (path, old)
    return data.replace(old, new)


def grade(build, source, core, film, work, local):
    native = core/".lake/build/bin/nativeC"
    product = build/"vive"
    config = actual_config(build/"stock/ffprobe", film)
    width = 1+(config[21]&3)
    client = HERE.parent/"h264_annexb/client.c"
    original = work/"original"
    original.mkdir(parents=True, exist_ok=True)
    relink(product, client, build/"link/libvive_hevc_annexb.a", original/"client", codec="hevc")
    def movie(exe):
        return subprocess.run([exe,"-v","error","-i",film,"-map","0:v:0","-c:v","copy",
                               "-bsf:v","hevc_mp4toannexb","-f","hevc","pipe:1"],capture_output=True)
    reference = movie(product/"ffmpeg")
    assert reference.returncode == 0 and reference.stdout
    results = {}
    for label, (name, old, new) in CHANGES.items():
        scratch = work/label
        pkg = scratch/"src/ports/ffmpeg/bsf/hevc_annexb"
        pkg.mkdir(parents=True, exist_ok=True)
        for item in ("build.py","filter.vive","wire.vive","hevc_annexb_adapter.h","hevc_annexb_vive.h"):
            shutil.copyfile(source/item, pkg/item)
        for item in ("annexb_build.py","nal_framing.vive"):
            shutil.copyfile(source.parent/item, pkg.parent/item)
        std = scratch/"src/core/std"
        std.parent.mkdir(exist_ok=True)
        if not std.exists():
            std.symlink_to(source.parents[3]/"core/std", target_is_directory=True)
        path = pkg/name
        path.write_text(changed(path, old, new))
        lib = archive(pkg, scratch/"link", core, native, "clang-18", local)
        registry = None
        if local:
            registry = scratch/"registry.o"
            registration(product, scratch/"link", registry, "hevc")
        if label in ("length_width","start_code","irap_insertion"):
            relink(product, None, lib, scratch/"ffmpeg", registry, "hevc")
            actual = movie(scratch/"ffmpeg")
            assert reference.stdout != actual.stdout, label
            offset = next((i for i,(a,b) in enumerate(zip(reference.stdout,actual.stdout)) if a!=b),
                          min(len(reference.stdout),len(actual.stdout)))
            results[label] = dict(stock_bytes=len(reference.stdout), changed_bytes=len(actual.stdout),
                                  first_difference=offset, changed_status=actual.returncode)
        else:
            relink(product, client, lib, scratch/"client", registry, "hevc")
            cfg = bytearray(config)
            if label == "prefix_sei_array":
                cfg[22] += 1
                item = unit(39,b"prefix")
                cfg.extend(bytes((0x80|39,0,1))+len(item).to_bytes(2,"big")+item)
            data = units(width,[unit(32,b"V"),unit(39,b"S"),unit(19,b"I")])
            args = [cfg.hex(),send(data),"H","X","T","U"]
            traces = [subprocess.run([exe,*args], capture_output=True, check=True).stdout
                      for exe in (original/"client",scratch/"client")]
            assert traces[0]!=traces[1],label
            results[label]=dict(stock=traces[0].decode(),changed=traces[1].decode())
    ownership = (("abandoned_config","hevc_annexb_install","refuse: call discard_header header -> failed failed","refuse: jump failed"),
                 ("abandoned_output","hevc_annexb_filter","failed: call release_output out -> discard_in discard_in","failed: jump discard_in"))
    for label, name, old, new in ownership:
        path = work/(label+".vive")
        path.write_text(changed(source/"filter.vive", old, new))
        refusal = subprocess.run([native,"export",path,name,"vive_refusal","--trust-foreign-module",path],capture_output=True)
        assert refusal.returncode and not refusal.stdout, (label,refusal.stderr)
        results[label] = refusal.stderr.decode()
    return results


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("build","source","core","film","work"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--local-exports",action="store_true")
    a=p.parse_args()
    result=grade(a.build.resolve(),a.source.resolve(),a.core.resolve(),a.film.resolve(),a.work.resolve(),a.local_exports)
    (a.work/"controls.json").write_text(json.dumps(result,indent=2)+"\n")
    print(*result)
