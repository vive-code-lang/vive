"""Relink FFmpeg after changing the Vive source and inspect the actual Motion JPEG-A output."""
import argparse
import json
from pathlib import Path
import subprocess

import build
from bsf.annexb_build import library, SAN
from bsf.annexb_controls import edit, registration, relink, source_tree
from bsf.mjpegadump.check import HERE, SAMPLE, client, expected, observe

CHANGES = (("quant", "add quant at 46", "add quant at 50"),
           ("field-size", "add size n 44", "add size n 45"),
           ("scan-length", "add data scan size", "add data scan 1"),
           ("existing", "eq tag 0x6d6a7067", "eq tag 0x6d6a7068"))


FILES = ("wire.vive","filter.vive","mjpegadump_adapter.h","mjpega_vive.h")


def remux(program, film, name):
    filt = "mjpegadump,mjpegadump" if name == "existing" else "mjpegadump"
    return subprocess.check_output([program,"-nostdin","-v","error","-i",film,"-map","0:v:0",
                                    "-c:v","copy","-bsf:v",filt,"-f","mjpeg","pipe:1"],
                                   stderr=subprocess.DEVNULL)


def grade(product, core, film, work, cc, sanitize, local):
    native = core / ".lake/build/bin/nativeC"
    work.mkdir(parents=True)
    baseline = work / "baseline-client"
    client(product, baseline, sanitize)
    out = {}
    for name, old, new in CHANGES:
        stage = work / name
        source = source_tree(stage, HERE, FILES)
        edit(source / "wire.vive",old,new)
        include = stage / "link"
        provider = library(source, include, core, native, cc, SAN if sanitize else [], local,
                           build.GROUPS,"mjpega_vive.h","VIVE_MJPEGA_LOCAL")
        obj = stage / "registered.o" if local else None
        if obj:
            registration(product, include, obj, unit="mjpega_dump_header")
        ffmpeg = stage / "ffmpeg"
        relink(product, None, provider, ffmpeg, obj, provider="mjpegadump")
        exe = stage / "client"
        client(product, exe, sanitize, provider, obj)
        packet = expected(SAMPLE) if name == "existing" else SAMPLE
        operations = ["S:"+packet.hex(),"H"]
        traces = [observe(binary,operations,stage/"operations")[0] for binary in (baseline,exe)]
        bytes_out = [bytes.fromhex(next(row for row in trace.splitlines() if row.startswith(b"P\t"))
                                   .split(b"\t")[-1].decode()) for trace in traces]
        assert bytes_out[0] == expected(packet) and bytes_out[1] != bytes_out[0], name
        bodies = [remux(binary,film,name) for binary in (product/"ffmpeg",ffmpeg)]
        assert bodies[0] != bodies[1], name
        for label, body in zip(("baseline","changed"),bodies):
            (stage/(label+".mjpg")).write_bytes(body)
        out[name] = dict(source=[old,new], public_sizes=list(map(len,bytes_out)), movie_sizes=list(map(len,bodies)),
                         public_first_change=next(i for i,(a,b) in enumerate(zip(*bytes_out)) if a != b),
                         movie_first_change=next(i for i,(a,b) in enumerate(zip(*bodies)) if a != b))
    abandoned=source_tree(work/"abandon", HERE, FILES)/"filter.vive"
    edit(abandoned, "discard: call release_output output -> input_only input_only", "discard: jump input_only")
    rejected=subprocess.run([native,"export",abandoned,"mjpega_filter","vive_mjpega_filter",
                             "--trust-foreign-module",abandoned],capture_output=True,text=True)
    assert rejected.returncode==1 and "different ownership states for 'output' at join" in rejected.stderr
    out["abandoned_output"]=dict(exit=rejected.returncode, diagnostic=rejected.stderr.strip())
    return out


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("build","core","original","work","report"):
        p.add_argument("--"+name,required=True,type=Path)
    p.add_argument("--cc",required=True)
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--local-exports",action="store_true")
    a=p.parse_args()
    result=grade(a.build.resolve(),a.core.resolve(),a.original.resolve(),a.work.resolve(),
                 a.cc,a.sanitize,a.local_exports)
    a.report.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))
