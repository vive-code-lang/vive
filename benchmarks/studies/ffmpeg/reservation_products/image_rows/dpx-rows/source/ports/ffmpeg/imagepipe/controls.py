"""Select one checked-source mutation at a time in the same registered img2dec.o."""
import argparse
import json
import os
from pathlib import Path
import struct
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from imagepipe.build import library
from imagepipe.check import CODECS, client, packet_input, packet_rows, run

CHANGES = {
    "png": ("probe", "0x89504e470d0a1a0a 99 0", "0x89504e470d0a1a0b 99 0"),
    "bmp": ("probe", "select.eq score value 0 51 12", "select.eq score value 0 0 12"),
    "jpeg": ("probe", "eq value 0xffd8 -> lossless no", "eq value 0xffd7 -> lossless no"),
    "pnm": ("probe", "yes: set score 52", "yes: set score 0"),
    "chunks": ("packet", "chunks: set amount 4096", "chunks: set amount 0"),
    "frame": ("packet", "fixed: set amount frame_size", "fixed: add amount frame_size 1"),
    "whole": ("packet", "measured: set amount extent", "measured: sub amount extent 1"),
    "short": ("packet", "data: set action 0\n  set value count", "data: set action 0\n  sub value count 1"),
}
NAMES = ["png","bmp","jpeg","pbm","pgm","pgmyuv","ppm","pam","pfm","phm"]


def controls(root, fixtures, work, core, cc):
    rows = {}
    build=root/"vive"
    production=work/"production"
    client(build,"client.c",production,root/"link/libvive_imagepipe.a",cc)
    prod_scores=work/"production-scores"
    client(build,"scores.c",prod_scores,root/"link/libvive_imagepipe.a",cc)
    for name,(module,old,new) in CHANGES.items():
        dest=work/name;dest.mkdir(exist_ok=True)
        source=(HERE/(module+".vive")).read_text()
        assert source.count(old)==1
        if module=="probe":
            source=source.replace("../jpeg_probe_markers.vive",os.path.relpath(HERE.parent/"jpeg_probe_markers.vive",dest))
        mutation=dest/(module+".vive");mutation.write_text(source.replace(old,new))
        lib=library(dest,core,cc,sources={module:mutation})
        exe=dest/"client";client(build,"client.c",exe,lib,cc)
        selected={}
        cases=["pgm","pgmyuv","ppm","pbm","pam","pfm","phm"] if name=="pnm" else [name]
        if module=="probe":
            test_scores=dest/"scores";client(build,"scores.c",test_scores,lib,cc)
            for key in cases:
                data=(fixtures/f"{key}-0.{key}").read_bytes()
                pd=struct.pack("<IB",len(data),int(key=="pgmyuv"))+data
                index=NAMES.index(key)
                before=run([prod_scores],pd).stdout.decode().split()
                after=run([test_scores],pd).stdout.decode().split()
                assert int(before[index])>0 and after[index]=="0", (name,key,before,after)
                path=dest/("input.pgmyuv" if key=="pgmyuv" else "input.bin")
                path.write_bytes(data)
                fmt="auto" if key=="pgmyuv" else "image2pipe"
                old_open=packet_input(production,fmt,path,None,dest/"original.packets")
                new_open=packet_input(exe,fmt,path,None,dest/"mutant.packets")
                assert old_open!=new_open, (name,key,old_open[0],new_open[0])
                selected[key]=dict(stock_score=int(before[index]), mutant_score=0,
                                   original_stream=next(x for x in old_open[0].splitlines() if x.startswith("stream ")),
                                   mutant_trace=new_open[0].splitlines()[:3])
        elif name=="chunks":
            for key in CODECS:
                data=(fixtures/f"{key}-0.{key}").read_bytes()
                for fmt in (key+"_pipe", "image2pipe"):
                    old_read=packet_input(production,fmt,"pipe:0",data,dest/"original.packets")
                    new_read=packet_input(exe,fmt,"pipe:0",data,dest/"mutant.packets")
                    assert old_read[1]==data and new_read[1]==b"", (key,fmt,old_read[0],new_read[0])
                    selected[(key+"/"+fmt)]=dict(original=len(data),mutant=0,trace=new_read[0].splitlines()[-1])
            # The no-file image2 path receives its own native parser/packet.
            path=fixtures/"png-0.png"
            results=[packet_input(x,"image2",path,None,dest/"named.packets") for x in (production,exe)]
            assert results[0]==results[1] and results[0][1]==path.read_bytes()
            selected["image2-negative-control"]=len(results[0][1])
        else:
            data=(fixtures/"png-0.png").read_bytes();path=dest/"input.bin";path.write_bytes(data)
            size=0 if name=="whole" else 1009
            before=packet_input(production,"png_pipe",path,None,dest/"original.packets",frame=size,info=0,noparse=1)
            after=packet_input(exe,"png_pipe",path,None,dest/"mutant.packets",frame=size,info=0,noparse=1)
            a,b=packet_rows(before[0]),packet_rows(after[0]);assert len(a) and len(b)
            assert a[0][3] == (len(data) if name=="whole" else size)
            assert b[0][3] == a[0][3]+(1 if name=="frame" else -1)
            assert before[1]==data and (after[1]==data)==(name!="short")
            selected=dict(original_sizes=[x[3] for x in a[:3]],mutant_sizes=[x[3] for x in b[:3]],
                          original_bytes=len(before[1]),mutant_bytes=len(after[1]))
        rows[name]=selected
    return rows


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("out","fixtures","work","core","report"):
        p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--cc",default="cc");args=p.parse_args()
    args.work.mkdir(parents=True,exist_ok=True)
    result=controls(args.out.resolve(),args.fixtures.resolve(),args.work.resolve(),args.core.resolve(),args.cc)
    args.report.write_text(json.dumps(result,indent=2)+"\n")
    print(list(result))
