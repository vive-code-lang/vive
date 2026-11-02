"""Instrument checked views, the registered img2dec caller and public AVIO reader."""
import argparse
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from imagepipe.build import library
from imagepipe.check import client, run


def check(root, core, work, cc, fixtures):
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"]
    src=(root/"vive/src").resolve(); target=root/"vive"
    lib=library(work,core,cc,flags=flags)
    views=work/"views"
    run([cc,"-O2",*flags,"-I",HERE,HERE/"safety.c",lib,"-o",views]); run([views])
    obj=work/"img2dec.o"
    run([cc,"-std=c11","-O2",*flags,"-fPIC","-DPIC","-DHAVE_AV_CONFIG_H","-I",target,"-I",src,
         "-I",src/"libavformat","-I",HERE,"-c",src/"libavformat/img2dec.c","-o",obj])
    api=work/"public-io"; client(target,"io.c",api,lib,cc,flags,[obj])
    trace=run([api]).stdout
    assert trace==run([fixtures/"stock-io"]).stdout
    api=work/"public-scores"; client(target,"scores.c",api,lib,cc,flags,[obj])
    from imagepipe.check import CODECS, score_corpus
    import struct
    images={name:[(fixtures/f"{name}-{i}.{name}").read_bytes() for i in range(3)] for name in CODECS}
    cases=score_corpus(images)
    corpus=b"".join(struct.pack("<IB",len(data),ext)+data for data,ext in cases)
    assert run([api],corpus).stdout==(fixtures/"probe-scores.txt").read_bytes()
    return dict(tooling=["ASan","UBSan"],instrumented=["img2dec.o","seven checked entries","public AVIO and score clients"],
                short_views=32,registered_probe_cases=len(cases),custom_io_scenarios=5)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("out","core","work","fixtures","report"):
        p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--cc",default="clang");a=p.parse_args();a.work.mkdir(parents=True,exist_ok=True)
    result=check(a.out.resolve(),a.core.resolve(),a.work.resolve(),a.cc,a.fixtures.resolve())
    a.report.write_text(json.dumps(result,indent=2)+"\n"); print(result)
