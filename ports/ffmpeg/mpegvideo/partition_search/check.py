"""Compare every field and four-vector decision in four actual native encodes."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mpegvideo.motion_search.check import clip
from upstream.native_probe import compile_unit, relink


def observed_binary(build, source, out, flags=(), archives=()):
    out.mkdir(parents=True,exist_ok=True)
    text = (source/"libavcodec/motion_est.c").read_text()
    anchor = "static inline int get_penalty_factor("
    assert text.count(anchor) == 1
    (out/"motion_est.c").write_text(text.replace(anchor,f'#include "{HERE/"trace.h"}"\n\n'+anchor))
    (out/"motion_est_template.c").write_bytes((source/"libavcodec/motion_est_template.c").read_bytes())
    compile_unit(build,"libavcodec/motion_est.c",out/"motion_est.c",out/"motion_est.o",flags)
    relink(build,out/"motion_est.o",out/"ffmpeg",archives)
    return out/"ffmpeg"


def compare(stock,checked,out):
    source = clip()
    modes = (
        ("m4-interlaced","mpeg4","m4v","+ilme+ildct+mv4","114x82","sad","sse","satd"),
        ("m4-qpel","mpeg4","m4v","+mv4+qpel","114x82","sad","sse","sad"),
        ("m2-fields","mpeg2video","mpeg2video","+ilme+ildct","112x80","satd","sad","sse"),
        ("m4-chroma","mpeg4","m4v","+mv4","112x80","sad","sad","sad+chroma"),
    )
    recorded = Counter()
    for name,codec,mux,flags,size,cmp,sub,mb in modes:
        args = ["-v","error","-f","rawvideo","-video_size","112x80","-pixel_format","yuv420p",
                "-i","pipe:0","-threads","1","-fflags","+bitexact","-flags","+bitexact"+flags,"-s",size,
                "-c:v",codec,"-q:v","5","-mbd","2","-bf","2","-cmp",cmp,"-subcmp",sub,"-mbcmp",mb,
                "-f",mux,"pipe:1"]
        pairs = []
        for tag,exe in (("stock",stock),("checked",checked)):
            path=out/(tag+"-"+name+".trace")
            encoded=subprocess.run([exe,*args],input=source,stdout=subprocess.PIPE,
                                   env={**os.environ,"VIVE_ME_TRACE":str(path)},check=True).stdout
            pairs.append((encoded,path.read_bytes()))
        if pairs[0] != pairs[1]:
            raise ValueError(f"{name} packet or partition trace differs")
        for row in struct.iter_unpack("=24i",pairs[0][1]):
            recorded[row[0]] += 1
    assert min(recorded[2],recorded[4]) > 0
    return {"field searches":recorded[2],"four-vector searches":recorded[4]}


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build",type=Path)
    p.add_argument("checked_build",type=Path)
    args=p.parse_args()
    with TemporaryDirectory() as staging:
        out=Path(staging)
        binaries=[observed_binary(b.resolve(),(b/"src").resolve(),out/str(i))
                  for i,b in enumerate((args.stock_build,args.checked_build))]
        print(json.dumps(compare(*binaries,out),indent=2))
