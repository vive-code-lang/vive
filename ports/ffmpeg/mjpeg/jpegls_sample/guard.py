"""Place the actual registered JPEG-LS sample decoder between inaccessible pages."""
import argparse
import json
from pathlib import Path
import resource
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from avutil.rational.build import recipe
from upstream.avclient import client_link


def fixture(product,work):
    filename, objname = "src/libavcodec/jpeglsdec.c", "libavcodec/jpeglsdec.o"
    src = work/"reader.c"
    src.write_bytes((product/filename).read_bytes()+b"\n"+(HERE/"guard.c").read_bytes())
    flags = recipe(product,filename,objname," -o "+objname+" ")
    flags[flags.index(filename)] = str(src)
    flags.insert(1,"-Isrc/libavcodec")
    obj = work/"reader.o"
    for opt, dest in (("-o",obj),("-MF",obj.with_suffix(".d")),("-MT",obj)):
        flags[flags.index(opt)+1] = str(dest)
    subprocess.run(flags, cwd=product, check=True)
    link = client_link(product)
    exe = work/"client"
    link[link.index("ffprobe_g")] = str(exe)
    link.insert(link.index("-lavcodec"),str(obj))
    subprocess.run(link,cwd=product,check=True)
    return exe


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--product",type=Path,required=True)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--zero-only",action="store_true")
    a = p.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    w=a.work.resolve()
    w.mkdir(parents=True)
    exe=fixture(a.product.resolve(),w)
    results=[]
    for width in ([0] if a.zero_only else [0,1,2,7,17,31,127,128,255,1365,4095,8191]):
        for bpp in (2,4,8):
            for bits in (0,1,3,7,13,64,256):
                rows=[]
                for layout in (0,1):
                    rc=subprocess.run([exe,str(width),str(layout),str(bits),str(bpp)],capture_output=True)
                    row=dict(status=rc.returncode)
                    if rc.returncode==0:
                        head,picture=rc.stdout.split(b"\n",1)
                        result,height,cursor=map(int,head.split())
                        assert len(picture)==6*width
                        row.update(result=result,height=height,cursor=cursor,zeros=picture.count(0),
                                   untouched=picture.count(0xa5))
                        if width>0 and not bits:
                            assert result<0 and height==0 and picture==bytes([0xa5])*len(picture)
                        if width>0 and bits==256:
                            assert result==0 and height==2 and picture==bytes(len(picture))
                        if width==0 and not a.zero_only:
                            assert result<0 and height==cursor==0
                    elif not a.zero_only:
                        raise RuntimeError((width,layout,bits,bpp,rc.returncode,rc.stderr))
                    rows.append((row,rc.stdout))
                assert rows[0]==rows[1]
                results.append(dict(width=width,bits=bits,depth=bpp,**rows[0][0]))
    (w/"results.json").write_text(json.dumps(results,indent=2)+"\n")
    print(len(results),"left/right page comparisons",sum(r["status"]<0 for r in results),"signals")
