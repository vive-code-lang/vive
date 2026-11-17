"""Compare history and residuals for all WMA Lossless predictor widths."""
import argparse
from pathlib import Path
import subprocess
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from upstream.native_probe import recipe


def check(stock,candidate,out):
    out.mkdir(parents=True,exist_ok=True)
    src = (stock/"src").resolve()
    rel = Path("libavcodec/wmalosslessdec.c")
    try:
        base = recipe(stock,Path("src")/rel,str(rel.with_suffix(".o")))
    except ValueError:
        base = recipe(stock,src/rel,str(rel.with_suffix(".o")))
    programs=[]
    for checked in (False,True):
        unit = candidate/rel if checked else src/rel
        exe = out/("vive" if checked else "stock")
        obj = exe.with_suffix(".o")
        cc = list(base)
        cc[cc.index("-o")+1] = obj
        cc[cc.index("-MF")+1] = obj.with_suffix(".d")
        cc[-1] = HERE/"dsp_check.c"
        cc[1:1] = ['-DWMALL_SOURCE="'+str(unit)+'"',"-I",src/"libavcodec"]
        objects = [obj]
        if checked:
            cc[1:1] = ["-DCONFIG_LIBVIVE_WMA_LOSSLESS=1","-I",candidate/"link"]
            objects.append(candidate/"link/libvive_wma_lossless.a")
        subprocess.run(cc,cwd=stock,check=True)
        ld = recipe(stock,"libavcodec/libavcodec.a","ffprobe_g")
        ld = [a for a in ld if not (a.startswith("fftools/") and a.endswith(".o"))]
        ld[ld.index("-o")+1]=exe
        ld[1:1]=objects
        subprocess.run(ld,cwd=stock,check=True)
        programs.append(exe)
    sizing = out/"frame-size"
    subprocess.run([base[0],"-I",candidate/"link",HERE.parent/"wma/frame_size_check.c",
                    stock/"libavcodec/wma_common.o",candidate/"link/libvive_wma_lossless.a","-o",sizing],check=True)
    subprocess.run([sizing],check=True)
    for cpu in (0,-1):
        ref,actual=[subprocess.run([p,str(cpu)],capture_output=True,check=True).stdout for p in programs]
        assert actual == ref, (cpu,len(ref),next((i for i,(x,y) in enumerate(zip(ref,actual)) if x!=y),None))
        print(cpu,len(ref),"history and output bytes")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","candidate","out"): cli.add_argument(name,type=Path)
    a=cli.parse_args()
    check(a.stock.resolve(),a.candidate.resolve(),a.out.resolve())
