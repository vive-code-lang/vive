"""Compare registered WMA Lossless state and PCM across packet damage and flush."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from upstream.native_probe import recipe


def clients(stock, candidate, out):
    out.mkdir(parents=True,exist_ok=True)
    src = (stock / "src").resolve()
    try:
        cc = recipe(stock,Path("src/libavcodec/wmalosslessdec.c"),"libavcodec/wmalosslessdec.o")
    except ValueError:
        cc = recipe(stock,src/"libavcodec/wmalosslessdec.c","libavcodec/wmalosslessdec.o")
    cc[cc.index("-o") + 1] = out/"client.o"
    cc[cc.index("-MF") + 1] = out/"client.d"
    cc[-1] = HERE/"api.c"
    subprocess.run(cc,cwd=stock,check=True)
    paths = []
    for title, objects in (("stock", []), ("vive", [candidate/"wmalosslessdec.o",candidate/"link/libvive_wma_lossless.a"])):
        cmd = recipe(stock,"libavcodec/libavcodec.a","ffprobe_g")
        cmd = [arg for arg in cmd if not (arg.startswith("fftools/") and arg.endswith(".o"))]
        entry = out/title
        cmd[cmd.index("-o") + 1] = entry
        cmd[1:1] = [out/"client.o", *objects]
        subprocess.run(cmd,cwd=stock,check=True)
        paths.append(entry)
    return paths


def check(programs, samples):
    results = []
    for name in ("luckynight-partial.wma","master_audio_2.0_24bit.wma","Mega_Weird_Audio_Test_24bit.wma","g2_24bit.wma"):
        for mode in (*range(8),*range(10,18)):
            case = [samples/"lossless-audio"/name,str(mode)]
            ref,actual = [subprocess.run([program,*case],capture_output=True) for program in programs]
            assert actual.returncode == ref.returncode == 0, (name,mode,ref.returncode,actual.returncode)
            assert ref.stdout == actual.stdout, (name,mode,len(ref.stdout),len(actual.stdout),
                next((i for i,(x,y) in enumerate(zip(ref.stdout,actual.stdout)) if x!=y),None))
            results.append((name,mode,len(actual.stdout)))
    return results


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for field in ("stock","candidate","samples","out"):
        p.add_argument(field,type=Path)
    a=p.parse_args()
    from wmalossless.packet_check import check as raw_packets
    out = a.out.resolve()
    programs = clients(a.stock.resolve(),a.candidate.resolve(),out)
    print(json.dumps({"public": check(programs,a.samples.resolve()), "raw": raw_packets(programs,out)}))
