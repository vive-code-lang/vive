"""Drive libpulse's asynchronous API with a synthetic in-memory PulseAudio server."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link, compare_clients


def client(build,binary):
    args=client_link(build)
    args[args.index("ffprobe_g")]=str(binary)
    files=[]
    for name,mode in (("pulse_audio_dec","input"),("pulse_audio_enc","output")):
        unit=build/"src/libavdevice"/(name+".c")
        source=binary.with_name(binary.name+"-"+mode+".c")
        source.write_text(f'#include "{unit.resolve()}"\n#include "{HERE / ("inject_" + mode + ".c")}"\n')
        files.append(str(source))
    args[1:1]=[*files,str(HERE/"backend.c"),"-I"+str(build),"-I"+str(build/"src"),"-I"+str(HERE),"-Wl,--wrap=av_gettime"]
    subprocess.run(args,cwd=build,check=True)


def check(stock, vive):
    compare_clients(client, stock, vive)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--vive",type=Path,required=True)
    a=p.parse_args()
    check(a.stock.resolve(),a.vive.resolve())
