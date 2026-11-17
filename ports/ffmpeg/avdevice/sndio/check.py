"""Compare registered sndio capture and playback on a generated sndio endpoint."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build,binary):
    cmd=client_link(build)
    cmd[cmd.index("ffprobe_g")]=str(binary)
    cmd[1:1]=[str(HERE/"virtual.c"),"-I"+str(build),"-I"+str(build/"src"),"-Wl,--wrap=av_gettime"]
    subprocess.run(cmd,cwd=build,check=True)


def check(stock,vive):
    with tempfile.TemporaryDirectory() as tmp:
        bins=[Path(tmp)/m for m in ("stock","vive")]
        for build,b in zip((stock,vive),bins):client(build,b)
        left,right=[subprocess.check_output([b,"paired"],text=True) for b in bins]
        assert left==right,(left,right)
        print(right,end="")
        subprocess.run([bins[1],"extended"],check=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--vive",type=Path,required=True)
    a=p.parse_args()
    check(a.stock.resolve(),a.vive.resolve())
