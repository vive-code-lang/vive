"""Run OpenAL's registered capture device with virtual ALC calls."""
import argparse
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build,binary):
    cmd=client_link(build)
    cmd[cmd.index("ffprobe_g")]=str(binary)
    configured=subprocess.check_output([build/"ffprobe","-version"],text=True)
    options=shlex.split(re.search(r"^configuration: (.*)$",configured,re.M)[1])
    include=[f for arg in options if arg.startswith("--extra-cflags=") for f in shlex.split(arg.split("=",1)[1]) if f.startswith("-I")]
    cmd[1:1]=[str(HERE/"virtual.c"),"-I"+str(build),"-I"+str(build/"src"),*include]
    subprocess.run(cmd,cwd=build,check=True)


def check(stock,vive):
    with tempfile.TemporaryDirectory() as tmp:
        bins=[Path(tmp)/mode for mode in ("stock","vive")]
        for build,b in zip((stock,vive),bins):client(build,b)
        a,b=[subprocess.check_output([exe,"paired"],text=True) for exe in bins]
        assert a==b,(a,b)
        print(b,end="")
        subprocess.run([bins[1],"extended"],check=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--vive",type=Path,required=True)
    a=p.parse_args()
    check(a.stock.resolve(),a.vive.resolve())
