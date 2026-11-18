"""Run OpenAL's registered capture device with virtual ALC calls."""
import argparse
from pathlib import Path
import re
import shlex
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link, compare_clients


def client(build,binary):
    cmd=client_link(build)
    cmd[cmd.index("ffprobe_g")]=str(binary)
    configured=subprocess.check_output([build/"ffprobe","-version"],text=True)
    options=shlex.split(re.search(r"^configuration: (.*)$",configured,re.M)[1])
    include=[f for arg in options if arg.startswith("--extra-cflags=") for f in shlex.split(arg.split("=",1)[1]) if f.startswith("-I")]
    cmd[1:1]=[str(HERE/"virtual.c"),"-I"+str(build),"-I"+str(build/"src"),*include]
    subprocess.run(cmd,cwd=build,check=True)


def check(stock, vive):
    compare_clients(client, stock, vive)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--vive",type=Path,required=True)
    a=p.parse_args()
    check(a.stock.resolve(),a.vive.resolve())
