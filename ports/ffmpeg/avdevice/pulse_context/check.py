"""Compare sources, sinks and connection lifetime on a generated PulseAudio mainloop."""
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
    args[1:1]=[str(HERE/"query_test.c"),"-I"+str(build),"-I"+str(build/"src")]
    subprocess.run(args,cwd=build,check=True)


def check(stock, vive):
    compare_clients(client, stock, vive)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--vive",type=Path,required=True)
    a=p.parse_args()
    check(a.stock.resolve(),a.vive.resolve())
