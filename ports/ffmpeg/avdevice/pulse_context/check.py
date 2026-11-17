"""Compare sources, sinks and connection lifetime on a generated PulseAudio mainloop."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build,binary):
    args=client_link(build)
    args[args.index("ffprobe_g")]=str(binary)
    args[1:1]=[str(HERE/"query_test.c"),"-I"+str(build),"-I"+str(build/"src")]
    subprocess.run(args,cwd=build,check=True)


def check(stock,vive):
    with tempfile.TemporaryDirectory() as tmp:
        bins=[Path(tmp)/n for n in ("stock","vive")]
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
