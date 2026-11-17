"""Drive registered ALSA capture and playback through the alsa-lib null PCM."""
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
    wrappers=("snd_pcm_open","snd_pcm_readi","snd_pcm_writei","snd_pcm_delay","snd_pcm_prepare","av_gettime")
    cmd[1:1]=[str(HERE/"null_pcm.c"),"-I"+str(build),"-I"+str(build/"src"),
              *("-Wl,--wrap="+n for n in wrappers)]
    subprocess.run(cmd,cwd=build,check=True)


def check(stock,vive):
    with tempfile.TemporaryDirectory() as tmp:
        bins=[Path(tmp)/n for n in ("stock","vive")]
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
