"""Compare ALSA driver negotiation and synthetic name hints on the alsa-lib null plugin."""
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
    names=("snd_pcm_open","snd_pcm_close","snd_pcm_hw_params_set_channels","snd_pcm_prepare",
           "snd_device_name_hint","snd_device_name_get_hint","snd_device_name_free_hint")
    args[1:1]=[str(HERE/"driver_test.c"),"-I"+str(build),"-I"+str(build/"src"),
               *("-Wl,--wrap="+n for n in names)]
    subprocess.run(args,cwd=build,check=True)


def check(stock, vive):
    compare_clients(client, stock, vive)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--vive",type=Path,required=True)
    a=p.parse_args()
    check(a.stock.resolve(),a.vive.resolve())
