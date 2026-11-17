"""Compare the registered dynamic equalizer's audio and timestamps."""
import argparse
import math
from pathlib import Path
import struct
from avfilter.pcm_graph import render_pcm


def signal(width, channels, size):
    values = []
    for i in range(size):
        for ch in range(channels):
            level = (.006,.75,.087,.40)[(i//199+ch)%4]
            values.append(level*(math.sin((i+ch*7)*.2435)+.51*math.sin(i*.716+ch))
                          + (.61-.21*ch if i%337==117 else 0))
    return struct.pack(f"<{len(values)}{'f' if width==4 else 'd'}",*values)


def check(stock, candidate):
    opts="threshold=.16:dfrequency=193:dqfactor=.83:tfrequency=413:tqfactor=.62:ratio=3.1:range=13:makeup=.75"
    cases=[(877+i*13,1+i%3,19+11*i,f"adynamicequalizer={opts}:mode={i%5-1}:auto={1+i%4}:dftype={i%4}:tftype={i%3}")
           for i in range(15)]
    cases += [(5637,2,251,"adynamicequalizer="+opts+":auto=adaptive:dftype=peak:tftype=bell"),
              (1121,2,37,"adynamicequalizer="+opts+":auto=on:enable='between(t,.03,.17)'"),
              (269,1,1,"adynamicequalizer="+opts+":precision=float:tftype=highshelf"),
              (383,3,17,"adynamicequalizer="+opts+":precision=double:mode=listen"),
              (1657,2,41,"asendcmd=c='0.03 adynamicequalizer@eq auto on;0.07 adynamicequalizer@eq auto off;"
                         "0.12 adynamicequalizer@eq auto adaptive;0.18 adynamicequalizer@eq dftype highpass;"
                         "0.24 adynamicequalizer@eq auto disabled;0.29 adynamicequalizer@eq ratio 2.6',"
                         "adynamicequalizer@eq="+opts+":auto=off")]
    streams = samples = clocks = 0
    for n,channels,block,fltr in cases:
        for width in (4,8):
            raw=f"f{width*8}le"
            fmt="fltp" if width==4 else "dblp"
            data=signal(width,channels,n)
            graph=f"aformat={fmt},asetnsamples=n={block}:p=0,asetpts=PTS+101,{fltr}"
            for mux in (raw,"framecrc"):
                a,b=(render_pcm(exe,data,raw,4000,channels,graph,mux,threads=2) for exe in (stock,candidate))
                if a.returncode or b.returncode:
                    raise ValueError(f"{fltr}: {a.returncode}/{b.returncode}: {a.stderr[-200:]!r} / {b.stderr[-200:]!r}")
                if a.stdout!=b.stdout:
                    i=next((i for i,(x,y) in enumerate(zip(a.stdout,b.stdout)) if x!=y),min(len(a.stdout),len(b.stdout)))
                    raise ValueError(f"{fltr}, {fmt}/{mux} differs at byte {i}")
                if mux==raw:samples+=len(a.stdout)//width
                else:clocks+=sum(line.startswith(b"0,") for line in a.stdout.splitlines())
                streams+=1
    for opt in ("dftype=4","precision=9","tqfactor=0","attack=-1"):
        a,b=(render_pcm(exe,signal(4,1,91),"f32le",4000,1,"adynamicequalizer="+opt,"f32le") for exe in (stock,candidate))
        if not a.returncode or a.returncode!=b.returncode or a.stdout or b.stdout:raise ValueError(f"refusal: {opt}")
    print(f"adynamicequalizer: {streams} matching streams, {samples} samples, {clocks} timing records, four refusals")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("selected",type=Path)
    args=parser.parse_args()
    check(args.stock,args.selected)
