"""Build FFplay graph wiring, video filter negotiation and autorotation."""
from pathlib import Path
from play.upstream.archive import player_archive

HERE=Path(__file__).resolve().parent
PROCS=("ffplay_filtergraph","ffplay_vfilters_configure")
PROBE="ffplay_vfilters_rotation"

def library(link,compiler,cc,runtime):
    graph=HERE/'graph.vive'
    video=HERE/'video.vive'
    groups=((graph,(PROCS[0],),(graph,)),
            (video,(PROCS[1],PROBE),(video,graph,runtime.parent/'std'/'ambient_f64.vive')))
    return player_archive(HERE,link,compiler,cc,runtime,'filtergraph',groups)
