"""Build FFplay's video and subtitle workers with their shared filter pump."""
from pathlib import Path
import shutil
from play.upstream.archive import player_archive

HERE=Path(__file__).resolve().parent
PROCS=('ffplay_video_enqueue','ffplay_video_get','ffplay_video_thread','ffplay_video_subtitles')
PUMP=('play_pump_submit','play_pump_pull','play_pump_delay')
PROBE='ffplay_video_seconds'

def library(link,compiler,cc,runtime):
    common=HERE.parent.parent/'registered'
    (link/'ffplay').mkdir(parents=True,exist_ok=True)
    shutil.copyfile(common/'ffplay/filter_pump.h',link/'ffplay/filter_pump.h')
    shutil.copyfile(common/'vive_ffplay_playback.h',link/'vive_ffplay_playback.h')
    source=HERE/'video.vive'
    pump=common/'pump.vive'
    ambient = runtime.parent / "std/ambient_f64.vive"
    groups = ((source, (*PROCS, PROBE), (source, ambient)), (pump, PUMP, (pump, ambient)))
    return player_archive(HERE, link, compiler, cc, runtime, "video", groups,
                          flags=("-fno-fast-math", "-frounding-math", "-ffp-contract=off"))
