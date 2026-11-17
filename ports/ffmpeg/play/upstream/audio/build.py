"""Build the audio producer, filter negotiation and SDL device selection."""
from pathlib import Path
from shutil import copyfile

from play.upstream.archive import player_archive

HERE = Path(__file__).resolve().parent
ROOTS = ("ffplay_audio_different", "ffplay_audio_filters", "ffplay_audio_thread", "ffplay_audio_device")


def library(link, compiler, cc, runtime):
    registered = HERE.parents[1] / "registered"
    pump = registered / "pump.vive"
    ambient = runtime.parent / "std/ambient_f64.vive"
    (link / "ffplay").mkdir(parents=True, exist_ok=True)
    copyfile(registered / "ffplay/filter_pump.h", link / "ffplay/filter_pump.h")
    copyfile(registered / "vive_ffplay_playback.h", link / "vive_ffplay_playback.h")
    groups = []
    for module, root in zip(("format", "filters", "thread", "device"), ROOTS):
        source = HERE / (module + ".vive")
        grants = (source, pump, ambient) if module == "thread" else (source,)
        groups.append((source, (root,), grants))
    return player_archive(HERE, link, compiler, cc, runtime, "audio", groups, host_prefix="ffplay_")
