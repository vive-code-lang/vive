"""Build the checked native AAC encoder's registered operations."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
CHANNEL = ("aace_ics", "aace_ms", "aace_groups", "aace_ms_mode", "aace_band_info",
           "aace_scales", "aace_pulse", "aace_spectrum", "aace_channel", "aace_fill")
WINDOW = ("aace_window", "aace_copy_input", "aace_clipping", "aace_spectral_range", "aace_attenuate")
FRAME = ("aace_frame", "aace_normalize_bands")
CONFIG = ("aace_config", "aace_setup")
ROOTS = CHANNEL + WINDOW + FRAME + CONFIG


def library(link, native, cc, runtime):
    link.mkdir(exist_ok=True, parents=True)
    for path in HERE.glob("*.h"):
        shutil.copyfile(path, link / path.name)
    source = HERE / "channel.vive"
    window = HERE / "window.vive"
    frame = HERE / "frame.vive"
    config = HERE / "config.vive"
    return archive_exports(link, native, runtime, cc, "encoder_abi.h", "libvive_aac_encoder.a",
                           [(source, CHANNEL, (source,)), (window, WINDOW, (window,)), (frame, FRAME, (frame, runtime.parent / "std/ambient_f32.vive")),
                            (config, CONFIG, (config,))])
