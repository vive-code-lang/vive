from pathlib import Path

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avfilter/video_waveform"
MODULES = {
    "project": ("waveform_lowpass", "waveform_tint", "waveform_components", "waveform_fill"),
    "envelope": ("waveform_peak_init", "waveform_envelope"),
    "graticule": ("waveform_graticule",),
    "flow": ("waveform_formats", "waveform_model", "waveform_dimensions", "waveform_slice", "waveform_frame"),
}
ROOTS = tuple(root for names in MODULES.values() for root in names)


def library(out, native, cc, runtime):
    groups = [(HERE / (stem + ".vive"), roots, True) for stem, roots in MODULES.items()]
    return archive_exports(out, native, runtime, cc, "vive_waveform.h", "libvive_waveform.a",
                           groups, headers=(HERE / "waveform_adapter.h",), generated_header=True)


package = Package("waveform", "avfilter/video_waveform/ffmpeg.patch",
                  "libavfilter/vf_waveform", ROOTS, library, ("--enable-filter=waveform",))
