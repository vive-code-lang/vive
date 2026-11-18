"""Build the phase and frequency estimator used by timestamped devices."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
NAMES = ("timefilter_init", "timefilter_reset", "timefilter_update", "timefilter_eval")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_timefilter.h", out / "vive_timefilter.h")
    module = HERE / "clock.vive"
    return archive_exports(out, native, runtime, cc, "vive_timefilter.h", "libvive_timefilter.a",
                           [(module, NAMES, (module,))])
