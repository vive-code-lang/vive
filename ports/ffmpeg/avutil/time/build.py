"""Link the timestamp implementation through libavutil's public mathematics ABI."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("av_rescale_rnd", "av_rescale_q_rnd", "av_compare_ts", "av_compare_mod",
         "av_timestamp_add", "av_rescale_timestamp_delta")


def library(link, compiler, cc, runtime):
    groups = [(HERE / "time.vive", ROOTS, ()), (HERE.parent / "rational/reduce.vive", ("av_gcd",), ())]
    return archive_exports(link, compiler, runtime, cc, HERE / "time_api.h", "libvive_timestamps.a", groups)
