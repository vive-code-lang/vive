"""Install the shared DSD FIR and the four packet-layout registrations."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FIR = ("dsd_fir_tables", "dsd_translate", "dsd_in_place")
DECODE = ("dsd_initialize", "dsd_open", "dsd_frame", "dsd_channel_layout")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for source,target in (("dsd_checked.h","dsd_checked.h"), ("translate_adapter.h","dsd_translate_adapter.h"),
                          ("codec_adapter.h","dsd_codec_adapter.h")):
        copyfile(HERE/source,out/target)
    s, c = HERE/"translate.vive", HERE/"decoder.vive"
    return archive_exports(out,native,runtime,cc,"dsd_checked.h","libvive_dsd.a",
                           ((s,FIR,(s,)),(c,DECODE,(c,))))
