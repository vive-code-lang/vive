"""Build the PulseAudio context and asynchronous device-list workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
HERE=Path(__file__).resolve().parent
NAMES=("pctx_state","pctx_connect","pctx_disconnect","pctx_query")


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    copyfile(HERE/"vive_pctx.h",out/"vive_pctx.h")
    source=HERE/"query.vive"
    return archive_exports(out,native,runtime,cc,"vive_pctx.h","libvive_pctx.a",[(source,NAMES,(source,))])
