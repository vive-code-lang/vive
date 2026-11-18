"""Build JACK capture, period management and real-time interleaving."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
HERE=Path(__file__).resolve().parent
MODULES={"cycle":("jack_cycle_bytes","jack_channel","jack_process","jack_shutdown","jack_xrun"),
         "session":("jack_header","jack_read","jack_close")}


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    copyfile(HERE/"vive_vjack.h",out/"vive_vjack.h")
    sources=[(HERE/"cycle.vive",MODULES["cycle"],(HERE/"cycle.vive",)),
             (HERE/"session.vive",MODULES["session"],(HERE/"session.vive",HERE/"cycle.vive"))]
    return archive_exports(out,native,runtime,cc,"vive_vjack.h","libvive_vjack.a",sources)
