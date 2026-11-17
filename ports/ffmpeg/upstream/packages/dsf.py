from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "dsf"
ROOTS = ("dsf_probe","dsf_header","dsf_packet")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "dsf_exports.h"
    copyfile(HERE / header, out / header)
    copyfile(HERE / "registered.h", out / "dsf_registered.h")
    source = HERE / "format.vive"
    return archive_exports(out,native,runtime,cc,header,"libvive_dsf.a",((source,ROOTS,(source,)),))


package = Package("dsf","dsf/ffmpeg.patch","libavformat/dsfdec",ROOTS,library,
                  ("--enable-demuxer=dsf","--enable-decoder=dsd_lsbf_planar,dsd_msbf_planar",
                   "--enable-encoder=pcm_f32le","--enable-muxer=pcm_f32le,framecrc","--enable-filter=aresample"))
