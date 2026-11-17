"""Build checked filter graph thread selection and job dispatch."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

FILTER = ("filter_jobs_serial", "filter_bind_workers", "filter_worker_count")
GRAPH = ("filter_graph_prepare", "filter_graph_offline")
POOL = ("filter_pool_create", "filter_pool_free", "filter_pool_dispatch")
JOB = "filter_job_run"
FLAGS = ("--enable-filter=hflip,transpose,format,null,scale", "--enable-decoder=rawvideo,h264,mpeg2video,pgmyuv",
         "--enable-parser=h264,mpegvideo", "--enable-demuxer=rawvideo,h264,mpegvideo,image2", "--enable-muxer=framecrc,rawvideo")


def group(module, roots):
    source = HERE / (module + ".vive")
    return source, roots, (source,)


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(exist_ok=True, parents=True)
    header = "vive_filter_threads.h"
    for f in (header,"filter_job.h"):
        shutil.copyfile(HERE / f, out / f)
    groups = []
    for name, entries in (("filter",(group("filter",FILTER),)), ("graph",(group("graph",GRAPH),)),
                          ("pool",(group("pool",POOL),group("filter",(JOB,))))):
        adapter = out / ("filter_" + name + "_adapter.h")
        shutil.copyfile(HERE / adapter.name, adapter)
        if local_exports:
            embed_exports(adapter, native, core / "runtime", "VIVE_FILTER_"+name.upper()+"_LOCAL", header, entries)
        groups.extend(entries)
    return archive_exports(out, native, core / "runtime", cc, header, "libvive_filter_threads.a", groups, cflags)


if __name__ == "__main__":
    a = annexb_build.options(HERE,__doc__)
    annexb_build.registered(a,HERE,FLAGS,library,feature="filter-threads",version3=False)
