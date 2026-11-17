from avfilter.threads.build import FILTER, FLAGS, JOB, POOL, library
from . import Package, external_archive

package = Package("filter-threads", "avfilter/threads/ffmpeg.patch", "libavfilter/avfilter", FILTER,
                  external_archive(library), FLAGS,
                  additional_callers=(("libavfilter/avfiltergraph",("filter_graph_prepare",)),
                                      ("libavfilter/pthread",(*POOL, JOB))),
                  caller_conditions=(("libavfilter/pthread","HAVE_THREADS"),),
                  caller_features=(("libavfilter/avfiltergraph","!HAVE_THREADS",("filter_graph_offline",)),))
