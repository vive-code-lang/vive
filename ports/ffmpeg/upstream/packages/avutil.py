"""Public libavutil arithmetic and overlapping backpointer copies."""
from avutil.backptr.build import build as backptr_archive
from avutil.rational.build import MODULES, library as rational_archive
from . import Package, roots


def backptr(link, compiler, cc, runtime):
    return backptr_archive(link, compiler, cc)


packages = (
    Package("rational", "avutil/rational/ffmpeg.patch", "libavutil/rational",
            roots(MODULES), rational_archive, ()),
    Package("backptr", "avutil/backptr/ffmpeg.patch", "libavutil/mem",
            ("av_backptr",), backptr, ()),
)
