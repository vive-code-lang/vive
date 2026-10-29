from scc.build import CALLERS, OPTIONS, library
from . import Package

package = Package(
    feature='scc',
    patch='scc/ffmpeg.patch',
    caller='libavformat/sccdec',
    roots=CALLERS['libavformat/sccdec'],
    library=library,
    native_options=OPTIONS,
    additional_callers=(('libavformat/sccenc', CALLERS['libavformat/sccenc']),),
)
