from avfilter.movie_source.build import FILTERS, ROOTS, library
from . import Package, roots

package = Package(feature="movie-source", patch="avfilter/movie_source/ffmpeg.patch",
                  caller="libavfilter/src_movie", roots=roots(ROOTS), library=library,
                  native_options=(FILTERS,))
