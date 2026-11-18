from avfilter.video_quality.identity.build import FILTERS, identity
from . import Package

package = Package(feature=identity.feature, patch=f'avfilter/{identity.directory}/ffmpeg.patch',
                  caller='libavfilter/vf_identity', roots=identity.roots, library=identity.library,
                  native_options=(FILTERS,))
