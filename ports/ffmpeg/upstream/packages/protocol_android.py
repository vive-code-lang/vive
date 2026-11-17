from avformat.protocols.android.build import ROOTS, library
from . import Package


package = Package('url-android', 'avformat/protocols/android/ffmpeg.patch', 'libavformat/file',
                  (), library, ('--enable-protocol=android_content',),
                  configured_roots=tuple(('CONFIG_ANDROID_CONTENT_PROTOCOL',root) for root in ROOTS))
