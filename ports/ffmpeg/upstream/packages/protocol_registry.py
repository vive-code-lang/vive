from avformat.protocols.registry.build import HERE, LIBRARY, ROOTS, library
from upstream.registered_client import FixedClient
from . import Package


observer = FixedClient("url-registry", HERE / "observe.c")
package = Package(observer.feature, 'avformat/protocols/registry/ffmpeg.patch', 'libavformat/protocols', ROOTS, library,
                  co_compiled=(('libavformat/protocols', LIBRARY),),
                  observer=observer)
