from avformat.protocols.registry.build import HERE, LIBRARY, ROOTS, library
from upstream.registered_client import compare_public_client
from . import Package


package = Package('url-registry', 'avformat/protocols/registry/ffmpeg.patch', 'libavformat/protocols', ROOTS, library,
                  co_compiled=(('libavformat/protocols', LIBRARY),),
                  focused=compare_public_client(HERE / 'observe.c'))
