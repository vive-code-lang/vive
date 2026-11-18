from avformat.protocols.rtmp.encryption.build import DH, DIGEST, KEYS, TRANSPORT, library
from . import Package


package = Package(feature='rtmpe', patch='avformat/protocols/rtmp/encryption/ffmpeg.patch', caller='libavformat/rtmpdigest',
                  roots=DIGEST, library=library, native_options=('--enable-network', '--enable-protocol=rtmp,rtmpe,rtmpte'),
                  additional_callers=(('libavformat/rtmpdh', DH), ('libavformat/rtmpcrypt', (*KEYS, *TRANSPORT))),
                  caller_conditions=(('libavformat/rtmpdh', 'CONFIG_FFRTMPCRYPT_PROTOCOL'),
                                       ('libavformat/rtmpcrypt', 'CONFIG_FFRTMPCRYPT_PROTOCOL')))
