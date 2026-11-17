from avformat.protocols.sftp.build import ROOTS, library
from . import Package


package=Package('url-sftp','avformat/protocols/sftp/ffmpeg.patch','libavformat/libssh',ROOTS,library,
                ('--enable-protocol=libssh',),caller_conditions=(('libavformat/libssh','CONFIG_LIBSSH_PROTOCOL'),))
