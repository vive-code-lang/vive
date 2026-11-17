from avformat.protocols.smb.build import ROOTS, library
from . import Package


package=Package('url-smb','avformat/protocols/smb/ffmpeg.patch','libavformat/libsmbclient',ROOTS,library,
                ('--enable-protocol=libsmbclient',),caller_conditions=(('libavformat/libsmbclient','CONFIG_LIBSMBCLIENT_PROTOCOL'),))
