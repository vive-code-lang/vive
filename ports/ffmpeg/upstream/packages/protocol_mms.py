from avformat.protocols.mms.build import ASF, HTTP, TCP, library
from . import Package


package = Package('url-mms', 'avformat/protocols/mms/ffmpeg.patch', 'libavformat/mms', ASF, library,
                  ('--enable-network', '--enable-protocol=mmsh,mmst'),
                  additional_callers=(('libavformat/mmsh', HTTP), ('libavformat/mmst', TCP + ('url_mms_copy',))),
                  caller_conditions=(('libavformat/mms', 'CONFIG_MMSH_PROTOCOL'),
                                     ('libavformat/mms', 'CONFIG_MMST_PROTOCOL'),
                                     ('libavformat/mmsh', 'CONFIG_MMSH_PROTOCOL'),
                                     ('libavformat/mmst', 'CONFIG_MMST_PROTOCOL')))
