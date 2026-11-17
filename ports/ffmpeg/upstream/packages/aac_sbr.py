from aac.sbr.build import HEADER, PS, library
from . import Package

package = Package('aac-sbr', 'aac/sbr/ffmpeg.patch', 'libavcodec/aacps_common', PS, library,
                  ('--enable-decoder=aac,aac_fixed',),
                  additional_callers=(('libavcodec/aacsbr', HEADER), ('libavcodec/aacsbr_fixed', HEADER)),
                  caller_conditions=(('libavcodec/aacsbr', 'CONFIG_AAC_DECODER'),
                                     ('libavcodec/aacsbr_fixed', 'CONFIG_AAC_FIXED_DECODER')))
