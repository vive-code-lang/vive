from aac.sbr.build import BANDS, GRID, HEADER, LEVELS, PS, library
from . import Package

package = Package('aac-sbr', 'aac/sbr/ffmpeg.patch', 'libavcodec/aacps_common', PS, library,
                  ('--enable-decoder=aac,aac_fixed',),
                  additional_callers=(('libavcodec/aacsbr', (*HEADER, *GRID, *LEVELS, *BANDS, 'aac_sbr_extension_float', 'aac_sbr_usac')),
                                      ('libavcodec/aacsbr_fixed', (*HEADER, *GRID, *LEVELS, *BANDS, 'aac_sbr_extension_fixed'))),
                  caller_conditions=(('libavcodec/aacsbr', 'CONFIG_AAC_DECODER'),
                                     ('libavcodec/aacsbr_fixed', 'CONFIG_AAC_FIXED_DECODER')))
