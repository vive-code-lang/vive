from vp9.encode_device.build import VAAPI, QSV_SETUP, QSV_READBACK, QSV_COMMON, library
from . import Package

VA = "libavcodec/vaapi_encode_vp9"
QSV_CODEC = "libavcodec/qsvenc_vp9"
QSV = "libavcodec/qsvenc"
package = Package("vp9-encode-device", "vp9/encode_device/ffmpeg.patch", VA, VAAPI, library,
                  ("--enable-encoder=vp9_vaapi,vp9_qsv",),
                  additional_callers=((QSV_CODEC, (QSV_SETUP,)), (QSV, (QSV_READBACK, *QSV_COMMON))),
                  caller_conditions=((VA, "CONFIG_VP9_VAAPI_ENCODER"), (QSV, "CONFIG_VP9_QSV_ENCODER"),
                                     (QSV_CODEC, "CONFIG_VP9_QSV_ENCODER")))
