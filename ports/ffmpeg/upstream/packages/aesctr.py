"""Checked AES-CTR packet streaming for MP4 Common Encryption."""
from avutil.aes_ctr.build import ROOTS, library
from . import Package

package = Package("aesctr", "avutil/aes_ctr/ffmpeg.patch", "libavutil/aes_ctr", ROOTS, library)
