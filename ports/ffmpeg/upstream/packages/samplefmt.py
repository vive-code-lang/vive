"""Registered libavutil sample formats, plane allocation, copies and silence."""
from avutil.samplefmt.build import BYTES, FORMAT, SAMPLES, library
from . import Package

package = Package("samplefmt", "avutil/samplefmt/ffmpeg.patch", "libavutil/samplefmt",
                  FORMAT + BYTES + SAMPLES, library, ())
