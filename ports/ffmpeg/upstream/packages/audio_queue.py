"""Sample timestamps and encoder delay shared by audio encoders."""
from avcodec.audio_queue.build import ROOTS, library
from . import Package

package = Package("audio-queue", "avcodec/audio_queue/ffmpeg.patch", "libavcodec/audio_frame_queue", ROOTS, library,
                  native_options=("--enable-encoder=aac",),
                  caller_conditions=(("libavcodec/audio_frame_queue", "CONFIG_AUDIO_FRAME_QUEUE"),))
