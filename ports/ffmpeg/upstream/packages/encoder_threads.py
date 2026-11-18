from avcodec.encoder_threads.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("encoder-threads", "avcodec/encoder_threads/ffmpeg.patch", "libavcodec/frame_thread_encoder",
                  roots(ROOTS), external_archive(library), FLAGS,
                  caller_conditions=(("libavcodec/frame_thread_encoder","CONFIG_FRAME_THREAD_ENCODER"),))
