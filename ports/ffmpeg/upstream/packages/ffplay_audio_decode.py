"""Checked audio frame selection and clock correction in the SDL player."""
from play.upstream.audio_decode.build import library
from . import Package

package = Package("ffplay-audio-decode", "play/upstream/audio_decode/ffmpeg.patch",
                  "fftools/ffplay", ("play_audio_decode_frame",), library)
