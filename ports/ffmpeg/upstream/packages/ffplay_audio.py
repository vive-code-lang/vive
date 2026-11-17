"""Register the FFplay audio filter graph, queue producer and device negotiation."""
from play.upstream.audio.build import library
from . import Package

# The format comparator is a private call inside the exported audio thread.
package = Package("ffplay-audio", "play/upstream/audio/ffmpeg.patch", "fftools/ffplay",
                  ("ffplay_audio_filters", "ffplay_audio_thread", "ffplay_audio_device"), library)
