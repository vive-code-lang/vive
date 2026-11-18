"""Register the FFplay main event loop, input actions and seek controls."""
from play.upstream.events.build import library
from . import Package

package = Package("ffplay-events", "play/upstream/events/ffmpeg.patch", "fftools/ffplay",
                  ("play_event_run", "play_event_seek", "play_event_pause_clock", "play_event_step",
                   "play_event_dimension"), library,
                  configured_roots=(("CONFIG_LIBVIVE_FFPLAY_PLAYBACK", "play_event_display"),))
