"""Packet ownership and the decode/drain protocol in the upstream FFplay process."""
from play.upstream.decoder import build as decoder
from play.upstream.display import build as display
from play.upstream.reader import build as reader
from play.upstream.queues import build as queues
from play.upstream.session import build as session
from . import Package

packages=(
    Package("ffplay-queues", "play/upstream/queues/ffmpeg.patch", "fftools/ffplay",
            queues.PROCS, queues.library, ()),
    Package("ffplay-decoder", "play/upstream/decoder/ffmpeg.patch", "fftools/ffplay",
            decoder.PROCS, decoder.library, ()),
    Package("ffplay-display", "play/upstream/display/ffmpeg.patch", "fftools/ffplay",
            display.PROCS, display.library, ()),
    Package("ffplay-reader", "play/upstream/reader/ffmpeg.patch", "fftools/ffplay",
            ("play_reader_run",), reader.library, ()),
    Package("ffplay-session", "play/upstream/session/ffmpeg.patch", "fftools/ffplay",
            session.ROOTS, session.library, ()),
)
