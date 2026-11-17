"""Stream, decoder, graph, queue and display workers in upstream FFplay."""
from play.upstream.application import build as application
from play.upstream.decoder import build as decoder
from play.upstream.display import build as display
from play.upstream.filtergraph import build as filtergraph
from play.upstream.queues import build as queues
from play.upstream.reader import build as reader
from play.upstream.renderer import build as renderer
from play.upstream.session import build as session
from play.upstream.video import build as video
from . import Package

packages = (
    Package("ffplay-application", "play/upstream/application/ffmpeg.patch", "fftools/ffplay",
            application.ROOTS, application.library, native_patches=("help.patch",)),
    Package("ffplay-renderer", "play/upstream/renderer/ffmpeg.patch", "fftools/ffplay_renderer",
            renderer.ROOTS, renderer.library,
            configured_roots=tuple(("HAVE_FFPLAY_VULKAN_RENDERER", root) for root in renderer.VULKAN_ROOTS),
            caller_conditions=(("fftools/ffplay_renderer", "CONFIG_FFPLAY"),)),
    Package("ffplay-queues", "play/upstream/queues/ffmpeg.patch", "fftools/ffplay",
            queues.PROCS, queues.library),
    Package("ffplay-decoder", "play/upstream/decoder/ffmpeg.patch", "fftools/ffplay",
            decoder.PROCS, decoder.library),
    Package("ffplay-display", "play/upstream/display/ffmpeg.patch", "fftools/ffplay",
            display.PROCS, display.library),
    Package("ffplay-reader", "play/upstream/reader/ffmpeg.patch", "fftools/ffplay",
            reader.ROOTS, reader.library),
    Package("ffplay-session", "play/upstream/session/ffmpeg.patch", "fftools/ffplay",
            session.ROOTS, session.library),
    Package("ffplay-filtergraph", "play/upstream/filtergraph/ffmpeg.patch", "fftools/ffplay",
            filtergraph.PROCS, filtergraph.library),
    Package("ffplay-video", "play/upstream/video/ffmpeg.patch", "fftools/ffplay",
            video.PROCS, video.library),
)
