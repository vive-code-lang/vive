"""Render a two-input raw PCM graph through a registered FFmpeg executable."""
import subprocess


def render_pcm_graph(exe, pcm, paths, channels, graph, mux, threads, *, auto=True):
    args = [exe, "-nostats", "-nostdin", "-hide_banner", "-loglevel", "info",
            "-filter_complex_threads", str(threads)]
    if not auto:
        args.append("-noauto_conversion_filters")
    for path in paths:
        args += ["-f", pcm, "-ar", "48000", "-ac", str(channels), "-i", path]
    return subprocess.run([*args, "-filter_complex", graph, "-map", "[out]",
                           "-c:a", "pcm_" + pcm, "-f", mux, "pipe:1"], capture_output=True)


def render_pcm(exe, data, pcm, rate, channels, graph, mux, *, threads=1, auto=True):
    """Run a single-stream filter between raw PCM input and the selected muxer."""
    args = [exe, "-nostdin", "-nostats", "-v", "error", "-filter_threads", str(threads)]
    if not auto:
        args.append("-noauto_conversion_filters")
    return subprocess.run([*args, "-f", pcm, "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_" + pcm, "-f", mux, "pipe:1"],
                          input=data, capture_output=True)
