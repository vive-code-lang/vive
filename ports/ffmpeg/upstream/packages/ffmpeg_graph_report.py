"""Checked execution graph reporting in the ffmpeg command."""
from fftools.command_package import command_package

package = command_package("graph_report", "graph/graphprint", {
    "document": ("ffmpeg_graph_fragment", "ffmpeg_graph_document",),
    "identifier": ("ffmpeg_graph_identifier",),
    "media": ("ffmpeg_graph_device", "ffmpeg_graph_link",),
    "topology": ("ffmpeg_graph_topology",),
    "streams": ("ffmpeg_graph_streams",),
})
