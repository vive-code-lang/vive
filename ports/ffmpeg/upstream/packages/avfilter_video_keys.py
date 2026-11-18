"""Packed RGB and planar YUV chroma selection."""
from avfilter.color_keys.build import FILTER, ROOTS, library
from . import Package

bridge = tuple(name for roots in ROOTS.values() for name in roots if name != "key_chroma_color")
package = Package(feature="video-keys", patch="avfilter/color_keys/ffmpeg.patch",
                  caller="libavfilter/vf_colorkey", roots=(), library=library,
                  additional_callers=(("libavfilter/vf_chromakey", ("key_chroma_color",)),
                                      ("libavfilter/vive_video_keys", (*bridge, "key_rows_within"))),
                  caller_conditions=(("libavfilter/vf_colorkey", ("CONFIG_COLORKEY_FILTER", "CONFIG_COLORHOLD_FILTER")),
                                     ("libavfilter/vf_chromakey", ("CONFIG_CHROMAKEY_FILTER", "CONFIG_CHROMAHOLD_FILTER"))),
                  native_options=(FILTER,))
