"""Build VP3/Theora/VP4 fragment geometry, quantizers, coding modes and motion vectors."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

modules = {
    "layout": ("vp3_fragment_map", "vp3_dequantizer"),
    "runs": ("vp3_qindices",),
    "blocks": ("vp3_superblocks", "vp3_modes"),
    "motion": ("vp3_vectors",),
    "frame": ("vp3_frame",),
    "context": ("vp3_decoder_init", "vp3_codec_defaults", "vp3_static_codebooks", "vp3_free_codebooks",
                "vp3_flush", "vp3_end", "vp3_sync"),
    "vp4": ("vp4_macroblocks",),
}
ROOTS = tuple(name for names in modules.values() for name in names)
groups = tuple((HERE / (module + ".vive"), names,
                (HERE / (module + ".vive"),) if module in {"blocks", "vp4", "frame", "context"} else ())
               for module, names in modules.items())
LIBRARY = NativeLibrary(HERE, "vp3_decoder_vive.h", "vp3_decoder_adapter.h", "VIVE_VP3_DECODER_LOCAL",
                        "libvive_vp3_decoder.a", groups,
                        host_headers=('vp3_layout.h', 'vp3_blocks.h', 'vp3_frame.h', 'vp3_lifetime.h', 'vp3_context.h', 'vp3_thread.h'))

library = LIBRARY.build


if __name__ == "__main__":
    LIBRARY.main(__doc__)
