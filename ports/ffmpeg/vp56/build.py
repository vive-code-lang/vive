"""Build VP5/VP6 shared picture, model and prediction procedures."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import NativeLibrary

def group(module, names, foreign=()):
    return HERE / (module + ".vive"), names, tuple(HERE / (name + ".vive") for name in foreign)


groups = (
    group("dequant", ("vp56_dequant",)),
    group("context", ("vp56_context_init", "vp56_context_close"), ("context", "descriptors")),
    group("plane", ("vp56_run_plane",), ("plane", "render", "models", "pictures")),
    group("probabilities", ("vp56_update_mb_types",), ("probabilities",)),
    group("motion", ("vp56_decode_motion", "vp56_conceal_motion", "vp56_predict_dc"), ("motion",)),
    group("predictors", ("vp56_vector_predictors",)),
    group("frame", ("vp56_decode_frame",), ("frame", "intake", "pictures", "grid")),
)
ROOTS = tuple(name for _, names, _ in groups for name in names)
LIBRARY = NativeLibrary(HERE, "vp56_vive.h", "vp56_adapter.h", "VIVE_VP56_LOCAL",
                        "libvive_vp56.a", groups,
                        host_headers=('vp56_layout.h', 'vp56_frame.h', 'vp56_worker.h', 'vp56_motion.h', 'vp56_context.h'))

library = LIBRARY.build


if __name__ == "__main__":
    LIBRARY.main(__doc__)
