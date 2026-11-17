"""Build FFmpeg's shared JPEG 2000 component and Tier-1 model implementation."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

CORE = HERE.parents[3] / "core"
CONTEXT, GRID, TAGS, QUANT, COMPONENT = (
    HERE / f"{name}.vive" for name in ("context", "grid", "tags", "quantization", "component")
)
GROUPS = (
    (CONTEXT, ("j2k_context_tables", "j2k_lookup_significance", "j2k_lookup_sign",
               "j2k_refinement_context", "j2k_termination", "j2k_set_significant"), ()),
    (GRID, ("j2k_ceil_div", "j2k_ceil_shift"), ()),
    (TAGS, ("j2k_clear_tree",), (TAGS,)),
    (COMPONENT, ("j2k_component", "j2k_component_finish"),
     (COMPONENT, TAGS, QUANT, CORE / "std/ambient_f32.vive", CORE / "std/ambient_f64.vive")),
)
ROOTS = tuple(name for _, group, _ in GROUPS for name in group)
NATIVE = NativeLibrary(HERE, "j2k_geometry.h", "j2k_geometry_adapter.h",
                       "VIVE_J2K_GEOMETRY_LOCAL", "libvive_j2k_geometry.a", GROUPS)

if __name__ == "__main__":
    NATIVE.main(__doc__)
