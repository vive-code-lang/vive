"""Build Surface inspection of MXF elementary-stream packet headers."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avutil.local_exports import NativeLibrary

ROOTS = {
    "intraframe.vive": ("mxfi_prores", "mxfi_dnxhd", "mxfi_dv", "mxfi_jpeg2000"),
    "mpeg2.vive": ("mxfi_mpeg2",),
    "ffv1.vive": ("mxfi_ffv1",),
    "avc.vive": ("mxfi_sps", "mxfi_slice", "mxfi_avc"),
}
class InspectLibrary(NativeLibrary):
    def build(self, out, core, native, cc, local_exports=True, *, flags=()):
        out.mkdir(parents=True, exist_ok=True)
        copyfile(HERE.parents[2] / "bitstream/state.h", out / "vive_ff_bitstream_state.h")
        return super().build(out, core, native, cc, local_exports, flags=flags)


LIBRARY = InspectLibrary(
    HERE, "mxf_inspect.h", "mxf_inspect_adapter.h", "VIVE_MXF_INSPECT_LOCAL", "libvive_mxf_inspect.a",
    tuple((HERE / source, roots, (HERE / source,)) for source, roots in ROOTS.items()),
    host_headers=("mxf_inspect_entries.h",),
)

if __name__ == "__main__":
    LIBRARY.main(__doc__)
