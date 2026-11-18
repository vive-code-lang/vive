"""Build the HLS master and media playlist parser."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hls_manifest_parse",)


def library(out, native, cc, runtime):
    source = HERE / "manifest.vive"
    return archive_exports(out, native, runtime, cc, "vive_hls_manifest.h",
                           "libvive_hls_manifest.a", [(source, ROOTS, (source,))],
                           headers=HERE.glob("*.h"))
