"""Build the public stereo metadata API and its permanent native string storage."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from avutil.name_catalog import catalog_header

HERE = Path(__file__).resolve().parent
NAMES = {"stereo_name": "av_catalog_offset", "stereo_from_name": "av_catalog_prefix"}
ROOTS = (*NAMES, "stereo_defaults")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_stereo3d.h", "stereo3d_adapter.h"):
        copyfile(HERE / name, out / name)
    (out / "stereo3d_catalog.h").write_text(catalog_header(native, HERE / "names.vive", "stereo"))
    return archive_exports(out, native, runtime, cc, "vive_stereo3d.h", "libvive_stereo3d.a",
                           [(HERE.parent / "name_catalog.vive", tuple(NAMES), ()),
                            (HERE / "stereo.vive", ("stereo_defaults",), ())], procedures=NAMES)
