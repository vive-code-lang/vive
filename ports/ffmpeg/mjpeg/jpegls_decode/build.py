"""Build the checked JPEG-LS picture and component readers."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from mjpeg.jpegls_decode.entropy.build import GROUPS as ENTROPY

HERE = Path(__file__).resolve().parent
OUTPUT = ("jls_color_row", "jls_normalize_row")
PICTURE = ("jls_picture",)
ROWS = ("jls_decode_line",)
LSE = ("jls_lse_marker",)
ROOTS = (*PICTURE, *OUTPUT, *ROWS, *LSE, *(name for group in ENTROPY.values() for name in group))


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    headers = ("jpegls_decode.h", "jls_picture_adapter.h", "rows/jls_line_vive.h",
               "rows/jls_line_adapter.h", "lse/lse_vive.h", "lse/lse_adapter.h",
               "entropy/jls_entropy.h", "entropy/jls_entropy_adapter.h")
    for name in headers:
        shutil.copyfile(HERE / name, link / Path(name).name)
    picture = HERE / "picture.vive"
    line = HERE / "rows/line.vive"
    marker = HERE / "lse/marker.vive"
    groups = ((HERE / "output.vive", OUTPUT, ()), (picture, PICTURE, (picture,)),
              (line, ROWS, (line,)), (marker, LSE, (marker,)),
              *((HERE / "entropy" / source, names,
                 (HERE / "entropy" / source,) if source == "code.vive" else ())
                for source, names in ENTROPY.items()))
    return archive_exports(link, compiler, runtime, cc, "jpegls_decode.h",
                           "libvive_jpegls_decode.a", groups)
