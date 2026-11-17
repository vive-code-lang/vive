"""Install the MPEG-4 Part 2 encoder bitstream writers."""
from pathlib import Path
import shutil
import subprocess
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
CLOCK = ("mp4v_encoder_clock",)
TABLES = ("mp4v_fill_dc", "mp4v_fill_rl", "mp4v_fill_motion_codes")
HEADERS = ("mp4v_stuff", "mp4v_write_visual", "mp4v_write_vol", "mp4v_write_picture")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_mp4v_write.h", "vive_mp4v_headers.h", "vive_mp4v_tables.h"):
        shutil.copyfile(HERE / name, out / name)
    for name in ("vive_core.h", "allocation.h"):
        shutil.copyfile(runtime / name, out / name)
    src = HERE / "headers.vive"
    with (out / "vive_mp4v_headers_local.h").open("wb") as out_header:
        out_header.write(b'#include "vive_core.h"\n')
        names = [word for name in HEADERS for word in (name, "vive_" + name)]
        subprocess.run([compiler, "export-local", "--host-prototypes", src, *names,
                        "--trust-foreign-module", src], stdout=out_header, check=True)
    return archive_exports(out, compiler, runtime, cc, "vive_mp4v_write.h", "libvive_mp4v_write.a",
                           [(src, CLOCK, (src,)), (HERE / "tables.vive", TABLES, ())])
