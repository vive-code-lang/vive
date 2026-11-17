"""Build the Surface workers called by libavutil's AVBPrint API."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports


HERE = Path(__file__).resolve().parent
STORAGE = ("bp_fill_span", "bp_copy_span", "bp_move_span", "bp_init", "bp_chars", "bp_append",
           "bp_buffer", "bp_clear", "bp_finish")
FORMAT = ("bp_format", "bp_strftime")
ESCAPE = ("bp_escape", "bp_escape_string")
ROOTS = STORAGE + FORMAT + ESCAPE


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_av_bprint.h", "bprint_adapter.h", "bprint_format_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "overlap_view.h", out / "vive_bprint_overlap.h")
    storage, formatting, escape = (HERE / (name + ".vive") for name in ("storage", "format", "escape"))
    return archive_exports(out, compiler, runtime, cc, "vive_av_bprint.h", "libvive_bprint.a",
                           [(storage, STORAGE, (storage,)),
                            (formatting, FORMAT, (storage, formatting)),
                            (escape, ESCAPE, (storage, escape))])
