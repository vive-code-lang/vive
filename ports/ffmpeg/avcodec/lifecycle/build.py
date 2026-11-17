"""Compile checked codec state operations against FFmpeg's field services."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
STATE = ("clife_is_open", "clife_receive", "clife_flush", "clife_free_subtitle", "clife_close")
OPEN = ("copen_open", "copen_bitrate")
ROOTS = STATE + OPEN


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_codec_lifecycle.h", link / "vive_codec_lifecycle.h")
    records = list(checked_tables(compiler, HERE / "registration.vive"))
    labels = [f"#define CO_{key[8:].upper()} {c_string(data)}" for key, _, data in records if key.startswith("message_")]
    cases = [f"case AV_CODEC_ID_{key[16:].upper()}:" for key, _, _ in records if key.startswith("keep_dimensions_")]
    labels += ["static int co_keep_dimensions(enum AVCodecID id) {", "    switch (id) {", *cases,
               "        return 1;", "    default: return 0;", "    }", "}"]
    (link / "codec_lifecycle_registry.h").write_text("\n".join(labels) + "\n")
    groups = [(HERE / name, roots, (HERE / name,))
              for name, roots in (("state.vive", STATE), ("open.vive", OPEN))]
    return archive_exports(link, compiler, runtime, cc, "vive_codec_lifecycle.h", "libvive_codec_lifecycle.a",
                           groups)
