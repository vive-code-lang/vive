"""Build the shared H.26x SEI wire syntax and payload descriptors."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
EXT = ("csei_extension_length",)
MESSAGES = ("csei_message", "csei_list")
PAYLOADS = tuple("csei_"+name for name in (
    "filler", "registered", "unregistered", "packing", "hash", "mastering", "light",
    "transfer", "ambient", "grain", "orientation", "frame_field"))
ROOTS = EXT + MESSAGES + PAYLOADS


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_cbs_sei_syntax.h"
    for filename in (header, "cbs_sei_syntax_adapter.h", "cbs_sei_syntax_template.h"):
        copyfile(HERE / filename, out / filename)
    copyfile(HERE / "members.inc", out / "cbs_sei_syntax_members.inc")
    msgs = HERE / "messages.vive"
    payloads = HERE / "payloads.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_cbs_sei_syntax.a", (
        (HERE / "extension.vive", EXT, ()),
        (msgs, MESSAGES, (msgs,)),
        (payloads, PAYLOADS, (payloads, HERE / "fields.vive")),
    ))
