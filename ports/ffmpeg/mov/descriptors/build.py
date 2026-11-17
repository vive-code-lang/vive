"""Install MPEG-4 object type mappings and checked elementary-stream descriptor readers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
DESCRIPTORS = tuple("mp4_desc_" + name for name in ("length", "descriptor", "elementary", "decoder"))
ESDS = ("mp4_desc_esds",)


def library(out, native, cc, runtime):
    include = out / "mp4_descriptors"
    include.mkdir(parents=True, exist_ok=True)
    for name in ("abi.h", "context.h", "host.h", "esds_host.h"):
        copyfile(HERE / name, include / name)
    _, _, values = next(checked_tables(native, HERE / "objects.vive"))
    rows = bytes(values)
    mapped = ["const AVCodecTag ff_mp4_obj_type[] = {"]
    while rows:
        codec, rest = rows.split(b"\0", 1)
        mapped.append(f"    {{ AV_CODEC_ID_{codec.decode()}, {rest[0]} }},")
        rows = rest[1:]
    (include / "objects.h").write_text("\n".join(mapped + ["    { AV_CODEC_ID_NONE, 0 }", "};", ""]))
    source = HERE / "descriptors.vive"
    return archive_exports(out, native, runtime, cc, "mp4_descriptors/abi.h", "libvive_mp4_descriptors.a",
                           [(source, DESCRIPTORS + ESDS, (source,))])
