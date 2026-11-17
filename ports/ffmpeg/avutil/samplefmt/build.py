"""Build the checked libavutil sample format operations and their C name table."""
from pathlib import Path

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
FORMAT = tuple("sample_" + name for name in ("info", "alt", "name_offset", "find", "format_text", "layout"))
BYTES = ("sample_disjoint", "sample_within", "sample_paint")
SAMPLES = ("sample_fill", "sample_copy", "sample_silence", "sample_alloc", "sample_alloc_array")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    table, = checked_tables(compiler, HERE / "names.vive")
    name, _, values = table
    (link / "sample_names.h").write_text(
        f"static const uint8_t {name}[] = {{" + ", ".join(map(str, values)) + "};\n")
    (link / "vive_samplefmt.h").write_bytes((HERE / "vive_samplefmt.h").read_bytes())
    samples = HERE / "samples.vive"
    groups = ((HERE / "format.vive", FORMAT, ()), (HERE / "bytes.vive", BYTES, ()),
              (samples, SAMPLES, (samples,)))
    return archive_exports(link, compiler, runtime, cc, "vive_samplefmt.h", "libvive_samplefmt.a", groups)
