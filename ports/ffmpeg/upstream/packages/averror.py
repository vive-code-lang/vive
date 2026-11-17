"""FFmpeg diagnostic text and bounded public error formatting."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/errors"


def catalog(compiler):
    entries, messages, offsets = [], [], {}
    size = 0
    catalogs = {name: bytes(values) for name, _, values in checked_tables(compiler, HERE / "catalog.vive")}
    for name, system in (("av_errors", False), ("system_errors", True)):
        if system:
            entries.append("#if !HAVE_STRERROR_R")
            messages.append("#if !HAVE_STRERROR_R")
        fields = catalogs[name].split(b"\0")[:-1]
        for identifier, text in zip(fields[::2], fields[1::2]):
            if text not in offsets:
                offsets[text] = size
                messages.append("    " + c_string(text + b"\0"))
                size += len(text) + 1
            key = identifier.decode()
            code = f"AVERROR({key})" if system else f"AVERROR_{key}"
            entries.append(f"    {{(uint32_t){code}, {offsets[text]}, {len(text)}}},")
        if system:
            entries.append("#endif")
            messages.append("#endif")
    return "\n".join(("static const char error_messages[] =", *messages, ";",
                      "static const uint32_t error_entries[][3] = {", *entries, "};", ""))


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_errors.h"
    shutil.copyfile(HERE / header, link / header)
    (link / "vive_error_catalog.h").write_text(catalog(compiler))
    source = HERE / "format.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_averror.a",
                           ((source, ("averror_render", "averror_fallback"), (source,)),))


package = Package("averror", "avutil/errors/ffmpeg.patch", "libavutil/error", ("averror_render",), library, ())
