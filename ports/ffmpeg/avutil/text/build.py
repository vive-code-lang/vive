"""Build the public libavutil tokenizers."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_token_delimiters", "ff_av_get_token", "ff_av_strtok")


def library(out, compiler, cc, runtime):
    return archive_exports(out, compiler, runtime, cc, "vive_token.h", "libvive_tokens.a",
                           [(HERE / "token.vive", ROOTS, ())],
                           headers=(HERE / name for name in ("vive_token.h", "token_adapter.h")))
