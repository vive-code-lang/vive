"""Build the public libavutil tokenizers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_token_delimiters", "ff_av_get_token", "ff_av_strtok")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_token.h", "token_adapter.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, "vive_token.h", "libvive_tokens.a",
                           [(HERE / "token.vive", ROOTS, ())])
