"""Build the RIFF audio format worker used by WAV, W64, AVI, ASF, MOV and Matroska."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
READ = ("waveformat_codec_id", "waveformat_read", "waveformat_xma_channels")
WRITE = ("wavefmt_write_header",)


def library(out, native, cc, runtime):
    directory = out / "waveformat"
    directory.mkdir(parents=True, exist_ok=True)
    for stem in ("read", "write"):
        for kind in ("host", "abi"):
            name = f"{stem}_{kind}.h"
            copyfile(HERE / name, directory / name)
    (directory / "abi.h").write_text('#include "read_abi.h"\n#include "write_abi.h"\n')
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"),))
              for name, roots in (("read", READ), ("write", WRITE))]
    return archive_exports(out, native, runtime, cc, "waveformat/abi.h", "libvive_waveformat.a", groups)
