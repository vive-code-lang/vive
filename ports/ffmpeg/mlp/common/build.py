"""Link MLP and TrueHD checksums and major-sync headers into FFmpeg."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
SUMS = ("mlp_checksum16", "mlp_checksum8", "mlp_restart_checksum", "mlp_parity")
HEADER = ("mlp_major",)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("mlp_common.h", "checksum_adapter.h", "major_adapter.h"):
        target = header if header == "mlp_common.h" else "mlp_" + header
        copyfile(HERE / header, out / target)
    groups = ((HERE / "checksum.vive", SUMS, ()), (HERE / "major.vive", HEADER, ()))
    return archive_exports(out, compiler, runtime, cc, "mlp_common.h", "libvive_mlp_common.a", groups)
