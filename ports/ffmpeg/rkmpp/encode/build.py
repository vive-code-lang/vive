"""Build the Rockchip MPP encoder session and its input/output workers."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
SESSION = ("rke_open", "rke_close", "rke_flush")
ROOTS = (*SESSION, "rke_receive", "rke_payload")


def library(out, compiler, cc, runtime):
    config, session, frame, packet = (HERE / f"{name}.vive" for name in ("config", "session", "frame", "packet"))
    return archive_exports(out, compiler, runtime, cc, "vive_rkmpp_encode.h", "libvive_rkmpp_encode.a",
                           ((session, SESSION, (config, session)),
                            (frame, ("rke_receive",), (config, frame, packet)),
                            (packet, ("rke_payload",), (packet,))),
                           headers=(HERE / "rke_host.h",), generated_header=True)

