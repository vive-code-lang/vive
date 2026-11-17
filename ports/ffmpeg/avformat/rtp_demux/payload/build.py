"""Install RTP sequence validation, timestamps and regular-packet parsing."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
ROOTS = ("rtp_rx_init_statistics", "rtp_rx_jitter", "rtp_rx_finalize", "rtp_rx_raw", "rtp_rx_parse_internal")


def prepare(out):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_rtp_rx_payload.h", "rtp_rx_payload_adapter.h"):
        copyfile(HERE / name, out / name)
    module = HERE / "packet.vive"
    return [(module, ROOTS, (module,))]
