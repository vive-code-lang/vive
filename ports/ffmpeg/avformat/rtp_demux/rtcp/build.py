"""Install the RTCP report and feedback implementation in the RTP demuxer."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
ROOTS = ("rtp_rx_rtcp_parse", "rtp_rx_rtcp_report", "rtp_rx_rtcp_feedback", "rtp_rx_rtcp_punch")


def prepare(out):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_rtp_rx_rtcp.h", "rtp_rx_rtcp_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "reports.vive"
    return [(source, ROOTS, (source,))]
