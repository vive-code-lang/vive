"""Install the session-description handlers for AVC over RTP."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
ROOTS = ("rtp_avc_sdp_line", "rtp_avc_fmtp", "rtp_avc_sprop", "rtp_avc_append_set",
         "rtp_avc_framesize", "rtp_avc_sdp_close")


def prepare(out):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_rtp_avc_sdp.h", "rtp_avc_sdp.h"):
        copyfile(HERE / name, out / name)
    module = HERE / "sdp.vive"
    return [(module, ROOTS, (module,))]
