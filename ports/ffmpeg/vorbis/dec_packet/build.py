"""Checked packet synthesis and registered Vorbis frame delivery."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
GROUPS = [(path, ("vdp_" + path.stem,), (path,))
          for path in (HERE / "audio.vive", HERE / "frame.vive")]
HEADERS = (HERE / "vorbis_dec_packet_abi.h", HERE / "vorbis_dec_packet.h")
