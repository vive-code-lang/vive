"""Checked packet queue, transform and bitstream sequencing for FFmpeg's Vorbis encoder."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
GROUPS = tuple((HERE / f"{name}.vive", (root,), (HERE / f"{name}.vive",))
               for name, root in (("audio", "vep_move"), ("packet", "vep_packet")))
HEADERS = (HERE / "vorbis_enc_packet.h", HERE / "vorbis_enc_packet_abi.h")
