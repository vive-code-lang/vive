"""JPEG 2000 packet headers, tag trees and progression orders."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACKET = HERE / "packet.vive"
PROGRESSION = HERE / "progression.vive"
GROUPS = (
    (PACKET, ("j2ke_packet",), (PACKET,)),
    (PROGRESSION, ("j2ke_packets",), (PROGRESSION,)),
)
