"""JPEG 2000 encoder Tier-1 coefficient passes and distortion."""
from pathlib import Path

SOURCE = Path(__file__).with_name("codeblock.vive")
ROOTS = ("j2ke_codeblock",)
GROUPS = ((SOURCE, ROOTS, (SOURCE,)),)
