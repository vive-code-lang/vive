"""Checked roots used by FFmpeg's ALS decoder for block partitioning and reconstruction."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
WIRE = ("als_block_sizes", "als_rice_word", "als_block_read")
PREDICT = ("als_restore",)
GROUP = ("als_channel_group",)
ROOTS = (*WIRE, *PREDICT, *GROUP)
HEADERS = ("als_block_adapter.h", "als_block_exports.h")
GROUPS = ((HERE / "block.vive", WIRE, (HERE / "bits.vive",)),
          (HERE / "predict.vive", PREDICT, ()),
          (HERE / "group.vive", GROUP, (HERE / "bits.vive",)))
