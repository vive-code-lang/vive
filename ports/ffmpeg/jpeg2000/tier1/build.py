"""Build the JPEG 2000 MQ arithmetic coder, bit-plane decoder and dequantizer."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

CORE = HERE.parents[3] / "core"
MQ = HERE / "mq.vive"
PASSES = HERE / "passes.vive"
DEQUANT = HERE / "dequant.vive"
MQ_COMMON = ("j2k_mq_reset",)
MQ_DECODE = ("j2k_mq_start_decode", "j2k_mq_decode")
MQ_ENCODE = ("j2k_mq_start_encode", "j2k_mq_encode", "j2k_mq_flush")
DECODER = ("j2k_decode_block", "j2k_dequant")
GROUPS = ((MQ, MQ_COMMON + MQ_DECODE + MQ_ENCODE, (MQ,)),
          (PASSES, DECODER[:1], (PASSES,)),
          (DEQUANT, DECODER[1:], (CORE / "std/ambient_f32.vive", CORE / "std/ambient_f64.vive")))
NATIVE = NativeLibrary(HERE, "j2k_tier1.h", "j2k_tier1_adapter.h", "VIVE_J2K_TIER1_LOCAL",
                       "libvive_j2k_tier1.a", GROUPS, host_headers=("mq_adapter.h",))

if __name__ == "__main__":
    NATIVE.main(__doc__)
