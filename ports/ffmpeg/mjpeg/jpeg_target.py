"""Choose the checked FFmpeg 8.1.1 integer IDCT for the C compiler's target."""
import subprocess


def jpeg_decoder_for_cc(cc):
    target = subprocess.check_output([cc, "-dumpmachine"], text=True).strip().lower()
    arch = target.split("-", 1)[0]
    # AArch64 stock uses its NEON row/column rounding. The x86 AVX and
    # scalar simple-IDCTs agreed on the independently replayed corpus.
    source = "mjpeg_decode" if arch in ("arm64", "aarch64", "aarch64_be") else "mjpeg_decode_scalar"
    return target, source
