"""Choose the checked FFmpeg 8.1.1 integer IDCT for the C compiler's target."""
import subprocess


def jpeg_decoder_for_cc(cc):
    target = subprocess.check_output([cc, "-dumpmachine"], text=True).strip().lower()
    arch = target.split("-", 1)[0]
    if arch in ("arm64", "aarch64", "aarch64_be"):
        return target, "mjpeg_decode"
    if arch in ("x86_64", "amd64"):
        return target, "mjpeg_decode_x86"
    return target, "mjpeg_decode_scalar"
