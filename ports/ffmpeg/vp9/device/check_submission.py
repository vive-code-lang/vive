"""Run the three registered device adapters against the pinned SDK ABI on Linux."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--objcopy", default="objcopy")
    p.add_argument("--va-encoder", action="store_true", help="compare the registered VAAPI encoder and complete GOPs")
    a = p.parse_args()
    source = Path(__file__).with_suffix(".c").resolve()
    calls = ("nvdec_start_frame", "vaapi_decode_make_param_buffer", "vaapi_decode_make_slice_buffer",
             "vaapi_decode_cancel", "vaapi_decode_issue", "vdpau_common_start_frame", "vdpau_common_end_frame",
             "vdpau_add_buffer", "vdpau_common_init")
    entries = [(n + "_vp9", "ff_vp9_" + n + "_hwaccel", "original_vp9_" + n) for n in ("nvdec", "vaapi", "vdpau")]
    if a.va_encoder:
        source = Path(__file__).resolve().parents[1] / "encode_device/check_vaapi.c"
        entries = [("vaapi_encode_vp9", "ff_vp9_vaapi_encoder", "original_vp9_vaapi_encoder")]
        calls = ("vaapi_encode_init",)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        objects = []
        for obj, actual, original in entries:
            out = work / (obj + ".o")
            subprocess.run([a.objcopy, "--redefine-sym", f"{actual}={original}",
                            a.stock / "libavcodec" / (obj + ".o"), out], check=True)
            objects.append(str(out))
        args = [str(source), *objects, *("-Wl,--wrap=ff_" + n for n in calls)]
        recipe = ("include ffbuild/config.mak\nprobe:\n\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -Isrc " +
                  shlex.join(args) + " $(LDFLAGS) libavcodec/libavcodec.a libavutil/libavutil.a " +
                  "$(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) $(EXTRALIBS) -o " + shlex.quote(str(work / "probe")) + "\n")
        subprocess.run(["make", "-sf", "-", "probe"], input=recipe, text=True, cwd=a.vive, check=True)
        subprocess.run([work / "probe"], check=True)


if __name__ == "__main__":
    main()
