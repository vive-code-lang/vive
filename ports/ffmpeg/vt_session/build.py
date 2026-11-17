"""Compile the VideoToolbox decoder-session lifecycle."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
DECODE = ("vt_session_picture", "vt_session_end")
PICTURE = ("vt_picture_alloc", "vt_picture_release", "vt_picture_post", "vt_picture_bind", "vt_picture_uncrop")
LIFETIME = ("vt_decoder_open", "vt_decoder_close", "vt_decoder_layout")
PACKETS = ("vt_codec_packet", "vt_codec_finish")
ROOTS = (*DECODE, *PICTURE, *LIFETIME, *PACKETS)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for path in HERE.glob("*.h"):
        copyfile(path, out / path.name)
    decode, config, status = [HERE / (name + ".vive") for name in ("decode", "config", "status")]
    picture, lifetime = HERE / "picture.vive", HERE / "lifetime.vive"
    packets = HERE / "packets.vive"
    groups = ((packets, PACKETS, (packets, decode, config)), (decode, DECODE, (decode, config)), (picture, PICTURE, (picture,)),
              (lifetime, LIFETIME, (lifetime, decode, config)), (status, ("vt_start_result",), ()))
    return archive_exports(out, compiler, runtime, cc, "vt_session_api.h", "libvive_vt_session.a",
                           groups, value_roots=("vt_start_result",))
