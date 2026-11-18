"""Build FFplay's audio frame selection, resampling and clock correction."""
from pathlib import Path

from play.upstream.archive import player_archive

HERE = Path(__file__).resolve().parent
ROOTS = ("play_audio_decode_frame", "play_audio_synchronize", "play_audio_capacity")


def library(link, compiler, cc, runtime):
    src, sync = HERE / "decode.vive", HERE / "sync.vive"
    ambient = runtime.parent / "std/ambient_f64.vive"
    casts = runtime.parent / "std/native/float_to_int.vive"
    groups = [(src, (ROOTS[0], ROOTS[2]), (src, sync, ambient, casts)),
              (sync, (ROOTS[1],), (sync, ambient, casts))]
    return player_archive(HERE, link, compiler, cc, runtime, "audio_decode", groups,
                          flags=("-fno-math-errno",), asm_modules={src: (casts,), sync: (casts,)},
                          host_prefix="ffplay_ad_")
