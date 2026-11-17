"""Build FFmpeg's registered macOS AudioToolbox audio decoders."""
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

CODECS = ("aac", "ac3", "adpcm_ima_qt", "alac", "amr_nb", "eac3", "gsm_ms", "ilbc",
          "mp1", "mp2", "mp3", "pcm_alaw", "pcm_mulaw", "qdmc", "qdm2")
ROOTS = {"decoder.vive": ("at_format", "at_stream", "at_aac_cookie", "at_layout",
                          "at_identity", "at_pcm", "at_pull_plan")}
CALLBACKS = ("at_initialize", "at_receive", "at_reset_decoder", "at_close_decoder")
FLAGS = ["--enable-audiotoolbox", "--enable-decoder=" + ",".join(c + "_at" for c in CODECS),
         "--enable-decoder=pcm_s16le", "--enable-encoder=aac,ac3,adpcm_ima_qt,alac,eac3,mp2,pcm_alaw,pcm_mulaw",
         "--enable-demuxer=wav,mov,mp3,ac3,eac3,aac,amr,gsm,ilbc",
         "--enable-muxer=wav,mov,adts,ac3,eac3,mp2,pcm_s16le",
         "--enable-filter=aresample,aformat"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    archive = annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                   ROOTS, "audiotoolbox_vive.h", "VIVE_AUDIOTOOLBOX_LOCAL")
    callbacks = HERE / "callbacks.vive"
    args = [word for name in CALLBACKS for word in (name, "vive_" + name)]
    for name in ("vive_core.h", "allocation.h"):
        shutil.copyfile(core / "runtime" / name, out / name)
    with (out / "at_callbacks.h").open("wb") as header:
        header.write(b'#include "vive_core.h"\n')
        subprocess.run([native, "export-local", "--host-prototypes", callbacks, *args,
                        "--trust-foreign-module", callbacks], stdout=header, check=True)
    return archive


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="audiotoolboxdec",
                           groups=ROOTS, version3=False)
