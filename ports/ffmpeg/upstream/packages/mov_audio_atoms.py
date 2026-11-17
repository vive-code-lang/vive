"""Registered ISO channel/PCM atoms and QuickTime PCM sample descriptions."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


def audio_atoms(feature, directory, module, header, caller, read, write=()):
    source = Path(__file__).resolve().parents[2] / "mov" / directory
    source_file = source / module
    names = (*read, *write)
    grants = (source_file,) if feature in ("chnl", "qt-sound") else ()
    archive = "libvive_" + feature.replace("-", "_") + ".a"

    def library(out, native, cc, runtime):
        out.mkdir(parents=True, exist_ok=True)
        for entry in source.glob("*.h"):
            copyfile(entry, out / entry.name)
        return archive_exports(out, native, runtime, cc, header, archive, ((source_file, names, grants),))

    return Package(feature, f"mov/{directory}/ffmpeg.patch", "libavformat/" + caller, read, library,
                   ("--enable-demuxer=mov", "--enable-muxer=mov,mp4"),
                   additional_callers=(("libavformat/movenc", write),) if write else ())


packages = (
    audio_atoms("chnl", "chnl", "atom.vive", "vive_chnl.h", "mov_chan", ("mp4_chnl_read", "mp4_chnl_write")),
    audio_atoms("mp4-pcm", "pcm_atoms", "atoms.vive", "vive_mp4_pcm.h", "mov", ("mp4_pcm_read", "mp4_srat_read"),
                ("mp4_pcm_write", "mp4_srat_write")),
    audio_atoms("qt-sound", "sound", "description.vive", "vive_qt_sound.h", "mov", ("qt_sound_extent", "qt_sound_read"),
                ("qt_sound_write",)),
    audio_atoms("qt-wave", "wave", "wave.vive", "vive_qt_wave.h", "mov", ("qt_wave_read", "qt_enda_read"),
                ("qt_wave_write",)),
)
