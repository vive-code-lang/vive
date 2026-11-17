"""Build the registered RIFF WAV audio, metadata and peak-envelope procedures."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from .registry import install as registration

HERE = Path(__file__).resolve().parent
INPUT = ("wav_demux_probe", "wav_demux_next", "wav_demux_align", "wav_demux_format",
         "wav_demux_xma2", "wav_demux_bext", "wav_demux_header")
OUTPUT = ("wav_mux_header", "wav_mux_packet", "wav_mux_trailer", "wav_bext_value",
          "wav_peak_init", "wav_peak_deinit", "wav_peak_frame", "wav_peak_packet",
          "wav_peak_chunk", "wav_peak_accumulate", "wav_peak_emit")


def reader(out, native, cc, runtime):
    source, include = HERE / "demux", out / "wav_demux"
    include.mkdir(exist_ok=True, parents=True)
    for path in source.glob("*.h"):
        copyfile(path, include / path.name)
    registration(native, include, mux=False)
    io, fields, bext, chunks, finish, header = (source / (name + ".vive") for name in
                                               ("io", "fields", "bext", "chunks", "finish", "header"))
    return archive_exports(out, native, runtime, cc, "wav_demux/abi.h", "libvive_wav_demux.a",
                           [(fields, INPUT[:5], (fields, io)), (bext, INPUT[5:6], (bext, io)),
                            (header, INPUT[6:], (header, chunks, finish, io))])


def writer(out, native, cc, runtime):
    source, include = HERE / "mux", out / "wav_mux"
    include.mkdir(exist_ok=True, parents=True)
    for path in source.glob("*.h"):
        copyfile(path, include / path.name)
    registration(native, include, mux=True)
    mux, bext, peak = (source / (name + ".vive") for name in ("mux", "bext", "peak"))
    (include / "abi.h").write_text("".join(f'#include "{p.name}"\n' for p in sorted(source.glob("*_abi.h"))))
    return archive_exports(out, native, runtime, cc, "wav_mux/abi.h", "libvive_wav_mux.a",
                           [(mux, OUTPUT[:3], (mux, bext)), (bext, OUTPUT[3:4], (bext,)), (peak, OUTPUT[4:], (peak,))])
