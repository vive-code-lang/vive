"""Bind FFmpeg enum names to the checked audio frame duration rules."""
from collections import defaultdict
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
ROOTS = ("acdur_bits", "acdur_pcm", "acdur_duration", "acdur_bitrate")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_codec_audio_duration.h", link / "vive_codec_audio_duration.h")
    modes = {name.removeprefix("ar_mode_"): values[0]
             for name, _, values in checked_tables(compiler, HERE / "modes.vive")}
    rows, pcm = defaultdict(lambda: [0] * 7), []
    for name, _, values in checked_tables(compiler, HERE / "widths.vive"):
        if name.startswith("bits_codec_"):
            rows[name.removeprefix("bits_codec_")][:2] = values
        else:
            fmt, little, big = name.removeprefix("pcm_").upper().split("__")
            pcm.append(f"    [AV_SAMPLE_FMT_{fmt}] = {{AV_CODEC_ID_{little}, AV_CODEC_ID_{big}}},")
    for name, _, parameters in checked_tables(compiler, HERE / "durations.vive"):
        codec, mode = name.removeprefix("packet_").split("__")
        rows[codec][2:] = [modes[mode], *parameters]
    # Codec IDs occupy disjoint enum ranges. Group identical records without
    # reserving empty storage between the PCM, ADPCM and compressed ranges.
    groups = defaultdict(list)
    for codec, row in rows.items():
        groups[tuple(row)].append(codec)
    lookup = ["static const ArProfile *ar_profile(enum AVCodecID id)", "{",
              "    static const ArProfile unknown = {0};", "    switch (id) {"]
    for row, names in groups.items():
        lookup.extend(f"    case AV_CODEC_ID_{name.upper()}:" for name in names)
        lookup.append("        { static const ArProfile p = {" + ", ".join(map(str, row)) + "}; return &p; }")
    lookup += ["    default: return &unknown;", "    }", "}"]
    (link / "codec_audio_profiles.h").write_text("\n".join(lookup) +
        "\nstatic const enum AVCodecID ar_pcm[AV_SAMPLE_FMT_NB][2] = {\n" + "\n".join(pcm) + "\n};\n")
    source = HERE / "duration.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_codec_audio_duration.h", "libvive_codec_audio_duration.a",
                           [(source, ROOTS, (source,))])
