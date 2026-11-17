"""Build checked CAF procedures and project CAF's static metadata into FFmpeg."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import c_string, checked_tables

HERE = Path(__file__).resolve().parent
INPUT = ("caf_demux_probe", "caf_demux_header")
METADATA = ("caf_metadata_alac_prefix", "caf_metadata_opus_extra")
PACKETS = ("caf_packet_read_table", "caf_packet_read", "caf_packet_seek")
OUTPUT = tuple("caf_mux_" + name for name in ("init", "header", "packet", "trailer", "deinit"))


def registration(native, directory):
    data = {name: (bytes(values) if width == 8 else values)
            for name, width, values in checked_tables(native, HERE / "registration.vive")}
    rows = data["caf_codecs"]
    tags = ["const AVCodecTag ff_codec_caf_tags[] = {"]
    while rows:
        codec, rows = rows.split(b"\0", 1)
        tags.append(f"    {{ AV_CODEC_ID_{codec.decode()}, {int.from_bytes(rows[:4], 'little')} }},")
        rows = rows[4:]
    tags += ["    { AV_CODEC_ID_NONE, 0 }", "};",
             "const AVCodecTag *const ff_caf_codec_tags_list[] = { ff_codec_caf_tags, NULL };", ""]
    (directory / "tags.h").write_text("\n".join(tags))
    name, title, mime = map(c_string, data["caf_identity"].split(b"\0"))
    codec, flags = data["caf_mux_fields"]
    common = f"    .p.name = {name}, .p.long_name = NULL_IF_CONFIG_SMALL({title}), .p.codec_tag = ff_caf_codec_tags_list,"
    (directory / "demux_format.h").write_text("\n".join((
        "const FFInputFormat ff_caf_demuxer = {", common,
        "    .priv_data_size = sizeof(CafContext), .read_probe = probe, .read_header = read_header,",
        "    .read_packet = read_packet, .read_seek = read_seek,", "};", "")))
    (directory / "mux_format.h").write_text("\n".join((
        "const FFOutputFormat ff_caf_muxer = {", common,
        f"    .p.mime_type = {mime}, .p.extensions = {name}, .p.audio_codec = {codec},",
        f"    .flags_internal = {flags}, .priv_data_size = sizeof(CAFContext),",
        "    .init = caf_write_init, .write_header = caf_write_header, .write_packet = caf_write_packet,",
        "    .write_trailer = caf_write_trailer, .deinit = caf_write_deinit,", "};", "")))


def library(out, native, cc, runtime):
    directory = out / "caf"
    directory.mkdir(parents=True, exist_ok=True)
    for name in ("input_abi.h", "demux_host.h", "metadata_host.h", "mux_abi.h", "mux_host.h",
                 "packets_abi.h", "packets_host.h"):
        copyfile(HERE / name, directory / name)
    (directory / "abi.h").write_text('#include "input_abi.h"\n#include "mux_abi.h"\n#include "packets_abi.h"\n')
    registration(native, directory)
    demux, io, meta, packets, mux = (HERE / (name + ".vive") for name in
                                    ("demux", "io", "metadata", "packets", "mux"))
    # The format's only floating operations convert integer sample rates.
    # Signed zeros are interchangeable here, as in FFmpeg's native build.
    return archive_exports(out, native, runtime, cc, "caf/abi.h", "libvive_caf.a",
                           [(demux, INPUT, (demux, meta, io)), (meta, METADATA, ()),
                            (packets, PACKETS, (packets,)), (mux, OUTPUT, (mux,))],
                           flags=("-fno-signed-zeros",))
