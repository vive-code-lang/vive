"""Build the registered Sun/NeXT AU callbacks and their native descriptor projection."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import c_string, checked_tables

HERE = Path(__file__).resolve().parent
INPUT = ("au_probe", "au_read_header")
OUTPUT = ("au_write_header", "au_write_trailer")


def registration(native, out):
    data = {name: (bytes(values) if width == 8 else values)
            for name, width, values in checked_tables(native, HERE / "layout.vive")}
    rows = iter(data["au_encodings"])
    tags = ["static const AVCodecTag codec_au_tags[] = {"]
    tags.extend(f"    {{ {codec}, {tag} }}," for tag, codec, _, _ in zip(rows, rows, rows, rows, strict=True))
    tags += ["    { AV_CODEC_ID_NONE, 0 }", "};",
             "static const AVCodecTag *const au_codec_tags[] = { codec_au_tags, NULL };",
             "static const char *const au_keys[][2] = {"]
    tags.extend(f"    {{ {c_string(key.lower())}, {c_string(key)} }},"
                for key in data["au_annotation_names"].split(b","))
    tags += ["};", "#define AU_PAIR_FORMAT " + c_string(data["au_text_format"])]
    (out / "tables.h").write_text("\n".join(tags) + "\n")
    name, title, mime = map(c_string, data["au_identity"].split(b","))
    codec, flags, internal = data["au_output_format"]
    common = f"    .p.name = {name}, .p.long_name = NULL_IF_CONFIG_SMALL({title}), .p.codec_tag = au_codec_tags,"
    (out / "formats.h").write_text("\n".join((
        "#if CONFIG_AU_DEMUXER", "const FFInputFormat ff_au_demuxer = {", common,
        "    .read_probe = au_probe, .read_header = au_read_header,",
        "    .read_packet = ff_pcm_read_packet, .read_seek = ff_pcm_read_seek,", "};", "#endif",
        "#if CONFIG_AU_MUXER", "const FFOutputFormat ff_au_muxer = {", common,
        f"    .p.mime_type = {mime}, .p.extensions = {name}, .p.audio_codec = {codec},",
        f"    .p.flags = {flags}, .flags_internal = {internal}, .priv_data_size = sizeof(AuMuxContext),",
        "    .write_header = au_write_header, .write_packet = ff_raw_write_packet,",
        "    .write_trailer = au_write_trailer,", "};", "#endif", "")))


def library(out, native, cc, runtime):
    directory = out / "au"
    directory.mkdir(parents=True, exist_ok=True)
    for name in ("host.h", "abi.h"):
        copyfile(HERE / name, directory / name)
    registration(native, directory)
    source = HERE / "format.vive"
    return archive_exports(out, native, runtime, cc, "au/abi.h", "libvive_au.a",
                           [(source, INPUT + OUTPUT, (source,))])
