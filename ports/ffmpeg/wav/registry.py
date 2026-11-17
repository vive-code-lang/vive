"""Project checked WAV metadata into libavformat's static descriptors and option layouts."""
from pathlib import Path

from upstream.registration import c_string, checked_tables


def install(native, directory, *, mux):
    source = Path(__file__).with_name("registration.vive")
    tables = {key: (bytes(data) if width == 8 else data) for key, width, data in checked_tables(native, source)}
    name, title, mime, input_class, output_class = map(c_string, tables["wav_identity"].split(b"\0"))
    in_flags, out_flags, internal, codec = tables["wav_format"]
    prefix, context = ("out_", "WAVMuxContext") if mux else ("in_", "WAVDemuxContext")
    attrs = [(key[:-7], data) for key, data in tables.items() if key.startswith(prefix) and key.endswith("_option")]
    options = []
    for key, (_, default, lo, hi) in sorted(attrs, key=lambda item: item[1][0]):
        label, help_text, kind, member, unit = tables[key + "_string"].split(b"\0")
        offset = f"offsetof({context}, {member.decode()})" if member else "0"
        flags = "AV_OPT_FLAG_ENCODING_PARAM" if mux else "AV_OPT_FLAG_DECODING_PARAM"
        default, lo, hi = (value - (1 << 32) if value >= 1 << 31 else value for value in (default, lo, hi))
        if label == b"ignore_length":
            options.append("#if CONFIG_WAV_DEMUXER")
        native_unit = ", .unit = " + c_string(unit) if unit else ""
        options.append(f"    {{ {c_string(label)}, {c_string(help_text)}, {offset}, AV_OPT_TYPE_{kind.decode()}, "
                       f"{{ .i64 = {default} }}, {lo}, {hi}, {flags}{native_unit} }},")
        if label == b"ignore_length":
            options.append("#endif")
    if not mux:
        (directory / "options.h").write_text("\n".join(options) + "\n")
        names = iter(tables["wav_bext_metadata"].split(b"\0")[:-1])
        pairs = [f"    {{ {c_string(a)}, {c_string(b)} }}," for a, b in zip(names, names, strict=True)]
        (directory / "metadata.h").write_text("\n".join(("static const AVMetadataConv wav_metadata_conv[] = {",
                                                         *pairs, "    { NULL, NULL }", "};", "")))
    role, cls, opts = ("muxer", output_class, "options") if mux else ("demuxer", input_class, "demux_options")
    lines = ["static const AVOption options[] = {", *options, "    { NULL }", "};"] if mux else []
    lines.extend((f"static const AVClass wav_{role}_class = {{", f"    .class_name = {cls},",
                  f"    .item_name = av_default_item_name, .option = {opts}, .version = LIBAVUTIL_VERSION_INT,", "};",
                  f"const {'FFOutputFormat' if mux else 'FFInputFormat'} ff_wav_{role} = {{",
                  f"    .p.name = {name}, .p.long_name = NULL_IF_CONFIG_SMALL({title}),",
                  f"    .p.priv_class = &wav_{role}_class, .p.codec_tag = ff_wav_codec_tags_list,",
                  f"    .priv_data_size = sizeof({context}), .p.flags = {out_flags if mux else in_flags},"))
    if mux:
        lines.extend((f"    .p.mime_type = {mime}, .p.extensions = {name}, .p.audio_codec = {codec},",
                      f"    .flags_internal = {internal}, .deinit = wav_deinit,",
                      "    .write_header = wav_write_header, .write_packet = wav_write_packet,",
                      "    .write_trailer = wav_write_trailer,"))
    else:
        lines.extend(("    .read_probe = wav_probe, .read_header = wav_read_header,",
                      "    .read_packet = wav_read_packet, .read_seek = wav_read_seek,"))
    (directory / "format.h").write_text("\n".join((*lines, "};", "")))
