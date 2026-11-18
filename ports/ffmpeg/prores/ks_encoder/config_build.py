"""Materialize the immutable matrices and profile records borrowed by libavcodec."""
from pathlib import Path
from shutil import copyfile

from upstream.registration import c_string, checked_tables


HERE = Path(__file__).resolve().parent
CONFIG_ROOTS = ("prores_ks_config_format", "prores_ks_config_layout", "prores_ks_config_budget")


def write_registration(out, compiler):
    tables = {name: items for name, _, items in checked_tables(compiler, HERE / "options.vive")}
    name, long_name, class_name = (c_string(s) for s in bytes(tables["ks_registration"]).split(b"\0"))
    formats = ", ".join("AV_PIX_FMT_" + key.decode() for key in bytes(tables["ks_pixel_formats"]).split(b"\0"))
    caps = " | ".join("AV_CODEC_CAP_" + key.decode() for key in bytes(tables["ks_capabilities"]).split(b"\0"))
    media, codec, color_range, cleanup = bytes(tables["ks_codec_role"]).decode().split("\0")
    ranges = sorted((int(key.removeprefix("ks_option_range_")), values)
                    for key, values in tables.items() if key.startswith("ks_option_range_"))
    with (out / "ks_registration.h").open("w") as f:
        print("static const AVOption options[] = {", file=f)
        for index, bounds in ranges:
            label, help_text, field, kind, unit = bytes(tables[f"ks_option_{index}"]).split(b"\0")
            default, lower, upper = [value if value < 0x80000000 else value - (1 << 32) for value in bounds]
            offset = f"OFFSET({field.decode()})" if field else "0"
            arg = f".str = {c_string(tables['ks_vendor_default'])}" if kind == b"string" else f".i64 = {default}"
            group = f", .unit = {c_string(unit)}" if unit else ""
            print(f"    {{ {c_string(label)}, {c_string(help_text) if help_text else 'NULL'}, {offset}, "
                  f"AV_OPT_TYPE_{kind.decode().upper()}, {{ {arg} }}, {lower}, {upper}, VE{group} }},", file=f)
        print("    { NULL }\n};", file=f)
        print(f"static const AVClass proresenc_class = {{ .class_name = {class_name}, "
              ".item_name = av_default_item_name, .option = options, .version = LIBAVUTIL_VERSION_INT };", file=f)
        print("const FFCodec ff_prores_ks_encoder = {", file=f)
        print(f"    .p.name = {name}, CODEC_LONG_NAME({long_name}),", file=f)
        print(f"    .p.type = AVMEDIA_TYPE_{media}, .p.id = AV_CODEC_ID_{codec}, .priv_data_size = sizeof(ProresContext),"
              "\n    .init = encode_init, .close = encode_close, FF_CODEC_ENCODE_CB(encode_frame),", file=f)
        print(f"    .p.capabilities = {caps}, CODEC_PIXFMTS({formats}),", file=f)
        print(f"    .color_ranges = AVCOL_RANGE_{color_range}, .p.priv_class = &proresenc_class,"
              f"\n    .p.profiles = NULL_IF_CONFIG_SMALL(ff_prores_profiles), .caps_internal = FF_CODEC_CAP_{cleanup},"
              "\n};", file=f)


def prepare_config_headers(out, compiler):
    write_registration(out, compiler)
    abi_names = {"prores_dc_book": "prores_dc_codebook", "prores_run_book": "prores_run_to_cb",
                 "prores_level_book": "prores_level_to_cb"}
    with (out / "ks_shared_data.h").open("w") as data:
        for module in ("scans.vive", "codebooks.vive"):
            for name, _, values in checked_tables(compiler, HERE.parent / module):
                symbol = "ff_" + abi_names.get(name, name)
                print(f"const uint8_t {symbol}[{len(values)}] = {{ " + ", ".join(map(str, values)) + " };", file=data)
    for header in ("ks_config.h", "ks_config_api.h"):
        copyfile(HERE / header, out / header)
    profiles = {name: values for name, _, values in checked_tables(compiler, HERE / "config_tables.vive")}
    _, _, matrices = next(checked_tables(compiler, HERE.parent / "quant_matrices.vive"))
    names = bytes(profiles["ks_profile_names"]).rstrip(b"\0").split(b"\0")
    entries = profiles["ks_profile_data"]
    with (out / "ks_config_tables.h").open("w") as header:
        print("static const uint8_t ks_quant_matrices[][64] = {", file=header)
        for start in range(0, len(matrices), 64):
            print("    { " + ", ".join(map(str, matrices[start:start + 64])) + " },", file=header)
        print("};\nstatic const prores_profile ks_profiles[] = {", file=header)
        for i, name in enumerate(names):
            tag, min_q, max_q, y, c, *rates = entries[9 * i:9 * (i + 1)]
            print(f"    {{ {c_string(name)}, {tag}u, {min_q}, {max_q}, "
                  f"{{ {', '.join(map(str, rates))} }}, {y}, {c} }},", file=header)
        print("};", file=header)
