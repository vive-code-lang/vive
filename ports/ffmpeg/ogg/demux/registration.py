"""Render Surface's Ogg codec dispatch and demux metadata for FFmpeg's C ABI."""
from upstream.registration import c_string, checked_tables


def write_registration(native, source, include):
    tables = {name: bytes(values) if width == 8 else values
              for name, width, values in checked_tables(native, source)}
    codecs = tables['ogg_codec_order'].decode().split()
    (include / 'codecs.h').write_text('static const struct ogg_codec *const ogg_codecs[] = {\n' +
                                      ''.join(f'    &ff_{codec}_codec,\n' for codec in codecs) + '    NULL\n};\n')
    name, title, extensions = (c_string(tables['ogg_' + key]) for key in ('name', 'title', 'extensions'))
    flags, internal = tables['ogg_flags']
    lines = ['const FFInputFormat ff_ogg_demuxer = {', f'    .p.name = {name},',
             f'    .p.long_name = NULL_IF_CONFIG_SMALL({title}),', f'    .p.extensions = {extensions},',
             f'    .p.flags = {flags},', f'    .priv_data_size = sizeof({tables["ogg_priv_type"].decode()}),',
             f'    .flags_internal = {internal},']
    lines.extend(f'    .{key.removeprefix("ogg_cb_")} = {value.decode()},'
                 for key, value in tables.items() if key.startswith('ogg_cb_'))
    (include / 'format.h').write_text('\n'.join([*lines, '};', '']))
