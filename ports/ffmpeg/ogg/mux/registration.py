"""Project checked Ogg descriptor fields into FFmpeg's native static ABI."""
from upstream.registration import c_string, checked_tables


def write_registration(native, source, output):
    tables = {name: (bytes(data) if width == 8 else data)
              for name, width, data in checked_tables(native, source)}
    fields = [name[:-7] for name in tables if name.endswith('_format')]
    options = sorted((name[:-7] for name in tables if name.endswith('_option')),
                     key=lambda name: tables[name + '_option'][0])
    fallbacks = tables['ogg_fallbacks'].decode().split(',')
    lines = ['/* Generated from Ogg Surface registration tables. */', 'static const AVOption options[] = {']
    for name in options:
        _, kind, default, maximum, flags = tables[name + '_option']
        key, description = (c_string(tables[f'{name}_{field}']) for field in ('key', 'description'))
        member = tables[name + '_field'].decode()
        lines.append(f'    {{ {key}, {description}, offsetof(OGGContext, {member}), {kind}, '
                     f'{{ .i64 = {default} }}, 0, {maximum}, {flags} }},')
    lines += ['    { NULL }', '};', 'static const AVClass ogg_muxer_class = {',
              '    .class_name = ' + c_string(tables['ogg_class']) + ',',
              '    .item_name = av_default_item_name, .option = options, .version = LIBAVUTIL_VERSION_INT,', '};']
    for extension in fallbacks:
        macro = 'VIVE_OGG_EXT_' + extension.upper()
        lines += [f'#if CONFIG_{extension.upper()}_MUXER', f'#define {macro} ""', '#else',
                  f'#define {macro} {c_string(b"," + extension.encode())}', '#endif']
    for name in fields:
        audio, optional_audio, video, optional_video, flags, internal = tables[name + '_format']
        title, mime, text = (c_string(tables[f'{name}_{field}']) for field in ('title', 'mime', 'name'))
        extensions = text
        if name == 'ogg':
            extensions += ''.join(' VIVE_OGG_EXT_' + ext.upper() for ext in fallbacks)
        lines += [f'#if CONFIG_{name.upper()}_MUXER', f'const FFOutputFormat ff_{name}_muxer = {{',
                  f'    .p.name = {text}, .p.long_name = NULL_IF_CONFIG_SMALL({title}),',
                  f'    .p.mime_type = {mime}, .p.extensions = {extensions},',
                  f'    .p.audio_codec = CONFIG_LIBVORBIS_ENCODER ? {optional_audio} : {audio},',
                  f'    .p.video_codec = CONFIG_LIBTHEORA_ENCODER ? {optional_video} : {video},',
                  f'    .p.flags = {flags}, .flags_internal = {internal},',
                  '    .priv_data_size = sizeof(OGGContext), .p.priv_class = &ogg_muxer_class,',
                  '    .init = ogg_init, .write_header = ogg_write_header, .write_packet = ogg_write_packet,',
                  '    .write_trailer = ogg_write_trailer, .deinit = ogg_free,', '};', '#endif']
    output.write_text('\n'.join(lines) + '\n')
