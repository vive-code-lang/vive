"""Materialize rawenc.c's registered numeric and text fields at build time."""
from collections import defaultdict

from upstream.registration import c_string, checked_tables


NUMBERS = ('p.audio_codec', 'p.video_codec', 'p.subtitle_codec', 'p.flags', 'flags_internal')


def define(prefix, name, fields):
    values = ', '.join(f'.{key} = {value}' for key, value in fields.items())
    return f'#define {prefix}{name} {values}\n'


def text_fields(stem, *, title, name=None, extensions='NULL', mime='NULL'):
    return {'p.name': name or c_string(stem.encode()),
            'p.long_name': f'NULL_IF_CONFIG_SMALL({title})',
            'p.extensions': extensions, 'p.mime_type': mime}


def write_fields(output, native, source):
    numbers = {}
    text = defaultdict(dict)
    for name, width, words in checked_tables(native, source):
        if width == 32:
            numbers[name] = dict(zip(NUMBERS, words, strict=True))
        elif width == 8:
            muxer, key = name.rsplit('_', 1)
            text[muxer][key] = c_string(words)
        else:
            raise ValueError(f'{source}: {name} is neither a u32 record nor a u8 string')
    definitions = []
    for name, fields in numbers.items():
        strings = text_fields(name, **text.pop(name))
        definitions.extend((define('VIVE_RAW_', name, fields), define('VIVE_RAW_TEXT_', name, strings)))
    if text:
        raise ValueError(f"{source}: text for undeclared muxers {', '.join(text)}")
    output.write_text(''.join(definitions))
