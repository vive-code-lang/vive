"""Materialize rawenc.c's registered numeric and text fields at build time."""
from collections import defaultdict

from upstream.registration import c_string, checked_tables


NUMBERS = ('p.audio_codec', 'p.video_codec', 'p.subtitle_codec', 'p.flags', 'flags_internal')


def define(prefix, name, fields):
    values = ', '.join(f'.{key} = {value}' for key, value in fields.items())
    return f'#define {prefix}{name} {values}\n'


def text_fields(stem, *, title, name=None, extensions=None, mime=None):
    return {'p.name': c_string(name or stem.encode()),
            'p.long_name': f'NULL_IF_CONFIG_SMALL({c_string(title)})',
            'p.extensions': c_string(extensions) if extensions is not None else 'NULL',
            'p.mime_type': c_string(mime) if mime is not None else 'NULL'}


ERROR_CODES = {b'invalid_argument': 'AVERROR(EINVAL)', b'invalid_data': 'AVERROR_INVALIDDATA'}
LOG_LEVELS = {name.encode(): 'AV_LOG_' + name.upper() for name in
              ('quiet', 'panic', 'fatal', 'error', 'warning', 'info', 'verbose', 'debug', 'trace')}


def write_fields(output, native, source):
    numbers = {}
    text = defaultdict(dict)
    for name, width, words in checked_tables(native, source):
        if width == 32:
            numbers[name] = dict(zip(NUMBERS, words, strict=True))
        elif width == 8:
            muxer, key = name.rsplit('_', 1)
            text[muxer][key] = bytes(words)
        else:
            raise ValueError(f'{source}: {name} is neither a u32 record nor a u8 string')
    data = text['data']
    definitions = [f"#define VIVE_RAW_DATA_ERROR {ERROR_CODES[data.pop('error')]}\n",
                   f"#define VIVE_RAW_DATA_LEVEL {LOG_LEVELS[data.pop('level')]}\n",
                   f"#define VIVE_RAW_DATA_MESSAGE {c_string(data.pop('message'))}\n"]
    for name, fields in numbers.items():
        strings = text_fields(name, **text.pop(name))
        definitions.extend((define('VIVE_RAW_', name, fields), define('VIVE_RAW_TEXT_', name, strings)))
    if text:
        raise ValueError(f"{source}: text for undeclared muxers {', '.join(text)}")
    output.write_text(''.join(definitions))
