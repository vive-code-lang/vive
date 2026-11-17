"""Render Surface's codec descriptors into libavformat's static ABI."""
from collections import defaultdict

from upstream.registration import c_string, checked_tables


def write_registration(native, source, directory, units):
    tables = {name: bytes(data) for name, _, data in checked_tables(native, source)}
    outputs = defaultdict(list)
    fields = ('header', 'packet', 'gptopts', 'cleanup')
    for table, magic in tables.items():
        if not table.endswith('_magic'):
            continue
        name = table.removesuffix('_magic')
        unit, *callbacks = tables[name + '_callbacks'].decode().split('\0')
        if unit not in units:
            continue
        width, starts, headers = tables[name + '_timing']
        lines = outputs[unit]
        lines.append(f'const struct ogg_codec ff_{name}_codec = {{')
        public_name = tables.get(name + '_name')
        if public_name:
            lines.append(f'    .name = {c_string(public_name)},')
        lines.append(f'    .magic = {c_string(magic)}, .magicsize = {width},')
        lines.extend(f'    .{field} = {binding},' for field, binding in zip(fields, callbacks, strict=True) if binding)
        lines.append(f'    .granule_is_start = {starts}, .nb_header = {headers},')
        lines.append('};\n')
    for unit, lines in outputs.items():
        (directory / (unit + '_registry.h')).write_text('\n'.join(lines))
