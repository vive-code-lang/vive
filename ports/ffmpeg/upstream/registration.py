"""Materialize checked table rows as static C registration initializers."""
import subprocess


def write_table_initializers(output, native, source, prefix, width, members):
    rows = subprocess.check_output([native, 'tables', source], text=True).strip().splitlines()
    definitions = []
    for row in rows:
        name, bits, *values = row.split('\t')
        if int(bits) != width:
            raise ValueError(f'{source}: {name} must use u{width} fields')
        fields = ', '.join(f'.{member} = {value}'
                           for member, value in zip(members, values, strict=True))
        definitions.append(f'#define {prefix}{name} {fields}\n')
    output.write_text(''.join(definitions))
