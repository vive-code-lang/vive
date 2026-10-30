"""Materialize checked Vive words in a static C registration initializer."""
import json
import subprocess


def write_word_initializer(output, native, source, fields):
    lines = []
    for procedure, members in fields:
        value = json.loads(subprocess.check_output([native, 'reference', source, procedure]))
        if value['status'] != 'ok':
            raise ValueError(f'{source}: {procedure} declined its registration value')
        lines.extend(f"    .{member} = {value['result']},\n" for member in members)
    output.write_text(''.join(lines))
