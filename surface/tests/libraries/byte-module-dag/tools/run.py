"""Edit temporary copies through the public CLI and replay the six frozen byte answers."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import NamedTuple

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from runtime import ROOT, byte_tape, projects

VIVE = ROOT / 'vive'


def command(*args, rejected=None):
    process = subprocess.run([VIVE, *args], capture_output=True, text=True, cwd=ROOT)
    if rejected is None:
        if process.returncode:
            raise RuntimeError((args, process.returncode, process.stderr))
        return json.loads(process.stdout)
    result = json.loads(process.stderr)
    code = result.get('diagnostic', result)['code']
    if process.returncode != 2 or code != rejected:
        raise ValueError((args, rejected, process.returncode, result))
    return result


class Snapshot(NamedTuple):
    revision: str
    body: str
    api: dict
    checked: dict
    functions: dict


def snapshot(source, entry):
    args = [source, '--entry', entry]
    view = command('edit', 'inspect', *args)
    context = command('context', *args, '--dependencies')
    if view['revision'] != context['revision']:
        raise ValueError('The editor and context disagree about this graph.')
    return Snapshot(view['revision'], view['body'], command('api', *args),
                    command('core-api', source, '--select', entry), context['functions'])


def apply(source, entry, old, body, rejected=None):
    replacement = source.parent / 'replacement.txt'
    replacement.write_text(body)
    original = source.read_text()
    reply = command('edit', 'apply', source, '--entry', entry, '--expect', old.revision,
                    '--body-file', replacement, rejected=rejected)
    if rejected and source.read_text() != original:
        raise ValueError((rejected, 'changed source', source))
    return reply


def edit_dependency(source, entry, dependency, target, before, after):
    original = snapshot(source, entry)
    member = snapshot(dependency, target)
    apply(dependency, target, member, member.body.replace(before, after))
    edited = snapshot(source, entry)
    if original.revision == edited.revision or original.functions == edited.functions:
        raise ValueError((source, 'missing dependency edit'))
    if original.api != edited.api or original.checked != edited.checked:
        raise ValueError((source, 'body edit changed the API'))
    apply(source, entry, original, original.body, 'E_STALE')
    return edited


def edit(root):
    shutil.copytree(HERE / 'diamond', root / 'diamond')
    for name in ('sibling.vive', 'paint.vive'):
        shutil.copyfile(HERE / name, root / name)
    source = root / 'diamond/source.vive'
    cell = root / 'diamond/cell.vive'
    edited = edit_dependency(source, 'twice', cell, 'bump', '+ 1', '+ 2')
    command('edit', 'inspect', source, '--entry', 'left.bump', rejected='E_ENTRY')
    apply(source, 'left.bump', edited, edited.body, 'E_ENTRY')
    member = snapshot(cell, 'bump')
    apply(cell, 'bump', member, '  x := word(input[0])\n  return x\n', 'S_TYPE')
    edit_dependency(root / 'sibling.vive', 'paint_put', root / 'paint.vive', 'paint', '170', '51')

    types = root / 'diamond/types.vive'
    initial = types.read_text()
    for old, new, selected in [('=7', '=8', False), ('=255', '=254', True)]:
        types.write_text(initial.replace(old, new))
        changed = snapshot(source, 'twice')
        if changed.revision == edited.revision or (changed.checked != edited.checked) != selected:
            raise ValueError((types, 'incorrect revision or checked API', old))
        if (changed.api['fingerprint'] != edited.api['fingerprint']) != selected:
            raise ValueError((types, 'incorrect source API', old))
        if not selected and changed.functions != edited.functions:
            raise ValueError((types, 'unselected declaration appeared in the caller contract'))
        apply(source, 'twice', edited, edited.body, 'E_STALE')
    types.write_text(initial)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='vive-dag-edit-') as directory:
        root = Path(directory)
        edit(root)
        byte_tape.main(projects(root, edited=True))
