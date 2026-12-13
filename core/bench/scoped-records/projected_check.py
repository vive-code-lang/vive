"""Check direct field identity across wrapping, unwrapping, joins, and host export."""
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / '.lake/build/bin'
SOURCE = HERE / 'projected.vive'


def rejected(path, text, expected):
    path.write_text(text)
    result = subprocess.run([BIN/'vive', 'check', path], text=True, capture_output=True)
    assert result.returncode == 1 and expected in result.stderr, (path, result)


def check():
    for side, value in [(0, 1010), (1, 1020)]:
        result = subprocess.check_output([BIN/'nativeC', 'reference', SOURCE, 'projected_read', str(side)])
        assert json.loads(result) == {'status': 'ok', 'result': value}

    for within in [False, True]:
        flags = ['--within'] if within else []
        result = subprocess.check_output(['lake','env','lean','--run','tools/declarations.lean','--',*flags,SOURCE], cwd=CORE)
        row = next(n for n in json.loads(result)['nominals'] if n['name'] == 'LeftPosition')
        assert row['anchor']['name'] == 'Boxes' and row['constructible'] == within
        assert row.get('anchorField') == ('left' if within else None)

    source = SOURCE.read_text()
    declarations = source.split('pub proc boxes_new', 1)[0]
    open_proc = source.split('proc open_left', 1)[1].split('\nend', 1)[0]
    unpack_proc = source.split('proc read_left', 1)[1].split('\nend', 1)[0]
    opened = 'proc open_left' + open_proc + '\nend\n'
    read = 'proc read_left' + unpack_proc + '\nend\n'
    diagnostic = 'scoped field belongs to a different projection'
    join = '''  eq side 0 -> left right
left:
  ref.field child view left
  jump joined
right:
  ref.field child view right
joined:'''
    with tempfile.TemporaryDirectory() as dest:
        tmp = Path(dest)
        cases = {
            'pack_sibling': (opened.replace('child view left', 'child view right'), diagnostic),
            'unpack_sibling': (read.replace('child view left', 'child view right'), diagnostic),
            'pack_other_root': (opened.replace('view:ref<Boxes>', 'view:ref<Boxes> other:ref<Boxes>')
                                .replace('child view left', 'child other left'), diagnostic),
            'unpack_other_root': (read.replace('view:ref<Boxes>', 'view:ref<Boxes> other:ref<Boxes>')
                                  .replace('ok view value', 'ok view other value')
                                  .replace('child view left', 'child other left'), diagnostic),
            'joined_siblings': (opened.replace('view:ref<Boxes>', 'view:ref<Boxes> side:word')
                                .replace('  ref.field child view left', join), diagnostic),
            'drop_live_child': (opened.replace('  pack pos inner', '  drop child\n  pack pos inner'),
                                'has a live read span or reference'),
            'advance_other_owner': (read + '''proc wrong in a:ref<Boxes> b:ref<Boxes> pos:LeftPosition@a value?:word ok a b value err =
  call read_left b pos value ?
  return ok
end''', 'scoped record belongs to a different view'),
            'switch_on_error': ('''proc wrong in a:ref<Boxes> b:ref<Boxes> pos:LeftPosition@a out?:LeftPosition@b ok = err a b out
  move pos out
  return err
end''', 'scoped record belongs to a different view'),
            'unscoped_storage': ('record Leak nested:LeftPosition', 'cannot be stored or used as a type argument'),
            'storage_argument': ('record Leak values:slots<LeftPosition>', 'cannot be stored or used as a type argument'),
        }
        for name, (body, why) in cases.items():
            rejected(tmp/(name+'.vive'), declarations+body+'\n', why)
        rejected(tmp/'wrong_type.vive', declarations.replace('Position anchored Leaf ', 'Position anchored Boxes '),
                 "'LeftPosition.inner' needs an anchor of type 'Leaf' for 'via left'")
        rejected(tmp/'read_inner.vive', declarations.replace('via left inner:', 'via left read inner:'),
                 'nested position cannot be exposed')
        rejected(tmp/'missing.vive', declarations.replace('via left inner:', 'via absent inner:'),
                 "unknown or private scoped projection 'absent' in 'LeftPosition'")

        # The owned-export path must reject the wrapper even with an all-word payload.
        metadata, api = tmp/'metadata', tmp/'api'
        metadata.write_text('')
        api.write_text('type Boxes boxes_new boxes\ntype LeftPosition open_left pos\n'
                       'method Boxes new boxes_new -\nmethod Boxes position open_left view\n')
        output = tmp/'output'
        host = subprocess.run([BIN/'nativeOwn', SOURCE, api, metadata, output], capture_output=True, text=True)
        assert host.returncode == 1 and 'scoped owner requires a live shared view' in host.stderr, host
        assert not output.exists()
    print(f'2 field-selection histories, {len(cases)+3} rejected projections/storage paths and owning export refusal')


if __name__ == '__main__':
    check()
