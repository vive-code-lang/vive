"""Apply jointly checked edits and independently observe the resulting program."""
from pathlib import Path
import shutil
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tools import batch_edit as batch, edit


def case(name, args, result):
    status = 'err' if result is None else 'ok'
    return dict(entry=name, inputs=args, expect=dict(status=status, result=result))


def rejected(path, code, *plans, **options):
    before = {p: p.read_bytes() for p in path.parent.rglob('*.vive')}
    try:
        batch.apply(path, *plans, **options)
    except batch.Rejected as e:
        assert code == e.code, (e.code, e.details)
        assert all(p.read_bytes() == data for p, data in before.items())
        return e.details
    raise AssertionError('unexpected publication')


def scalar(directory):
    root = directory/'main.vive'
    helper = directory/'helper.vive'
    root.write_text('module main; import helper; pub go(x:helper.N) -> helper.N { return helper.step(x); }')
    helper.write_text('module helper; pub domain N = 0..255; pub step(x:N) -> N { return x; }')
    plan = batch.inspect(root, ['step', 'go'])
    plan['edits']['helper.vive::step']['declaration'] = 'pub step(x:N, y:N) -> N { return x + y; }'
    failure = rejected(root, 'E_ADMISSION', plan)
    assert failure['phase'] == 'proposed' and failure['diagnostic']['source'].endswith('main.vive')
    # A concurrent private declaration also renumbers the imported Core workers.
    helper.write_text(helper.read_text().replace('pub step', 'aside(x:N) -> N { return step(x); }\npub step'))
    plan['edits']['main.vive::go']['body'] = '{ return helper.step(x, 2); }'
    failure = rejected(root, 'E_ADMISSION', plan)
    assert failure['diagnostic']['source'].endswith('helper.vive')
    helper.write_text(helper.read_text().replace('return step(x)', 'return x'))
    plan['checks'] = [case('go', [3], 6)]
    failure = rejected(root, 'E_REFERENCE', plan, coverage=False)
    assert failure['proofs'] is None
    assert failure['tests']['reference'][0]['actual']['result'] == 5
    plan['checks'] = [case('go', [3], 5)]
    first, second = [{k: change} for k, change in plan['edits'].items()]
    result = batch.apply(root, dict(edits=first), dict(edits=second, checks=plan['checks']))
    assert 'aside' in helper.read_text()
    assert result['affected_callers'] == ['main.vive::go']
    assert 'value' in result['changed_contracts']['helper.vive::step']
    assert 'body' in rejected(root, 'E_STALE', plan)['conflicts'][0]['changed']
    plan = batch.inspect(root, ['go'])
    plan['edits']['main.vive::go']['body'] = '{ return x; } injected() -> helper.N { return 1; }'
    rejected(root, 'E_ENTRY', plan)


def logical_bodies(directory):
    root = directory/'defaults.vive'
    root.write_text('places: word\nprivate fn step(x:word, bump:word=1) -> r:word\n'
                    '  return x + bump\npub fn go x => step(x)?\n')
    plan = batch.inspect(root, ['step', 'go'])
    plan['edits']['defaults.vive::step']['body'] = '  return x + bump + 1'
    assert plan['edits']['defaults.vive::go']['expect']['header'] == 'pub fn go x '
    plan['edits']['defaults.vive::go']['body'] = '=> step(x + 2)?'
    plan['checks'] = [case('go', [3], 7)]
    batch.apply(root, plan)
    root.write_text('module sample;\nprivate fn step(x:word, bump:word=1) -> r:word = x + bump;\n'
                    'pub fn go(x:word) -> y:word = step(x)?;\n'
                    'pub run(x:Word) -> Word { return go(x); }\n')
    plan = batch.inspect(root, ['step', 'run'])
    plan['edits']['defaults.vive::step']['body'] = '= x + bump + 1;'
    plan['edits']['defaults.vive::run']['body'] = '{ return go(x + 1); }'
    plan['checks'] = [case('go', [3], 5), case('run', [3], 6)]
    batch.apply(root, plan)
    for default, marker, result in [('5', '=', 9), ('u8.max', '=>', 259)]:
        root.write_text(f'places: word\nfn count tag -> len, flags={default} {marker} tag\n'
                        'fn go x =>\n  n, flags = count(x)?\n  return n + flags\n')
        plan = batch.inspect(root, ['count'])
        plan['edits']['defaults.vive::count']['body'] = '= tag + 1'
        plan['checks'] = [case('go', [3], result)]
        batch.apply(root, plan)


def callee_permission(directory):
    root = directory/'permission.vive'
    # The physical caller and slot occupancy stay valid under either permission.
    source = ('fn observe(edit n:word) -> out:word = n\n'
              'proc go in val n:word out?:word ok = out err =\n'
              '  call observe n out ?\n  return ok\nend\n')
    root.write_text(source)
    plan = batch.inspect(root, ['go'])
    calls = plan['edits']['permission.vive::go']['expect']['calls']
    assert calls['permission.vive::observe']['logical']['edits'] == ['n']
    root.write_text(source.replace('edit n', 'n'))
    failure = rejected(root, 'E_STALE', plan, coverage=False)
    assert failure['conflicts'][0]['changed'] == ['calls']


def templates():
    path = ROOT/'surface/tests/inference/private-numeric-generics/candidate.vive'
    # A caller of one specialization pins the whole authored callee.
    caller = batch.inspect(path, ['run_count'])
    plan = batch.inspect(path, ['max'])
    plan['edits']['candidate.vive::max']['body'] = '{ return a; }'
    plan['checks'] = [case('run_count', [1, 2], 1), case('run_byte', [3, 201], 3)]
    result = batch.apply(path, caller, plan, preview=True)
    assert len(result['affected_callers']) == 5


def movement(directory):
    manifest = directory/'vive.toml'
    manifest.write_text('[package]\nlanguage="1"\nname="math"\nversion="1"\nsources=["a.vive","b.vive","c.vive"]\n'
                        '[test]\noverflow="go"\n')
    a, b = directory/'a.vive', directory/'b.vive'
    a.write_text('arithmetic wrapping\nfn plus(val x:word) -> y:word\n  return x + 1\n')
    b.write_text('fn less(val x:word) -> y:word = x - 1\n')
    (directory/'c.vive').write_text('import a.vive\nimport b.vive\nfn go() -> y:word = plus(0xffffffffffffffff)?\n')
    snapshot = batch.inspect(manifest, ['plus', 'less'])
    checks = dict(edits={}, checks=[case('plus', [2**64-2], 2**64-1)])
    current = batch.apply(manifest, snapshot, checks, preview=True)
    assert current['tests']['reference'][0]['actual']['result'] == str(2**64-1)
    assert not current['files']
    moves = dict(edits={'a.vive::plus': {'move_to': 'b.vive'}, 'b.vive::less': {'move_to': 'a.vive'}},
                 checks=[case('go', [], 0), case('less', [0], None)])
    rejected(manifest, 'E_ARGUMENT', moves)
    rejected(manifest, 'E_CONFLICT', snapshot, moves, dict(edits={'a.vive::plus': {'delete': True}}))
    rejected(manifest, 'E_CONFLICT', snapshot, dict(edits={'a.vive::plus': {'expect': None}}))
    old = (a.read_bytes(), b.read_bytes())
    a.write_bytes(old[0].replace(b'wrapping', b'checked'))
    assert 'arithmetic' in rejected(manifest, 'E_STALE', snapshot, moves)['conflicts'][0]['changed']
    a.write_bytes(old[0])
    replace = edit.os.replace

    def fail_second(src, dest):
        if dest == b:
            raise OSError('cannot replace b')
        replace(src, dest)

    with patch.object(edit.os, 'replace', fail_second):
        try:
            batch.apply(manifest, moves, snapshot)
        except OSError as e:
            assert str(e) == 'cannot replace b'
        else:
            raise AssertionError('expected failed publication')
    assert old == (a.read_bytes(), b.read_bytes())
    result = batch.apply(manifest, snapshot, moves)
    assert not result['changed_contracts']
    assert result['tests']['native']['affected'][0]['test'] == 'overflow'
    assert result['proofs']['go']['proofs']['referenceFrame']['status'] == 'proved'
    assert all(row['passed'] for row in result['tests']['reference'])
    removal = batch.inspect(manifest, ['go'])
    removal['edits']['c.vive::go']['delete'] = True
    assert rejected(manifest, 'E_ENTRY', removal)['targets'] == [('math@1', 'test', 'overflow')]


def packages(directory):
    provider, client = directory/'provider', directory/'client'
    for package in (provider, client):
        package.mkdir()
        manifest = f'[package]\nlanguage="1"\nname="{package.name}"\nversion="1"\n'
        if package == client:
            manifest += '[dependencies]\nprovider="../provider"\n'
        (package/'vive.toml').write_text(manifest)
    (provider/'lib.vive').write_text('fn read(x:word) -> y:word = x\n')
    (client/'lib.vive').write_text('fn go() -> result:word = read(4)?\n')
    plan = batch.inspect(client, ['go', 'read'])
    plan['edits']['../provider/lib.vive::read']['declaration'] = 'fn read(x y:word) -> z:word = x + y'
    plan['edits']['lib.vive::go']['body'] = '= both()?'
    plan['edits']['lib.vive::both'] = dict(expect=None, declaration='private both() -> x:word = read(4,5)?')
    plan['checks'] = [case('go', [], 9)]
    result = batch.apply(client, plan)
    assert result['changed_calls']['lib.vive::go']['after'] == ['lib.vive::both']
    assert result['affected_callers'] == ['lib.vive::both', 'lib.vive::go']


def local_override(directory):
    root = directory/'choose.vive'
    root.write_text('module choose; import std.order as o; pub pick(a b:Word) -> Word => a;')
    plan = batch.inspect(root, ['pick'])
    plan['edits']['choose.vive::pick']['body'] = '=> o.max(a,b);'
    plan['checks'] = [case('pick', [3, 4], 4)]
    stage = edit.stage

    def install(*args):
        local = directory/'std/order.vive'
        local.parent.mkdir()
        local.write_text('module std.order; pub max[T](a b:T) -> T => a;')
        return stage(*args)

    with patch.object(edit, 'stage', install):
        rejected(root, 'E_STALE', plan, coverage=False)


def shared_interface(directory):
    root = directory/'mixed'
    shutil.copytree(ROOT/'core/tests/integration/packages/mixed', root)
    plan = batch.inspect(root, ['interface.vive::valid', 'policy.vive::valid', 'accept'])
    plan['edits']['interface.vive::valid']['header'] = 'pub valid(view input:Bytes, index:Word, extra:Word) -> Bool;'
    plan['edits']['policy.vive::valid']['header'] = 'implements valid(input, index, extra) '
    plan['edits']['client.vive::accept']['body'] = '  call packet.valid input index index answer ?\n  return ok\nend'
    plan['checks'] = [case('packet.accept', ['hex:01000000', 0], 1)]
    result = batch.apply(root, plan, preview=True)
    assert 'extra' not in (root/'interface.vive').read_text()
    assert result['changed_contracts']['policy.vive::valid']['value']['after']['params'][-1][0] == 'extra'
    assert result['affected_callers'] == ['client.vive::accept']
    assert batch.apply(root, plan)['status'] == 'applied'


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        scalar(directory)
        logical_bodies(directory)
        callee_permission(directory)
        templates()
        movement(directory)
        packages(directory)
        shared_interface(directory)
        local_override(directory)
    print('Joint admission, scoped conflicts, Reference cases, arithmetic moves and rollback passed')
