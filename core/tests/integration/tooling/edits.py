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


def json_values(directory):
    source = directory/'observations.vive'
    shutil.copyfile(ROOT/'surface/spec/examples/observations.vive', source)
    hit = dict(tag='Hit', payload=[dict(count=2**64-1, temp='bits:2147483648', flags=[True, False])])
    checks = [case('echo', [hit], hit),
              dict(entry='reset', inputs=['-0.0', False],
                   expect=dict(status='ok', result=0, edits={'x': 2**63})),
              dict(entry='replace', inputs=['hex:aa', 9],
                   expect=dict(status='err', result=None, error=11, mutableBytes=[[42]]))]
    batch.apply(source, dict(edits={}, checks=checks), preview=True, coverage=False)


def scalar(directory):
    root = directory/'main.vive'
    helper = directory/'helper.vive'
    root.write_text('import helper\npub fn go(x:helper.N):helper.N => helper.step(x)\n')
    helper.write_text('pub domain N = 0..=255\npub fn step(x:N):N => x\n')
    plan = batch.inspect(root, ['step', 'go'])
    plan['edits']['helper.vive::step']['declaration'] = 'pub fn step(x y:N):N => x + y'
    failure = rejected(root, 'E_ADMISSION', plan)
    assert failure['phase'] == 'proposed' and failure['diagnostic']['source'].endswith('main.vive')
    # An intervening helper calls the original signature.
    helper.write_text(helper.read_text().replace('pub fn step', 'fn aside(x:N):N => step(x)\npub fn step'))
    plan['edits']['main.vive::go']['body'] = '=> helper.step(x, 2)'
    failure = rejected(root, 'E_ADMISSION', plan)
    assert failure['diagnostic']['source'].endswith('helper.vive')
    helper.write_text(helper.read_text().replace('=> step(x)', '=> x'))
    plan['checks'] = [case('go', [3], 6)]
    failure = rejected(root, 'E_REFERENCE', plan, coverage=False)
    assert failure['proofs'] is None
    assert failure['tests']['reference'][0]['actual']['result'] == 5
    plan['checks'] = [case('go', [3], 5)]
    first, second = [{k: change} for k, change in plan['edits'].items()]
    result = batch.apply(root, dict(edits=first), dict(edits=second, checks=plan['checks']))
    assert 'aside' in helper.read_text()
    assert result['affected_callers'] == ['main.vive::go']
    assert 'logical' in result['changed_contracts']['helper.vive::step']
    assert 'body' in rejected(root, 'E_STALE', plan)['conflicts'][0]['changed']
    plan = batch.inspect(root, ['go'])
    plan['edits']['main.vive::go']['body'] = '=> x\nfn injected():helper.N => 1'
    rejected(root, 'E_ENTRY', plan)


def applied_result(directory):
    root = directory/'sizes.vive'
    root.write_text('record Key<I> value:word derive copy forget\npub fn pick():Key<u8> => .(1)\n'
                    'fn measure<I>(x:Key<I>,n:I):word => sizeof<I>()\n'
                    'pub fn main():word => measure(pick(),0)\n')
    plan = batch.inspect(root, ['pick'])
    plan['edits']['sizes.vive::pick']['declaration'] = 'pub fn pick():Key<u16> => .(1)'
    plan['checks'] = [case('main', [], 2)]
    result = batch.apply(root, plan, preview=True, coverage=False)
    assert 'logical' in result['changed_contracts']['sizes.vive::pick']


def logical_bodies(directory):
    root = directory/'defaults.vive'
    root.write_text('places: word\nfn step(x:word, bump:word=1) -> r:word\n'
                    '  return x + bump\npub fn go x => step(x)\n')
    plan = batch.inspect(root, ['step', 'go'])
    plan['edits']['defaults.vive::step']['body'] = '  return x + bump + 1'
    assert plan['edits']['defaults.vive::go']['expect']['header'] == 'pub fn go x '
    plan['edits']['defaults.vive::go']['body'] = '=> step(x + 2)'
    plan['checks'] = [case('go', [3], 7)]
    batch.apply(root, plan)
    root.write_text('fn step(x:word, bump:word=1) -> r:word => x + bump\n'
                    'pub fn go(x:word) -> y:word => step(x)\n'
                    'pub fn run(x:word):word\n  return go(x)\n')
    plan = batch.inspect(root, ['step', 'run'])
    plan['edits']['defaults.vive::step']['body'] = '=> x + bump + 1'
    plan['edits']['defaults.vive::run']['body'] = '  return go(x + 1)'
    plan['checks'] = [case('go', [3], 5), case('run', [3], 6)]
    batch.apply(root, plan)
    for default, result in [('5', 9), ('u8.max', 259)]:
        root.write_text(f'places: word\nfn count tag -> len, flags={default} => tag\n'
                        'pub fn go x -> result\n  n, flags := count(x)\n  return n + flags\n')
        plan = batch.inspect(root, ['count'])
        plan['edits']['defaults.vive::count']['body'] = '=> tag + 1'
        plan['checks'] = [case('go', [3], result)]
        batch.apply(root, plan)

    # A body edit on a generated child worker can exclude an i8 caller.
    root.write_text('pub fn visit<T:integer>(edit child:mutslice<word>, n:T):word => if n == 1 then 1 else 0\n')
    plan = batch.inspect(root, ['visit'])
    plan['edits']['defaults.vive::visit']['body'] = '=> if n == 128 then 1 else 0'
    result = batch.apply(root, plan, preview=True, coverage=False)
    assert 'requirements' in result['changed_contracts']['defaults.vive::visit']


def callee_permission(directory):
    root = directory/'permission.vive'
    # The physical caller and slot occupancy stay valid under either permission.
    source = ('fn observe(edit n:word) -> out:word => n\n'
              'pub proc go in val n:word out?:word ok = out err =\n'
              '  call observe n out ?\n  return ok\nend\n')
    root.write_text(source)
    plan = batch.inspect(root, ['go'])
    calls = plan['edits']['permission.vive::go']['expect']['calls']
    assert calls['permission.vive::observe']['logical']['formals'][0] == ['n', 'edit']
    root.write_text(source.replace('edit n', 'n'))
    failure = rejected(root, 'E_STALE', plan, coverage=False)
    assert failure['conflicts'][0]['changed'] == ['calls']


def templates():
    path = ROOT/'surface/tests/inference/private-numeric-generics/candidate.vive'
    # A caller of one specialization pins the whole authored callee.
    caller = batch.inspect(path, ['run_count'])
    plan = batch.inspect(path, ['max'])
    plan['edits']['candidate.vive::max']['body'] = '  return a'
    plan['checks'] = [case('run_count', [1, 2], 1), case('run_byte', [3, 201], 3)]
    result = batch.apply(path, caller, plan, preview=True)
    assert len(result['affected_callers']) == 5


def movement(directory):
    manifest = directory/'vive.toml'
    manifest.write_text('[package]\nlanguage="1"\nname="math"\nversion="1"\nsources=["a.vive","b.vive","c.vive"]\n'
                        '[test]\noverflow="go"\n')
    a, b = directory/'a.vive', directory/'b.vive'
    a.write_text('arithmetic wrapping\npub fn plus(val x:word) -> y:word\n  return x + 1\n')
    b.write_text('pub fn less(val x:word) -> y:word => x - 1\n')
    (directory/'c.vive').write_text('import proc plus\npub fn go() -> y:word => plus(0xffffffffffffffff)\n')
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
    caller = next(row for row in result['proofs'].values() if row['selector'] == 'c.vive::go')
    assert caller['proofs']['referenceFrame']['status'] == 'proved'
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
    (provider/'lib.vive').write_text('pub fn read(x:word) -> y:word => x\n')
    (client/'lib.vive').write_text('import provider (read)\npub fn go() -> result:word => read(4)\n')
    plan = batch.inspect(client, ['go', 'read'])
    plan['edits']['../provider/lib.vive::read']['declaration'] = 'pub fn read(x y:word) -> z:word => x + y'
    plan['edits']['lib.vive::go']['body'] = '=> both()'
    plan['edits']['lib.vive::both'] = dict(expect=None, declaration='fn both() -> x:word => read(4,5)')
    plan['checks'] = [case('go', [], 9)]
    result = batch.apply(client, plan)
    assert result['changed_calls']['lib.vive::go']['after'] == ['lib.vive::both']
    assert result['affected_callers'] == ['lib.vive::both', 'lib.vive::go']


def moved_provider(directory):
    root = directory/'choose.vive'
    order = directory/'order.vive'
    for name in ('first', 'second'):
        (directory/(name + '.vive')).write_text('pub fn highest(a b:word):word => max(a, b)\n')
    order.symlink_to('first.vive')
    root.write_text('import order as o\npub fn pick(a b:word):word => a\n')
    plan = batch.inspect(root, ['pick'])
    plan['edits']['choose.vive::pick']['body'] = '=> o.highest(a, b)'
    plan['checks'] = [case('pick', [3, 4], 4)]
    stage = edit.stage

    def move(*args):
        # Even identical source must not switch providers during publication.
        order.unlink()
        order.symlink_to('second.vive')
        return stage(*args)

    with patch.object(edit, 'stage', move):
        rejected(root, 'E_STALE', plan, coverage=False)


def shared_interface(directory):
    root = directory/'mixed'
    shutil.copytree(ROOT/'core/tests/integration/packages/mixed', root)
    plan = batch.inspect(root, ['interface.vive::valid', 'policy.vive::valid', 'accept'])
    plan['edits']['interface.vive::valid']['header'] = 'pub fn valid(input:bytes, index extra:word):bool'
    plan['edits']['policy.vive::valid']['header'] = 'implements valid(src, pos, extra)\n'
    plan['edits']['client.vive::accept']['body'] = '  call valid input index index answer ?\n  return ok\nend'
    plan['checks'] = [case('packet.accept', ['hex:01000000', 0], 1)]
    result = batch.apply(root, plan, preview=True)
    assert 'extra' not in (root/'interface.vive').read_text()
    assert result['changed_contracts']['policy.vive::valid']['logical']['after']['formals'][2] == ['extra', 'read']
    assert result['affected_callers'] == ['client.vive::accept']
    assert batch.apply(root, plan)['status'] == 'applied'


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        scalar(directory)
        applied_result(directory)
        json_values(directory)
        logical_bodies(directory)
        callee_permission(directory)
        templates()
        movement(directory)
        packages(directory)
        shared_interface(directory)
        moved_provider(directory)
    print('Joint admission, scoped conflicts, Reference cases, arithmetic moves and rollback passed')
