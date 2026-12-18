"""Exercise saved module and block edits using only the Core driver."""
import json
from pathlib import Path
import tempfile

from optimizer_tools import CORE, VIVE, opt


def worker(snapshot, name):
    return json.loads(opt('replay', snapshot, '--proc', name, '--through', 'input', '--json'))['worker']


def edit_anonymous_result(tmp):
    source = tmp/'generic.vive'
    source.write_text('fn plus<T>(tag:T, x:word):word => x +% 7\n'
                      'pub fn main(tag x:word):word => plus(tag,x)\n')
    captured, changed = tmp/'generic.vir', tmp/'changed.vir'
    opt('repro', source, 'main', '--out', captured)
    frames = json.loads(captured.read_text())['frames']
    add = next(b['instruction'] for f in frames for b in f['blocks'] if b['instruction'].startswith('add '))
    opt('edit', captured, '--proc', 'plus<word>', '--at', add,
        '--replace', add + ' # original offset', '--out', changed)
    report = json.loads(opt('replay', changed, '--through', 'input', '--json'))
    assert 'plus<word>' in dict(report['instances'])
    opt('edit', captured, '--proc', 'plus<word>', '--at', add,
        '--replace', add.removesuffix('7') + '11 # new offset', '--out', changed)
    run = json.loads(opt('probe', changed, '--', '5', '3'))
    assert run['match'] and run['native']['result'] == 14


def edit_call_policy(tmp):
    source = tmp/'reader.vive'
    source.write_text('extern c threadsafe proc read_fd = reader effect read@fd in fd:word ok = err =\n'
                      'pub proc entry in fd:word ok = err =\n  call read_fd fd ?\n  return ok\nend\n')
    saved = tmp/'reader.vir'
    opt('repro', source, 'entry', '--out', saved)
    edit = ('edit', saved, '--at', '0', '--out', saved, '--replace')
    assert 'isolated call' in opt(*edit, '  call.isolated\tread_fd fd', fail=True)
    opt(*edit, 'call.permit[read@fd] read_fd fd')
    opt('replay', saved, '--through', 'input')


def edit_private_calls(tmp):
    (tmp/'offset.vive').write_text(
        'proc helper in x:word ok = err =\n  add x x 3\n  return ok\nend\n'
        'pub method adjust<T>(x:T) ok = err =\nbind adjust<word> helper\n'
        'pub family Offset(name)\n  pub proc {name} in x:word ok = err =\n'
        '    locals y:word\n    set y 7\n    call adjust<word> x ?\n    return ok\n  end\n')
    (tmp/'scale.vive').write_text(
        'proc helper in x:word ok = err =\n  mul x x 5\n  return ok\nend\n'
        'pub proc scale in x:word ok = err =\n  call helper x ?\n  return ok\nend\n')
    source, saved = tmp/'twice.vive', tmp/'twice.vir'
    source.write_text('import offset (Offset), scale (scale)\ninstantiate Offset(offset)\n'
                      'pub proc main in out?:word ok out err out\n'
                      '  set out 1\n  call offset out ?\n  call scale out ?\n  return ok\nend\n')
    opt('repro', source, 'main', '--out', saved)
    opt('edit', saved, '--at', 'set out 1', '--replace', 'set out 2', '--out', saved)
    assert json.loads(opt('replay', saved, '--emit', 'reference'))['result'] == 25
    calls = {f['name']: b['instruction'] for f in json.loads(saved.read_text())['frames']
             for b in f['blocks'] if b['instruction'].startswith('call ')}
    ambiguous = opt('replay', saved, '--proc', 'helper', fail=True)
    assert 'helper' in ambiguous and 'ambiguous' in ambiguous, ambiguous
    opt('edit', saved, '--proc', 'offset', '--at', 'set y 7', '--replace', 'set y 8', '--out', saved)
    offset = calls[worker(saved, 'offset')]
    edit = ('edit', saved, '--proc', 'offset', '--at', offset, '--out', saved, '--replace')
    opt(*edit, calls[worker(saved, 'scale')], fail=True)
    opt(*edit, offset.removesuffix(' x') + ' y')
    run = json.loads(opt('probe', saved))
    assert run['match'] and run['native']['result'] == 10


def edit_call_operands(tmp):
    source, saved = tmp/'window.vive', tmp/'window.vir'
    source.write_text("""frame Pair with:word else:word
proc first in a:word b:word src:bytes out?:word ok = out err =
  bytes.load out src 0 ?
  add out out a
  add out out b
  return ok
end
pub proc probe in with:word else:word src:bytes val i:word out?:word ok = out err =
  locals size:word
  add i i 1
  set size i
  call first %Pair src[i,size] out ?
  add out out 1
  return ok
end
""")
    args = ('--', '20', '3', 'hex:0102', '0')
    opt('repro', source, 'probe', '--out', saved)
    opt('edit', saved, '--at', 'add out out 1', '--replace', 'add out out 5', '--out', saved)
    assert json.loads(opt('replay', saved, '--emit', 'reference', *args))['result'] == 30
    # Size initially equals the working index. Widen only the size and the call must refuse.
    opt('edit', saved, '--at', 'set size', '--replace', 'set size 2', '--out', saved)
    assert json.loads(opt('replay', saved, '--emit', 'reference', *args))['status'] == 'err'
    call = next(b['instruction'] for b in json.loads(saved.read_text())['frames'][0]['blocks']
                if b['instruction'].startswith('call '))
    opt('edit', saved, '--at', call, '--replace', call.replace(',size]', ',1]'), '--out', saved)
    run = json.loads(opt('probe', saved, *args))
    assert run['match'] and run['native']['result'] == 30


def edit_control_flow(tmp):
    saved = tmp/'dispatch.vir'
    opt('repro', CORE/'examples/dispatch.vive', 'main', '--out', saved)
    raw = json.loads(saved.read_text())
    branch = next(b for b in raw['frames'][0]['blocks'] if b['instruction'].startswith('branch '))
    yes, no = branch['refusal'], branch['success']
    branch.update(success=yes, refusal=no)
    saved.write_text(json.dumps(raw))
    assert f'choice -> ok ^{yes}, err ^{no}' in opt('replay', saved, '--through', 'input')


def edit_borrowed_comparison(tmp):
    saved = tmp/'rows.vir'
    opt('repro', CORE/'examples/compare_windows.vive', 'demo', '--out', saved)
    blocks = json.loads(saved.read_text())['frames'][0]['blocks']
    first = next(b['instruction'] for b in blocks if b['instruction'].endswith(' 5'))
    # Equal versions make the shifted windows equal. The negated guard must refuse.
    opt('edit', saved, '--at', first, '--replace', first.removesuffix('5') + '9', '--out', saved)
    run = json.loads(opt('probe', saved))
    assert run['match'] and run['native']['status'] == 'err'


def edit_banked_worker(tmp):
    saved = tmp/'banks.vir'
    opt('repro', CORE/'tests/integration/linked_calls/banks.vive', 'main', '--out', saved)
    opt('edit', saved, '--at', 'add right right 1', '--replace', 'add right right 5', '--out', saved)
    # Cleanup in erase must preserve the caller's 30 while remember's bank holds 33.
    run = json.loads(opt('probe', saved))
    assert run['match'] and run['native']['result'] == [33, 35]


def edit_layout_and_table(tmp):
    source, saved = tmp/'lookup.vive', tmp/'lookup.vir'
    source.write_text('table values u8\n  4 7\nrecord Pair x:word y:word\n'
                      'pub proc main in n:word out?:word ok = out err =\n'
                      '  call values n ?\n  type.size out Pair\n  add out out n\n  return ok\nend\n')
    opt('repro', source, 'main', '--out', saved)
    source.unlink()
    # An annotation must preserve the issued table and layout, even after a real edit.
    opt('edit', saved, '--proc', 'values', '--at', 'table.lookup',
        '--replace', 'table.lookup index # two values', '--out', saved)
    opt('edit', saved, '--at', 'type.size', '--replace', 'type.size  out Pair', '--out', saved)
    opt('edit', saved, '--proc', 'values', '--at', 'return err', '--replace', 'return ok', '--out', saved)
    opt('edit', saved, '--at', 'add out', '--replace', 'mul out out n', '--out', saved)
    run = json.loads(opt('probe', saved, '--', '1'))
    assert run['match'] and run['native']['result'] == 16 * 7


def bundled_value_snapshot(tmp):
    source = tmp / 'text.vive'
    source.write_text("""import std.utf8 (utf8_validate), std.byte_ranges (byte_require_equal)
pub fn same(x y:bytes):word
  if try invoke utf8_validate(x, n, width)
    if try byte_require_equal(x,y)
      return 1
  return 0
""")
    snapshot = tmp / 'text.vir'
    opt('repro', source, 'same', '--out', snapshot)
    source.unlink()
    for left, right, result in [('61', '61', 1), ('ff', 'ff', 0), ('61', '62', 0)]:
        observed = opt('replay', snapshot, 'same', '--emit', 'reference',
                       '--', f'hex:{left}', f'hex:{right}')
        assert json.loads(observed) == {'status': 'ok', 'result': result}


def loan_snapshot(tmp):
    source = CORE / 'bench/paired-positions/walk.vive'
    snap = tmp / 'loans.vir'
    opt('repro', source, 'pair_run', '--out', snap)
    saved = json.loads(snap.read_text())
    roles = [slot for frame in saved['frames'] for slot in frame['slots'] if slot.get('pairedFrom')]
    assert roles
    for slot in roles:
        left, right = slot.pop('pairedFrom')
        assert slot['origins'] == [left, right]
        slot['origins'] = [left]
    snap.write_text(json.dumps(saved))
    opt('replay', snap, 'pair_run', '--through', 'input')
    roles[0]['origins'] = []
    snap.write_text(json.dumps(saved))
    assert 'frame disagrees' in opt('replay', snap, 'pair_run', fail=True)


def imported_workers(tmp):
    src = CORE/'tests/integration/tooling/middle.vive'
    saved = tmp/'import.vir'
    opt('repro', src, 'calculate', '--out', saved)
    frames = json.loads(saved.read_text())['frames']
    add = next(b['instruction'] for f in frames for b in f['blocks'] if b['instruction'].startswith('add '))
    opt('edit', saved, '--proc', 'increment', '--at', add, '--replace', add.removesuffix('7') + '11', '--out', saved)
    run = json.loads(opt('probe', saved, '--', '3'))
    assert run['match'] and run['native']['result'] == 14

    src = CORE/'tests/integration/loop_qualification/linear_fold.vive'
    opt('repro', src, 'ieee_bits', '--out', saved)
    assert worker(saved, 'ieee_bits') == worker(saved, 'update_bits')

    src = CORE/'tests/integration/typed_modules/consumer.vive'
    inspect = ('inspect', src, 'exercise', '--through', 'input', '--proc')
    chosen = json.loads(opt(*inspect, 'init<owner>', '--json'))
    short = json.loads(opt(*inspect, 'init', '--json'))
    assert short['worker'] == chosen['worker']


def linked_edit(tmp):
    src, dep = tmp/'input.vive', tmp/'read.vive'
    dep.write_text('pub proc plus in x:word y?:word ok = y err =\n  add y x 7\n  return ok\nend\n')
    src.write_text('import read (plus)\npub proc apply in x:word y?:word ok = y err =\n'
                   '  call plus x y ?\n  return ok\nend\n')
    snap, changed = tmp/'input.vir', tmp/'changed.vir'
    opt('repro', src, 'apply', '--out', snap)
    original = opt('inspect', src, 'apply', '--through', 'input', '--proc', 'plus')
    dep.write_text("invalid replacement\n")
    assert opt('replay', snap, 'apply', '--through', 'input', '--proc', 'plus') == original
    opt('edit', snap, 'apply', '--proc', 'plus', '--at', 'line:2', '--replace', 'add y x 11', '--out', changed)
    probe = json.loads(opt('probe', changed, 'apply', '--', '3'))
    assert probe['match'] and probe['native']['result'] == 14
    assert json.loads(opt('replay', snap, 'apply', '--emit', 'reference', '--', '3'))['result'] == 10
    # Rebuild a saved declaration after deleting the original module.
    raw = json.loads(snap.read_text())
    dep_module = next(m for m in raw['modules'] if m['origin'].endswith('/read.vive'))
    dep_module['lines'][1:2] = ['  locals offset:word', '  set offset 19', '  add y x offset']
    stale, scratch = tmp/'decl.vir', tmp/'fresh.vir'
    stale.write_text(json.dumps(raw))
    opt('replay', stale, '--through', 'input', fail=True)
    opt('refresh', stale, '--out', scratch)
    assert json.loads(opt('replay', scratch, '--emit', 'reference', '--', '3'))['result'] == 22
    oracle = tmp/'oracle'
    oracle.write_text('#!/usr/bin/env python3\nimport json, subprocess, sys\n'
                      f'cmd = [{str(VIVE)!r}, "opt", "replay", *sys.argv[1:3], "--emit", "reference", "--", *sys.argv[3:]]\n'
                      'sys.exit(int(json.loads(subprocess.check_output(cmd))["result"] != 14))\n')
    oracle.chmod(0o755)
    opt('reduce', changed, '--oracle', oracle, '--out', scratch, '--', '3')
    assert json.loads(opt('probe', scratch, '--', '3'))['native']['result'] == 14
    raw = json.loads(changed.read_text())
    plus = worker(changed, 'plus')
    blocks = next(f['blocks'] for f in raw['frames'] if f['name'] == plus)
    blocks[0]['success'] = 99
    changed.write_text(json.dumps(raw))
    assert 'outside the procedure' in opt('replay', changed, 'apply', fail=True)


def main():
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        loan_snapshot(tmp)
        bundled_value_snapshot(tmp)
        imported_workers(tmp)
        linked_edit(tmp)
        edit_anonymous_result(tmp)
        edit_call_policy(tmp)
        edit_private_calls(tmp)
        edit_call_operands(tmp)
        edit_control_flow(tmp)
        edit_borrowed_comparison(tmp)
        edit_banked_worker(tmp)
        edit_layout_and_table(tmp)
    print('Optimizer snapshots, block edits, linked replay and oracle reduction passed.')


if __name__ == '__main__':
    main()
