"""Exercise portable optimizer graphs and observations through the shipped tools."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

CORE = Path(__file__).resolve().parents[2]
VIVE = CORE/'.lake/build/bin/vive'


def opt(*args, fail=False, status=0):
    result = subprocess.run([VIVE, 'opt', *args], capture_output=True, text=True)
    if fail:
        assert result.returncode, result.stdout
        return result.stderr
    assert result.returncode == status, (result.stderr, result.stdout)
    return result.stdout


def dev_probe(*args):
    run = subprocess.run([sys.executable, CORE.parent/'dev', 'probe', *args],
                         capture_output=True, text=True)
    assert run.returncode == 0, (run.stderr, run.stdout)
    return json.loads(run.stdout)


def partitioned_bounds(tmp):
    source = tmp/'views.vive'
    views = [f'v{i}' for i in range(40)]
    args = ' '.join(f'{v}:bytes' for v in [*views, 'raw'])
    lines = [f'proc read_many in {args} out?:word ok = out err =',
             '  locals n:word sum:word x:word', '  set sum 0']
    for v in views:
        lines.extend([f'  bytes.len n {v}', '  le 4 n ?', f'  bytes.load x {v} 3 ?', '  add sum sum x'])
    lines.extend(['  bytes.load x raw 3 ?', '  add out sum x', '  return ok', 'end'])
    source.write_text('\n'.join(lines))
    report = json.loads(opt('inspect', source, 'read_many', '--json'))
    assert [a['proved'] for a in report['accesses']] == [True]*40 + [False]
    site = ['--at', 'bytes.load x v39']
    details = json.loads(opt('inspect', source, 'read_many', *site, '--json'))['accesses'][0]
    assert any('v39' in step['source'] for step in details['evidence'])
    separate = json.loads(opt('inspect', source, 'read_many', *site, '--without', 'accesses', '--json'))
    assert separate['accesses'][0]['certifiedGroups'][0]['gap'] >= 4
    small = tmp/'views.vir'
    opt('reduce', source, 'read_many', *site, '--keep', 'proved', '--out', small)
    assert len(json.loads(small.read_text())['frames'][0]['blocks']) < len(views)
    selected = json.loads(opt('replay', small, *site, '--json'))['accesses'][0]
    assert selected['proved']
    assert (selected['location'], selected['required'], selected['producer']) == (details['location'], details['required'], details['producer'])


def window_calls(tmp):
    source = tmp/'windows.vive'
    source.write_text("""proc fields in data:mutbytes ok = err =
  bytes.write data 0 u16le 513 ?
  bytes.write data 2 u16le 1027 ?
  return ok
end
proc forward in data:mutbytes ok = err =
  call fields data ?
  return ok
end
proc observed in data:mutbytes ok = err =
  locals x:word
  bytes.load x data 1 ?
  call forward data ?
  return ok
end
proc rows in data:mutbytes ok = err =
  call forward data[0,4] ?
  call forward data[4,3] ?
  return ok
end
""")
    def bounds(root):
        report = json.loads(opt('inspect', source, root, '--proc', 'fields', '--json'))
        return [a['proved'] for a in report['accesses']]

    assert bounds('rows') == bounds('observed') == [True, False]
    assert bounds('fields') == [False, False]
    for n, prefix in [(6, [1,2,3,4]), (8, [1,2,3,4,1,2])]:
        obs = json.loads(opt('probe', source, 'rows', '--', 'hex:'+'aa'*n))
        assert obs['match'] and obs['native']['status'] == 'err'
        assert obs['native']['mutableBytes'] == [prefix + [170]*(n-len(prefix))]


def repeated_byte_results(tmp):
    source = tmp/'results.vive'
    program = """proc pick in src:bytes first?:{view}@src second?:{view}@src ok = first second err =
  bytes.window second src 0 2 ?
  bytes.window first src 0 1 else crash
  return ok
crash:
  fault
end

proc main in out?:word ok = out err =
  locals result:{view}
  call pick "abc" result result ?
  bytes.len out result
  return ok
end
"""
    # The caller receives the second formal, even when it was written first.
    for view in ('bytes<u16le>', 'bytes'):
        source.write_text(program.format(view=view))
        seen = json.loads(opt('probe', source, 'main'))
        assert seen['match'] and seen['native']['result'] == 2, seen
    # If the last formal returns vacant, reading it is an ownership error.
    source.write_text(source.read_text().replace('ok = first second err =', 'ok = first err = second')
                      .replace('  bytes.window second src 0 2 ?\n', ''))
    error = subprocess.run([VIVE, 'check', source], capture_output=True, text=True)
    assert error.returncode and "'result' is not definitely live" in error.stderr, error.stderr


def joined_accesses(tmp):
    source = tmp/'joined.vive'
    source.write_text("""private proc put in data:mutbytes value:word ok = err =
  bytes.store data 0 value ?
  return ok
end

proc joined_writes in a:mutbytes b:mutbytes c:mutbytes x:word y:word ok = err =
  parallel put a x | put b y -> joined failed failed failed failed
joined:
  call put c x ?
  return ok
failed:
  return err
end
""")
    # The same worker is called concurrently and once after the join.
    report = json.loads(opt('inspect', source, 'joined_writes', '--through', 'accesses', '--json'))
    assert report['ssa'].count('byteStore ') == 1
    for b, status, written in [('00', 'ok', [[41], [73], [41]]), ('', 'err', [[41], [], [0]])]:
        run = json.loads(opt('probe', source, 'joined_writes', '--', 'hex:00', 'hex:'+b, 'hex:00', '41', '73'))
        assert run['match'] and run['native']['status'] == status
        assert run['native']['mutableBytes'] == written


def word_guards(tmp):
    source = tmp/'same.vive'
    source.write_text('proc same in x:word ok = err =\n  locals y:word\n  add y x 0\n  le x y ?\n  return ok\nend\n')
    guard, = json.loads(opt('inspect', source, 'same', '--through', 'guards', '--json'))['solver']['guards']
    assert guard['decision'] is True
    source = CORE/'tests/integration/checked_optimizer/accesses.vive'
    report = json.loads(opt('inspect', source, 'guarded_byte', '--through', 'guards',
                            '--at', ' 17', '--json'))['solver']
    entry, joined = report['guards']
    assert entry['decision'] is None and joined['decision'] is True
    assert len(joined['left']['origins']) == 2
    for value, result in [('17', 17), ('37', 5)]:
        run = json.loads(opt('probe', source, 'guarded_byte', '--', 'hex:00', value))
        assert run['match'] and run['native']['result'] == result


def word_instructions():
    packed = CORE/'tests/integration/source_forms/packed_words.vive'
    lines = opt('inspect', packed, 'main', '--through', 'input', '--at', 'lane.').splitlines()
    diff, total = [line.split(' = ') for line in lines]
    assert diff[1].startswith('lane.absdiff ') and diff[1].endswith(' 8')
    assert total[1] == f'lane.reduce_add {diff[0].partition("] ")[2]} 8'
    opus = CORE/'tests/fixtures/media/opus.vive'
    shift = opt('inspect', opus, 'opus_head', '--through', 'input', '--at', 'sar')
    assert ' = sar ' in shift and shift.rstrip().endswith(' 0 16')


def edit_anonymous_result(tmp):
    source = tmp/'generic.vive'
    source.write_text('private fn plus<T>(tag:T, x:word): word = x +% 7\n'
                      'fn main(tag x:word): word = plus(tag,x)?\n')
    captured, changed = tmp/'generic.vir', tmp/'changed.vir'
    opt('repro', source, 'main', '--out', captured)
    frames = json.loads(captured.read_text())['frames']
    add = next(b['instruction'] for f in frames for b in f['blocks'] if b['instruction'].startswith('add '))
    opt('edit', captured, '--proc', 'plus<word>', '--at', add,
        '--replace', add.removesuffix('7') + '11 # new offset', '--out', changed)
    run = json.loads(opt('probe', changed, '--', '5', '3'))
    assert run['match'] and run['native']['result'] == 14


def edit_call_policy(tmp):
    source = tmp/'reader.vive'
    source.write_text('private foreign trusted threadsafe nounwind proc read_fd c reader effect read@fd in fd:word ok = err =\n'
                      'proc entry in fd:word ok = err =\n  call read_fd fd ?\n  return ok\nend\n')
    saved = tmp/'reader.vir'
    opt('repro', source, 'entry', '--out', saved)
    edit = ('edit', saved, '--at', '0', '--out', saved, '--replace')
    assert 'isolated call' in opt(*edit, '  call.isolated\tread_fd fd', fail=True)
    opt(*edit, 'call.permit[read@fd] read_fd with fd')
    opt('replay', saved, '--through', 'input')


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
    source.write_text('table values u8\n  4 7\nend\nrecord Pair x:word y:word\n'
                      'proc main in n:word out?:word ok = out err =\n'
                      '  call values n ?\n  type.size out Pair\n  add out out n\n  return ok\nend\n')
    opt('repro', source, 'main', '--out', saved)
    source.unlink()
    opt('edit', saved, '--proc', 'values', '--at', 'return err', '--replace', 'return ok', '--out', saved)
    opt('edit', saved, '--at', 'add out', '--replace', 'mul out out n', '--out', saved)
    run = json.loads(opt('probe', saved, '--', '1'))
    assert run['match'] and run['native']['result'] == 16 * 7


def host_probes(tmp):
    opus = CORE/'tests/fixtures/media/opus.vive'
    packet = 'hex:4f707573486561640102380180bb0000000000'
    snap = tmp/'opus.vir'
    opt('repro', opus, 'opus_head', '--out', snap)
    for size, expected in [('19', [2, 312, 48000, 0]), ('18', None)]:
        run = json.loads(opt('probe', snap, '--', packet, '0', size))
        assert run['match'] and run['native']['result'] == expected
    data = CORE/'bench/byte-copy/copy.vive'
    run = json.loads(opt('probe', data, 'copy_adjacent', '--', 'hex:010203040506', '2', '4'))
    assert run['match'] and run['native']['mutableBytes'] == [[1, 2, 1, 2, 5, 6]]
    # Staged results have compiler-issued slot names. Edit the actual operand
    # in the captured block, then run the same multi-result host entry.
    f = json.loads(snap.read_text())['frames'][0]
    pc, b = next((i,b) for i,b in enumerate(f['blocks']) if b['instruction'].endswith(' header 9'))
    line = f'line:{b["sourceLine"]}'
    sites = json.loads(subprocess.check_output([VIVE, 'inspect', opus, 'opus_head', line]))['sites']
    replay = opt('replay', snap, '--through', 'input', '--at', line)
    assert [row.split()[0] for row in replay.splitlines()] == [f'[{s["pc"]}]' for s in sites]
    edited = tmp/'opus-edited.vir'
    opt('edit', snap, '--at', str(pc), '--replace', b['instruction'].rsplit(' ',1)[0]+' 8', '--out', edited)
    run = json.loads(opt('probe', edited, '--', packet, '0', '19'))
    assert run['match'] and run['native']['result'][0] == 1


def native_faults(tmp):
    source = tmp/'read.vive'
    source.write_text('proc read in src:bytes dst:mutbytes tag?:word cursor?:word ok = tag cursor err =\n'
                      '  bytes.load tag src 0 ?\n  bytes.len cursor dst\n  return ok\nend\n')
    # Corrupt the second result and a writable byte after the generated worker returns.
    cc = tmp/'corrupt-cc'
    cc.write_text("""#!/usr/bin/env python3
import os, sys
from pathlib import Path
worker = next(Path(arg) for arg in sys.argv if arg.endswith('/worker.c'))
worker.write_text('#define vive_probe original_probe\\n' + worker.read_text() + '''
#undef vive_probe
bool vive_probe(const uint8_t *src, size_t n, uint8_t *dst, size_t m, uint64_t *tag, uint64_t *cursor) {
  bool ok = original_probe(src, n, dst, m, tag, cursor);
  if (dst[0]) *cursor = 7;
  dst[1] = 9;
  return ok;
}
''')
cc = os.environ['REAL_CC']
os.execvp(cc, [cc, *sys.argv[1:]])
""")
    cc.chmod(0o755)
    env = dict(os.environ, CC=str(cc), REAL_CC=os.environ.get('CC', 'clang'))
    for src, dst, path, kind, expected, actual in [
        ('ff', '0103', ['result', 'cursor'], 'value', 2, 7),
        ('', '0103', ['refusal', 'cursor'], 'clobbered', 2**64-1, 7),
        ('', '0003', ['mutableBytes', 'dst', 1], 'value', 3, 9),
    ]:
        run = subprocess.run([VIVE, 'opt', 'probe', source, 'read', '--', 'hex:'+src, 'hex:'+dst],
                             env=env, capture_output=True, text=True)
        assert run.returncode == 1 and run.stdout, run
        report = json.loads(run.stdout)
        assert report['firstMismatch'] == 'native' and not report['match'], report
        assert report['firstDifference'] == dict(path=path, kind=kind, expected=expected, actual=actual), report


def reduce_observation(tmp):
    source = tmp / 'positions.vive'
    case, small = tmp / 'positions.vir', tmp / 'reduced.vir'
    source.write_text('proc positions in x:word packet?:word cursor?:word ok = packet cursor err =\n'
                      '  set packet 0\n  add packet x 9\n'
                      '  set cursor 8\n  add cursor cursor 1\n  return ok\nend\n')
    expected = '{"status":"ok","result":[12,10]}'
    first = json.loads(opt('probe', source, 'positions', '--expect', expected, '--save-case', case,
                           '--', '3', status=1))
    assert first['match'] and first['firstMismatch'] == 'reference'
    assert first['firstDifference'] == dict(kind='value', path=['result', 'cursor'], expected=10, actual=9)
    source.unlink()
    assert json.loads(opt('probe', case, status=1))['firstDifference'] == first['firstDifference']
    opt('reduce', case, '--keep', 'mismatch', '--out', small)
    blocks = lambda f: json.loads(f.read_text())['frames'][0]['blocks']
    assert len(blocks(small)) < len(blocks(case))
    # Deleting the packet update would also reproduce a mismatch, in the wrong field.
    reduced = json.loads(opt('probe', small, status=1))
    assert reduced['firstDifference']['path'] == ['result', 'cursor']
    assert reduced['reference']['result'][0] == 12
    saved = json.loads(small.read_text())['probe']['failure']
    assert saved == dict(stage='reference', difference=reduced['firstDifference'])
    assert dev_probe(small, '--expect', 'null', '--', '7')['native']['result'][0] == 16


def surface_import_snapshot(tmp):
    source = tmp / 'front.vive'
    imported = tmp / 'calc.vive'
    alias = tmp / 'values.vive'
    text = tmp / 'authored.vive'
    text.write_text('module values; pub domain N=0..31; pub twice(x:N)->N{return N(x+x);}')
    alias.symlink_to(text.name)
    imported.write_text('/* imported from Core */ module calc; import values as v; '
                        'pub apply(x:v.N)->v.N{return v.twice(x);}')
    source.write_text('import calc.vive\nproc enter in val x:word y?:word ok = y err =\n'
                      '  call apply x y ?\n  return ok\nend\n')
    mapped = dev_probe(source, 'enter', '3', '--line', '3', '--out-dir', tmp)
    assert mapped['match'] and mapped['native']['result'] == 6
    assert any(row['instruction'].startswith('call apply ') for row in mapped['mappedInstructions'])
    snapshot = tmp / 'surface.vir'
    opt('repro', source, 'enter', '--out', snapshot)
    original = opt('inspect', source, 'enter', '--through', 'input')
    for path in (source, imported, alias, text):
        path.unlink()
    assert opt('replay', snapshot, 'enter', '--through', 'input') == original
    assert json.loads(opt('replay', snapshot, 'enter', '--emit', 'reference', '--', '3'))['result'] == 6


def bundled_value_snapshot(tmp):
    source = tmp / 'text.vive'
    source.write_text('module text; import std.bytes as b; import std.utf8 as u; '
                      'pub same(view x:Bytes,view y:Bytes)->Bool {return u.valid(x) && b.equal(x,y);}')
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


def main():
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        loan_snapshot(tmp)
        surface_import_snapshot(tmp)
        bundled_value_snapshot(tmp)
        reduce_observation(tmp)
        src, dep = tmp/'input.vive', tmp/'read.vive'
        dep.write_text('proc plus in x:word y?:word ok = y err =\n  add y x 7\n  return ok\nend\n')
        src.write_text('import read.vive\nproc apply in x:word y?:word ok = y err =\n'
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
        dep_module['lines'] = [line.replace('add y x 7', 'add y x 19') for line in dep_module['lines']]
        scratch = tmp/'decl.vir'
        scratch.write_text(json.dumps(raw))
        opt('refresh', scratch, '--out', scratch)
        assert json.loads(opt('replay', scratch, '--emit', 'reference', '--', '3'))['result'] == 22
        oracle = tmp/'oracle'
        oracle.write_text('#!/usr/bin/env python3\nimport json, subprocess, sys\n'
                          f'cmd = [{str(VIVE)!r}, "opt", "replay", *sys.argv[1:3], "--emit", "reference", "--", *sys.argv[3:]]\n'
                          'sys.exit(int(json.loads(subprocess.check_output(cmd))["result"] != 14))\n')
        oracle.chmod(0o755)
        opt('reduce', changed, '--oracle', oracle, '--out', scratch, '--', '3')
        assert json.loads(opt('probe', scratch, '--', '3'))['native']['result'] == 14
        raw = json.loads(changed.read_text())
        blocks = next(f['blocks'] for f in raw['frames'] if f['name'] == 'plus')
        blocks[0]['success'] = 99
        changed.write_text(json.dumps(raw))
        assert 'outside the procedure' in opt('replay', changed, 'apply', fail=True)
        source = CORE/'tests/integration/checked_optimizer/accesses.vive'
        picked = ['--at', 'bytes.read']
        r = json.loads(opt('inspect', source, 'read_sized', '--through', 'bounds', '--json', *picked))
        assert any(x['proved'] and x['evidence'] for x in r['accesses'])
        assert opt('compare', source, 'read_sized', '--without', 'difference-bounds', '--emit', 'c').startswith('--- normal')
        assert opt('inspect', source, 'read_sized', '--emit', 'c') == subprocess.check_output(
            [CORE/'.lake/build/bin/nativeC', 'export', source, 'read_sized', 'vive_probe'], text=True)
        disabled = [CORE/'.lake/build/bin/nativeC', 'export', source, 'read_sized', 'vive_probe', '--without', 'difference-bounds']
        opt('repro', source, 'read_sized', '--without', 'difference-bounds', '--out', snap)
        assert opt('replay', snap, '--emit', 'c') == subprocess.check_output(disabled, text=True)
        small = tmp/'small.vir'
        opt('reduce', source, 'read_sized', *picked, '--keep', 'proved', '--out', small)
        reduced = json.loads(opt('replay', small, 'read_sized', '--json', *picked))
        assert any(x['proved'] for x in reduced['accesses'])
        word_guards(tmp)
        word_instructions()
        edit_anonymous_result(tmp)
        edit_call_policy(tmp)
        edit_control_flow(tmp)
        edit_borrowed_comparison(tmp)
        edit_banked_worker(tmp)
        edit_layout_and_table(tmp)
        partitioned_bounds(tmp)
        window_calls(tmp)
        repeated_byte_results(tmp)
        joined_accesses(tmp)
        host_probes(tmp)
        native_faults(tmp)
    print('Optimizer stages, linked replay, editable blocks, invalid edges, C comparisons and reduction passed.')


if __name__ == '__main__':
    main()
