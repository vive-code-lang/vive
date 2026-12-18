"""Exercise optimizer decisions and native observations through the shipped tools."""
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


def dev_probe(*args, cwd=None, env=None):
    run = subprocess.run([sys.executable, CORE.parent/'dev', 'probe', *args],
                         capture_output=True, text=True, cwd=cwd, env=env)
    assert run.returncode == 0, (run.stderr, run.stdout)
    return json.loads(run.stdout)


def partitioned_bounds(tmp):
    source = tmp/'views.vive'
    views = [f'v{i}' for i in range(40)]
    args = ' '.join(f'{v}:bytes' for v in [*views, 'raw'])
    lines = [f'pub proc read_many in {args} out?:word ok = out err =',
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
    grouped = json.loads(opt('inspect', source, 'read_many', '--at', 'bytes.load', '--without', 'accesses', '--json'))
    assert grouped['accesses'][len(views) - 1] == separate['accesses'][0]
    small = tmp/'views.vir'
    opt('reduce', source, 'read_many', *site, '--keep', 'proved', '--out', small)
    assert len(json.loads(small.read_text())['frames'][0]['blocks']) < len(views)
    selected = json.loads(opt('replay', small, *site, '--json'))['accesses'][0]
    assert selected['proved']
    assert (selected['location'], selected['required'], selected['producer']) == (details['location'], details['required'], details['producer'])


def window_calls(tmp):
    source = tmp/'windows.vive'
    source.write_text("""pub proc fields in data:mutbytes ok = err =
  bytes.write data 0 u16le 513 ?
  bytes.write data 2 u16le 1027 ?
  return ok
end
pub proc forward in data:mutbytes ok = err =
  call fields data ?
  return ok
end
pub proc observed in data:mutbytes ok = err =
  locals x:word
  bytes.load x data 1 ?
  call forward data ?
  return ok
end
pub proc rows in data:mutbytes ok = err =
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


def repeated_view_results(tmp):
    source = tmp/'results.vive'
    program = """pub proc pick in src:bytes first?:{view}@src second?:{view}@src ok = first second err =
  {opening} second src 0 2 ?
  {opening} first src 0 1 else crash
  return ok
crash:
  fault
end

pub proc main in out?:word ok = out err =
  locals result:{view}
  call pick "abc" result result ?
  {length} out result
  return ok
end
"""
    # The caller receives the second formal, even when it was written first.
    for view in ('view<u8>', 'bytes<u16le>', 'bytes'):
        ops = ('view.open', 'view.len') if view == 'view<u8>' else ('bytes.window', 'bytes.len')
        source.write_text(program.format(view=view, opening=ops[0], length=ops[1]))
        seen = json.loads(opt('probe', source, 'main'))
        assert seen['match'] and seen['native']['result'] == 2, seen
    # If the last formal returns vacant, reading it is an ownership error.
    source.write_text(source.read_text().replace('ok = first second err =', 'ok = first err = second')
                      .replace('  bytes.window second src 0 2 ?\n', ''))
    error = subprocess.run([VIVE, 'check', source], capture_output=True, text=True)
    assert error.returncode and "'result' is not definitely live" in error.stderr, error.stderr


def joined_accesses(tmp):
    source = tmp/'joined.vive'
    source.write_text("""proc put in data:mutbytes value:word ok = err =
  bytes.store data 0 value ?
  return ok
end

pub proc joined_writes in a:mutbytes b:mutbytes c:mutbytes x:word y:word ok = err = !{spawn}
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


def descriptor_frontier(tmp):
    source = tmp/'reads.vive'
    source.write_text("""proc read in data:mutbytes rounds:word out?:word ok = out err =
  locals selected:mutbytes ix:word
  set ix 1
  bytes.window selected data 0 8 ?
loop:
  bytes.read out selected ix u32le ?
  eq rounds 0 -> done more
more:
  drop out
  bytes.window selected data 1 5 ?
  bytes.store selected 0 7 ?
  sub rounds rounds 1
  set ix 2
  jump loop
done:
  return ok
end
""")
    def rows(path, proc, site):
        report = json.loads(opt('inspect', path, proc, '--through', 'frontier', '--at', site, '--json'))
        return report['frontier']['edges']

    # The payload write on the backedge leaves the second window in place.
    pairs = [(r['indexBeforeJoin']['value'], r['descriptor']['source'].split()[3:5])
             for r in rows(source, 'read', 'bytes.read')]
    assert sorted(pairs) == [(1, ['0', '8']), (2, ['1', '5'])]

    sites = rows(CORE/'bench/byte-windows/reference.vive', 'nested', 'bytes.store full 0 203')
    edges = {r['edge']: r['descriptor'] for r in sites}
    assert set(edges) == {'refusal', 'preflight'} and edges['preflight']['kind'] == 'input'


def word_guards(tmp):
    source = tmp/'same.vive'
    source.write_text('pub proc same in x:word ok = err =\n  locals y:word\n  add y x 0\n  le x y ?\n  return ok\nend\n')
    guard, = json.loads(opt('inspect', source, 'same', '--through', 'guards', '--json'))['solver']['guards']
    assert guard['decision'] is True
    source = CORE/'tests/integration/checked_optimizer/accesses.vive'
    report = json.loads(opt('inspect', source, 'guarded_byte', '--through', 'guards',
                            '--at', ' 17', '--json'))['solver']
    entry, joined = report['guards']
    assert entry['decision'] is None and joined['decision'] is True
    assert len(joined['left']['origins']) == 2
    for value, result in [('17', 17), ('37', 5)]:
        run = json.loads(opt('probe', source, 'guarded_byte', '--through', 'guards',
                             '--at', ' 17', '--', 'hex:00', value))
        assert run['solver'] == report
        assert run['match'] and run['native']['result'] == result

    hosts = os.path.relpath(CORE/'tests/integration/checked_optimizer/hosts.vive', tmp)
    source = tmp/'fields.vive'
    source.write_text(f'import "{hosts}" (FieldPair, observe_field)\n'
                      'pub proc host in dst:mutbytes ready:word observed:word count:word ok = err =\n'
                      '  locals pair:FieldPair view:ref<FieldPair> x:word y:word\n'
                      '  set x ready\n  set y observed\n  pack pair x y\n  ref.local view pair\n'
                      '  call observe_field dst view count ?\n  return ok\nend\n')
    # With host loans, propagation replaces the stored value with a constant.
    for flags, needs_table in [((), False), (('--without', 'constants'), True)]:
        args = (source, 'host', '--proc', 'observe_field', '--through', 'guards', *flags)
        solver = json.loads(opt('inspect', *args, '--json'))['solver']
        run = json.loads(opt('probe', *args, '--', 'hex:ff', '1', str(2**64-1), '1'))
        assert run['match'] and run['native']['mutableBytes'] == [[0]]
        assert run['solver'] == solver and solver['boundsAvailableInProduction'] == needs_table


def word_instructions():
    packed = CORE/'tests/integration/source_forms/packed_words.vive'
    lines = opt('inspect', packed, 'main', '--through', 'input', '--at', 'lane.').splitlines()
    diff, total = [line.split(' = ') for line in lines]
    assert diff[1].startswith('lane.absdiff ') and diff[1].endswith(' 8')
    assert total[1] == f'lane.reduce_add {diff[0].partition("] ")[2]} 8'
    opus = CORE/'tests/fixtures/media/opus.vive'
    shift = opt('inspect', opus, 'opus_head', '--through', 'input', '--at', 'sar')
    assert ' = sar ' in shift and shift.rstrip().endswith(' 0 16')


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


def corrupt(tmp, wrapper):
    cc = tmp/'corrupt-cc'
    cc.write_text("""#!/usr/bin/env python3
import os, sys
from pathlib import Path
worker = next(Path(arg) for arg in sys.argv if arg.endswith('/worker.c'))
worker.write_text('#define vive_probe original_probe\\n' + worker.read_text() +
                  '\\n#undef vive_probe\\n' + os.environ['PROBE_C'])
cc = os.environ['REAL_CC']
os.execvp(cc, [cc, *sys.argv[1:]])
""")
    cc.chmod(0o755)
    return dict(os.environ, PROBE_C=wrapper, CC=str(cc), REAL_CC=os.environ.get('CC', 'clang'))


def borrowed_results(tmp):
    source = CORE.parent/'surface/spec/examples/observations.vive'
    case = tmp/'packet.vir'
    for data, expected, pos in [('0003480049', 'hex:480049', 5), ('0000', 'hex:', 2), ('000348', None, 0)]:
        target = {'status': 'err' if expected is None else 'ok', 'result': expected, 'edits': {'pos': pos}}
        run = json.loads(opt('probe', source, 'packet', '--expect', json.dumps(target), '--save-case', case,
                             '--', 'hex:'+data, '0'))
        assert run['match'] and run['native'] == target, run
    assert json.loads(opt('probe', case))['match']
    for i, target in [('1', {'status': 'ok', 'result': 'hex:0a'}),
                      ('3', {'status': 'err', 'result': None, 'error': 'hex:140a'})]:
        run = json.loads(opt('probe', source, 'skip', '--', 'hex:140a', i))
        assert run['match'] and run['native'] == target, run

    for end, part in [('2', 'hex:00bb3344'), ('3', None)]:
        run = json.loads(opt('probe', source, 'cells', '--', 'hex:01cc112200bb3344', '1', end))
        assert run['match'] and run['native'] == dict(status='ok' if part else 'err', result=part,
                                                       mutableBytes=[[1, 204, 2, 1, 0, 187, 51, 68]]), run
    assert 'whole 4-byte elements' in opt('probe', source, 'cells', '--', 'hex:0102', '0', '1', fail=True)
    for data, target in [('hex:01cc0201', dict(status='ok', result={'ready': True, 'score': 258})),
                         ('hex:02cc0201', dict(status='err', result=None, error='hex:02cc0201'))]:
        run = json.loads(opt('probe', source, 'read_cell', '--', data, '0'))
        assert run['match'] and run['native'] == target, run
    for src, target in [('[5,7]', dict(status='ok', result='hex:0507')),
                        ('[]', dict(status='err', result=None, error='hex:0507'))]:
        run = json.loads(opt('probe', source, 'tagged', '--', '[5,7]', src))
        assert run['match'] and run['native'] == target, run
    raw = tmp/'raw.vive'
    raw.write_text("""pub fn swap(edit xs:f32[2], publish:bool) -> value:f32[2]
  first := xs[0]
  xs[0] = xs[1]
  xs[1] = first
  guard publish
  return xs
""")
    pair = ['bits:2147483648', 'bits:2143289344']  # Negative zero and a quiet NaN.
    for publish in (True, False):
        target = dict(status='ok' if publish else 'err', result=pair if publish else None, edits={'xs': pair})
        run = json.loads(opt('probe', raw, 'swap', '--expect', json.dumps(target), '--',
                             json.dumps(pair[::-1]), json.dumps(publish)))
        assert run['match'] and run['native'] == target, run
    wrong = dict(status='err', result=None, edits={'xs': pair[::-1]})
    run = json.loads(opt('probe', raw, 'swap', '--expect', json.dumps(wrong), '--', json.dumps(pair[::-1]),
                         'false', status=1))
    assert run['firstDifference']['path'] == ['edits', 'xs', 0], run
    raw.write_text('pub fn open(src:bytes, start:word) -> row:view<u16>\n  view.open row src start 1 ?\n')
    for offset, expected in [('0', 'hex:abcd'), ('1', None)]:
        run = json.loads(opt('probe', raw, 'open', '--', 'hex:abcdef', offset))
        assert run['match'] and run['native']['result'] == expected, run

    # At 0002 0002 the header and the returned body have identical bytes.
    env = corrupt(tmp, """bool vive_probe(const uint8_t *src, size_t n, uint64_t *pos, vv_bytes *out) {
  bool ok = original_probe(src, n, pos, out);
  if (n == 3) out->len = SIZE_MAX;
  else out->data = src;
  return ok;
}
""")
    for data, path, kind in [('hex:00020002', 'result', 'window'), ('hex:0001ff', 'result', 'window'),
                             ('hex:0002', 'refusal', 'clobbered')]:
        call = subprocess.run([VIVE, 'opt', 'probe', source, 'packet', '--', data, '0'],
                              env=env, capture_output=True, text=True)
        assert call.returncode == 1 and call.stdout, call
        report = json.loads(call.stdout)
        assert report['firstMismatch'] == 'native' and report['firstDifference']['path'] == [path, 'body'], report
        assert report['firstDifference']['kind'] == kind, report


def native_faults(tmp):
    source = tmp/'read.vive'
    source.write_text('pub proc read in src:bytes dst:mutbytes tag?:word cursor?:word ok = tag cursor err =\n'
                      '  bytes.load tag src 0 ?\n  bytes.len cursor dst\n  return ok\nend\n')
    # Corrupt the second result and a writable byte after the generated worker returns.
    env = corrupt(tmp, """bool vive_probe(const uint8_t *src, size_t n, uint8_t *dst, size_t m, uint64_t *tag, uint64_t *cursor) {
  bool ok = original_probe(src, n, dst, m, tag, cursor);
  if (dst[0]) *cursor = 7;
  dst[1] = 9;
  return ok;
}
""")
    saved = tmp/'native-failure.vir'
    for src, dst, path, kind, expected, actual in [
        ('ff', '0103', ['result', 'cursor'], 'value', 2, 7),
        ('', '0103', ['refusal', 'cursor'], 'clobbered', 2**64-1, 7),
        ('', '0003', ['mutableBytes', 'dst', 1], 'value', 3, 9),
    ]:
        run = subprocess.run([VIVE, 'opt', 'probe', source, 'read', '--save-case', saved,
                              '--', 'hex:'+src, 'hex:'+dst],
                             env=env, capture_output=True, text=True)
        assert run.returncode == 1 and run.stdout, run
        report = json.loads(run.stdout)
        assert report['firstMismatch'] == 'native' and not report['match'], report
        assert report['firstDifference'] == dict(path=path, kind=kind, expected=expected, actual=actual), report
        if kind == 'clobbered':
            subprocess.run([VIVE, 'opt', 'reduce', saved, '--keep', 'mismatch', '--out', saved],
                           check=True, env=env, capture_output=True)
            failure = json.loads(saved.read_text())['probe']['failure']
            assert failure == dict(stage='native', difference=report['firstDifference'])


def reduce_observation(tmp):
    source = tmp / 'positions.vive'
    case, small = tmp / 'positions.vir', tmp / 'reduced.vir'
    source.write_text('pub proc positions in x:word packet?:word cursor?:word ok = packet cursor err =\n'
                      '  set packet 0\n  add packet x 9\n'
                      '  set cursor 8\n  add cursor cursor 1\n  return ok\nend\n')
    escaped = json.dumps({'status': 'ok', 'result': [12, '🌱']})
    report = json.loads(opt('probe', source, 'positions', '--expect', escaped, '--', '3', status=1))
    assert report['firstDifference']['expected'] == '🌱', report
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
    text.write_text('pub type N = range<0,31>\npub fn twice(x:N):N\n  return N(x+x)\n')
    alias.symlink_to(text.name)
    imported.write_text('import values as v\n'
                        'pub fn apply(x:word):v.N\n  guard x <= 31\n  return v.twice(v.N(x))\n')
    source.write_text('import calc (apply)\npub proc enter in val x:word y?:range<0,31> ok = y err =\n'
                      '  call apply x y ?\n  return ok\nend\n')
    mapped = dev_probe(source, 'enter', '3', '--line', '3', '--out-dir', tmp,
                       '--runtime', CORE/'runtime', '--assembly')
    assert Path(mapped['assembly']).stat().st_size
    assert mapped['match'] and mapped['native']['result'] == 6
    assert any(row['instruction'].startswith('call apply ') for row in mapped['mappedInstructions'])
    # Both value modules have instructions on line 3. The caller's link shares the import's name.
    links = tmp/'links'
    links.mkdir()
    (links/alias.name).symlink_to(imported)
    scratch = tmp/'scratch'
    scratch.symlink_to(links, target_is_directory=True)
    mapped = dev_probe(alias.name, 'apply', '3', '--line', '3',
                       cwd=links, env={**os.environ, 'TMPDIR': str(scratch)})
    rows = mapped['mappedInstructions']
    assert {Path(row['source']).resolve() for row in rows} == {imported.resolve()}
    assert any(row['guard']['rightUpper'] == 31 for row in rows if 'guard' in row), rows
    snapshot = tmp / 'surface.vir'
    opt('repro', source, 'enter', '--out', snapshot)
    original = opt('inspect', source, 'enter', '--through', 'input')
    for path in (source, imported, alias, text):
        path.unlink()
    assert opt('replay', snapshot, 'enter', '--through', 'input') == original
    assert json.loads(opt('replay', snapshot, 'enter', '--emit', 'reference', '--', '3'))['result'] == 6

    bundled = dev_probe('std.utf8', 'utf8_validate', 'hex:c3a9', '--out-dir', tmp, cwd=tmp)
    assert bundled['match'] and bundled['native']['result'] == 2


def compare_passes(tmp):
    provider = os.path.relpath(CORE/'tests/integration/place_values/values.vive', tmp)
    source = tmp / 'public.vive'
    source.write_text(f'pub import "{provider}" (read_sized as load)\n')
    picked = ['--at', 'bytes.read']
    r = json.loads(opt('inspect', source, 'load', '--through', 'bounds', '--json', *picked))
    assert any(x['proved'] and x['evidence'] for x in r['accesses'])
    assert opt('compare', source, 'load', '--without', 'difference-bounds', '--emit', 'c').startswith('--- normal')
    assert opt('inspect', source, 'load', '--emit', 'c') == subprocess.check_output(
        [CORE/'.lake/build/bin/nativeC', 'export', source, 'load', 'vive_probe'], text=True)
    disabled = [CORE/'.lake/build/bin/nativeC', 'export', source, 'load', 'vive_probe', '--without', 'difference-bounds']
    snap = tmp/'sized.vir'
    opt('repro', source, 'load', '--without', 'difference-bounds', '--out', snap)
    assert opt('replay', snap, 'load', '--emit', 'c') == subprocess.check_output(disabled, text=True)
    small = tmp/'small.vir'
    opt('reduce', source, 'load', *picked, '--keep', 'proved', '--out', small)
    # The selected procedure lives between unrelated declarations in an import.
    modules = json.loads(small.read_text())['modules']
    headers = [line for m in modules for line in m['lines'] if 'proc ' in line]
    assert len(headers) == 1 and 'proc read_sized ' in headers[0], headers
    source.unlink()
    reduced = json.loads(opt('replay', small, 'load', '--json', *picked))
    assert any(x['proved'] and x['location'] == r['accesses'][0]['location'] for x in reduced['accesses'])


def main():
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory).resolve()
        surface_import_snapshot(tmp)
        reduce_observation(tmp)
        compare_passes(tmp)
        word_guards(tmp)
        word_instructions()
        partitioned_bounds(tmp)
        window_calls(tmp)
        repeated_view_results(tmp)
        joined_accesses(tmp)
        descriptor_frontier(tmp)
        host_probes(tmp)
        borrowed_results(tmp)
        native_faults(tmp)
    print('Optimizer stages, C comparisons, mapped probes and reduction passed.')


if __name__ == '__main__':
    main()
