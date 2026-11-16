"""Exercise portable optimizer graphs and observations through the shipped tools."""
import json
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
VIVE = CORE/'.lake/build/bin/vive'


def opt(*args, fail=False):
    result = subprocess.run([VIVE, 'opt', *args], capture_output=True, text=True)
    if fail:
        assert result.returncode, result.stdout
        return result.stderr
    assert result.returncode == 0, result.stderr
    return result.stdout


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
    assert details['certifiedGroups'][0]['gap'] >= 4 and details['evidence']
    small = tmp/'views.vir'
    opt('reduce', source, 'read_many', *site, '--keep', 'proved', '--out', small)
    assert len(json.loads(small.read_text())['frames'][0]['blocks']) < len(views)
    selected = json.loads(opt('replay', small, *site, '--json'))['accesses'][0]
    assert selected['proved']
    assert (selected['location'], selected['required'], selected['producer']) == (details['location'], details['required'], details['producer'])


def joined_word_guards(source):
    report = json.loads(opt('inspect', source, 'guarded_byte', '--through', 'guards',
                            '--at', ' 17', '--json'))['solver']
    entry, joined = report['guards']
    assert entry['decision'] is None and joined['decision'] is True
    assert len(joined['left']['origins']) == 2
    for value, result in [('17', 17), ('37', 5)]:
        run = json.loads(opt('probe', source, 'guarded_byte', '--', 'hex:00', value))
        assert run['match'] and run['native']['result'] == result


def host_probes(tmp):
    opus = CORE.parent/'ports/ffmpeg/opus/packet.vive'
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
    edited = tmp/'opus-edited.vir'
    opt('edit', snap, '--at', str(pc), '--replace', b['instruction'].rsplit(' ',1)[0]+' 8', '--out', edited)
    run = json.loads(opt('probe', edited, '--', packet, '0', '19'))
    assert run['match'] and run['native']['result'][0] == 1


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
    snapshot = tmp / 'surface.vir'
    opt('repro', source, 'enter', '--out', snapshot)
    original = opt('inspect', source, 'enter', '--through', 'input')
    for path in (source, imported, alias, text):
        path.unlink()
    assert opt('replay', snapshot, 'enter', '--through', 'input') == original
    assert json.loads(opt('replay', snapshot, 'enter', '--emit', 'reference', '--', '3'))['result'] == 6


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
        src, dep = tmp/'input.vive', tmp/'read.vive'
        dep.write_text('proc plus in x:word y?:word ok = y err =\n  add y x 7\n  return ok\nend\n')
        src.write_text('import read.vive\nproc apply in x:word y?:word ok = y err =\n'
                       '  call plus x y ?\n  return ok\nend\n')
        snap, changed = tmp/'input.vir', tmp/'changed.vir'
        opt('repro', src, 'apply', '--out', snap)
        original = opt('inspect', src, 'apply', '--through', 'input', '--proc', 'plus')
        src.unlink()
        dep.unlink()
        assert opt('replay', snap, 'apply', '--through', 'input', '--proc', 'plus') == original
        opt('edit', snap, 'apply', '--proc', 'plus', '--at', 'add y x', '--replace', 'add y x 11', '--out', changed)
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
        assert opt('inspect', source, 'read_sized', '--emit', 'c', '--without', 'difference-bounds') == subprocess.check_output(disabled, text=True)
        small = tmp/'small.vir'
        opt('reduce', source, 'read_sized', *picked, '--keep', 'proved', '--out', small)
        reduced = json.loads(opt('replay', small, 'read_sized', '--json', *picked))
        assert any(x['proved'] for x in reduced['accesses'])
        joined_word_guards(CORE/'tests/integration/checked_optimizer/accesses.vive')
        partitioned_bounds(tmp)
        host_probes(tmp)
    print('Optimizer stages, linked replay, editable blocks, invalid edges, C comparisons and reduction passed.')


if __name__ == '__main__':
    main()
