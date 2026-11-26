#!/usr/bin/env python3
"""Narrow live acceptance for the two opt-in read-only reports."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


CORE = Path(__file__).resolve().parents[3] / 'core'
ROOT = CORE.parent
FRONTIER = CORE / 'tests/integration/checked_optimizer/frontier.vive'
OWNER = ROOT / 'surface/tests/context/owner-origin'


def command(*args, exit_code=0, stdin=None):
    proc = subprocess.run(args, cwd=CORE, text=True, input=stdin, capture_output=True, timeout=30)
    if proc.returncode != exit_code:
        raise AssertionError((tuple(map(str, args)), proc.returncode, proc.stdout, proc.stderr))
    return proc.stdout if exit_code == 0 else proc.stderr


def frontier(lean, worker, *more, source=FRONTIER):
    return json.loads(command(lean, '--run', '--', 'FrontendMain.lean', 'opt', 'inspect', source, worker,
                              '--through', 'frontier', '--at', 'bytes.read', '--json', *more))['frontier']


def core_cases(lean, scratch):
    def window_source(source):
        return ' '.join(source.split()[:5])

    wide = 'bytes.window selected data 0 8'
    cases = {
        'crossed': [(wide, 7, True), ('bytes.window selected data 8 5', 1, False)],
        'matching': [(wide, 4, True), ('bytes.window selected data 8 5', 4, True)],
        'rebound': [(wide, 8, True), ('bytes.window selected data 8 4', 4, False)],
        'shared': [(wide, 8, True), (wide, 8, True)],
    }
    for root, expected in cases.items():
        fits = all(row[2] for row in expected)
        row = frontier(lean, root)
        assert row['status'] == 'complete' and row['allFit'] is fits, row
        assert row['ordinaryProved'] is fits, row
        edges = row['edges']
        assert sorted((window_source(e['descriptor']['source']), e['guaranteedGap'], e['fits']) for e in edges) == sorted(expected), row
        assert len(edges) == 2 and len({e['from'] for e in edges}) == 2, row
        homes = {(e['descriptor']['kind'], e['descriptor']['pc'], e['descriptor']['home']) for e in edges}
        assert len(homes) == (1 if root == 'shared' else 2), row
        if root in ('crossed', 'matching'):
            assert len({json.dumps(e['indexBeforeJoin'], sort_keys=True) for e in edges}) == 2, row
            assert all(e['indexBeforeJoin']['kind'] == 'result' for e in edges), row
            by_index = {e['indexSource']:(e['fromSource'],e['edge'],window_source(e['descriptor']['source']),e['guaranteedGap'],e['fits'])
                        for e in edges}
            if root == 'crossed':
                assert by_index == {'sub index n 7':('jump field','jump',wide,7,True),
                                    'sub index n 1':('sub index n 1','success','bytes.window selected data 8 5',1,False)}, row
            else:
                assert all(e['indexSource'] == 'sub index n 4' for e in edges), row
        if root == 'rebound':
            opened = next(e for e in edges if e['edge'] == 'success')
            assert opened['fromSource'] == opened['descriptor']['source'] and window_source(opened['fromSource']) == 'bytes.window selected data 8 4', row
            kept = next(e for e in edges if e['edge'] == 'jump')
            assert kept['fromSource'] == 'jump field' and window_source(kept['descriptor']['source']) == wide, row
        if root == 'shared':
            assert row['indexAtUse'] == {'kind':'literal', 'value':1} and row['requiredGap'] == 5, row
    row = frontier(lean, 'matching', '--without', 'difference-bounds')
    assert not row['allFit'] and all(e['guaranteedGap'] is None for e in row['edges']), row

    fan_in = scratch / 'fan-in.vive'
    tests = [f'test{i}: eq mode {i} -> arm{i} ' + (f'test{i+1}' if i < 7 else 'arm8') for i in range(8)]
    arms = [f'arm{i}: bytes.window selected data {i} 8 -> field fail' for i in range(9)]
    fan_in.write_text('proc fan_in in data:bytes mode:word out?:word ok = out err =\n  locals selected:bytes\n'
                      + '\n'.join(tests + arms)
                      + '\nfield: bytes.read out selected 0 u64le ?\n  return ok\nfail: return err\nend\n')
    row = frontier(lean, 'fan_in', source=fan_in)
    assert (row['status'], row['reason']) == ('unsupported', 'incoming edge budget'), row

    prefix = 'proc loop in data:bytes mode:word out?:word ok = out err =\n  locals selected:bytes\n  bytes.window selected data 0 8 ?\n'
    loop = scratch / 'loop.vive'
    loop.write_text(prefix + 'again: eq mode 0 -> done again\ndone: bytes.read out selected 0 u64le ?\n  return ok\nend\n')
    row = frontier(lean, 'loop', source=loop)
    assert (row['status'], row['reason']) == ('unsupported', 'cyclic predecessor slice'), row
    loop.write_text(prefix + 'again: bytes.read out selected 0 u64le ?\n  eq mode 0 -> done repeat\n'
                    'repeat: drop out\n  jump again\ndone: return ok\nend\n')
    row = frontier(lean, 'loop', source=loop)
    assert (row['status'], row['reason']) == ('unsupported', 'cyclic predecessor slice'), row

    for root, mode, data, result in [('crossed',0,'01000000020000000300000004000000',33554432),
                                     ('crossed',1,'01000000020000000300000004000000',None),
                                     ('matching',0,'01000000020000000300000004000000',2),
                                     ('matching',1,'01000000020000000300000004000000',67108864),
                                     ('matching',1,'010000000200000003000000',None)]:
        expected = {'status': 'ok' if result is not None else 'err', 'result': result}
        for flags in ([], ['--without','difference-bounds']):
            reply = json.loads(command(lean, '--run', '--', 'FrontendMain.lean', 'opt', 'probe', FRONTIER, root,
                                       '--runtime', CORE/'runtime', '--expect', json.dumps(expected),
                                       *flags, '--', f'hex:{data}', str(mode)))
            assert reply['match'] and all(reply[route]['result'] == result for route in ('reference','native')), reply
    print('Core: edge reports, renewed and shared windows, missing facts, backedge, 10 Reference/native comparisons', flush=True)


def at(text, preceding, token):
    offset = text.index(preceding) + len(preceding)
    assert text[offset:].startswith(token), (preceding, token)
    return f'{text.count(chr(10), 0, offset)+1}:{offset-text.rfind(chr(10), 0, offset)}'


def owner_cases(lean, scratch):
    source = OWNER / 'source.vive'
    provider = OWNER / 'provider.vive'
    text = source.read_text()
    def query(s, p, actual, payload):
        return json.loads(command(lean, '--run', '--', 'tools/OwnerOrigin.lean', s, p, 'run', actual, payload))

    taking = at(text, 'state := deliver(', 'b')
    refused = at(text, 'match state {\n            Refused(', 'b')
    pending = at(text, 'return answer; }\n            Unknown(', 'pending')
    row = query(source, provider, taking, refused)
    assert (row['status'],row['exit'],row['constructor'],row['field']) == ('same-input','success','Refused',0), row
    assert row['formal'] == row['originFormal'] == 'box' and row['finalizer'] == 'settle', row
    assert row['ordinaryRefusalHasPayload'] is False and row['binding']['name'] == row['payload']['name'] == 'b', row
    assert row['originBinding'] == row['binding'] and row['originActual'] == row['actual'], row
    assert row['binding']['line'] < row['actual']['line'] < row['payload']['line'], row
    snapshots = (row['sourceSnapshot'],row['providerSnapshot'])
    row = query(source, provider, taking, pending)
    assert (row['status'],row['exit'],row['constructor'],row['payload']['name']) == ('same-input','success','Unknown','pending'), row
    wrong = at(text, 'done := settle(', 'a')
    row = query(source, provider, wrong, refused)
    assert row['status'] == 'unsupported' and 'not an argument' in row['reason'], row
    row = query(source, provider, at(text, 'state := deliver(b,', 'mode'), refused)
    assert row['status'] == 'unsupported' and 'not a taking' in row['reason'], row

    altered = scratch / 'rebuilt.vive'
    original = provider.read_text()
    altered.write_text(original)
    copy_snapshot = query(source, altered, taking, refused)['providerSnapshot']
    altered.write_text(original.replace('  move box carried', '  unpack box discarded\n  drop discarded\n  set discarded 23\n  pack box discarded\n  move box carried'))
    row = query(source, altered, taking, refused)
    assert row['status'] == 'unsupported' and 'origin is not established' in row['reason'], row
    assert row['sourceSnapshot'] == snapshots[0] and row['providerSnapshot'] != copy_snapshot, row
    opaque = scratch / 'opaque.vive'
    renamed = original.replace('proc deliver_box', 'private proc produce')
    opaque.write_text(renamed + '\nproc deliver_box in val mode:word box:Box result?:Delivery ok mode result err mode\n  call produce mode box result ?\n  return ok\nend\n')
    row = query(source, opaque, taking, refused)
    assert row['status'] == 'unsupported' and 'unknown success result constructor' in row['reason'], row

    immediate = scratch/'immediate.vive'
    edited = text.replace('state := deliver(b,mode);\n          match state {', 'match deliver(b,mode) {')
    immediate.write_text(edited)
    row = query(immediate, provider, at(edited,'match deliver(','b'), at(edited,'match deliver(b,mode) {\n            Refused(','b'))
    assert row['status'] == 'same-input' and row['constructor'] == 'Refused', row

    multi_source = scratch / 'multiple.vive'
    multiple = (text.replace('deliver(take box:Box,mode:Mode)', 'deliver(take left:Box,take right:Box,mode:Mode)')
                .replace('deliver(b,mode)', 'deliver(a,b,mode)')
                .replace(' done := settle(a); return answer;', ' return answer;')
                .replace('done := settle(pending); other := settle(a); return Ok(254);', 'return settle(pending);'))
    multi_source.write_text(multiple)
    multi_provider = scratch / 'multiple-provider.vive'
    body = (original.replace('box:Box result?:Delivery', 'left:Box right:Box result?:Delivery')
            .replace('  move box carried', '  unpack left discarded\n  drop discarded\n  move right carried')
            .replace('  inject result Unknown box', '  unpack right discarded\n  drop discarded\n  inject result Unknown left')
            .replace('  unpack box discarded', '  unpack right discarded\n  drop discarded\n  unpack left discarded'))
    multi_provider.write_text(body)
    selected = at(multiple, 'state := deliver(', 'a')
    returned = at(multiple, 'match state {\n            Refused(', 'b')
    row = query(multi_source, multi_provider, selected, returned)
    assert (row['status'],row['formal'],row['originFormal']) == ('other-input','left','right'), row
    assert (row['binding']['name'],row['originBinding']['name']) == ('a','b'), row
    multi_provider.write_text(body.replace('inject result Unknown left', 'inject result Refused left'))
    row = query(multi_source, multi_provider, selected, returned)
    assert row['status'] == 'unsupported' and 'distinct inputs' in row['reason'], row

    nonadjacent = scratch / 'nonadjacent.vive'
    edited = text.replace('match state {', 'intervening := mode;\n          match state {')
    nonadjacent.write_text(edited)
    row = query(nonadjacent, provider, taking, at(edited, 'match state {\n            Refused(', 'b'))
    assert row['status'] == 'unsupported' and 'adjacent call binding' in row['reason'], row

    def export_and_probe(name, source, provider, vectors):
        request = {'operation':'emit-core-export', 'path':str(source), 'provider':str(provider), 'entry':'run',
                   'outputDir':str(scratch), 'features':{'isolated_failure_scopes':True}}
        product = json.loads(command(lean, '--run', '--', 'SurfaceMain.lean', 'request', stdin=json.dumps(request)+'\n'))['result']
        path = scratch / (name + '-export.vive')
        path.write_text(product['core'])
        for inputs, output in vectors:
            expected = {'status':'err' if output is None else 'ok', 'result':output}
            reply = json.loads(command(lean, '--run', '--', 'FrontendMain.lean', 'opt', 'probe', path, product['core_entry'],
                                       '--runtime', CORE/'runtime', '--expect', json.dumps(expected),
                                       '--', *map(str,inputs)))
            assert reply['match'] and all(reply[route]['result'] == output for route in ('reference','native')), reply

    export_and_probe('original', source, provider, [((17,23,0),[0,23]), ((17,41,0),[0,41]),
                                                    ((17,23,1),[0,254]), ((17,23,2),None), ((17,255,0),[1,0])])
    export_and_probe('rebuilt', source, altered, [((17,23,0),[0,23]), ((17,41,0),[0,23])])
    multi_provider.write_text(body)
    export_and_probe('multiple', multi_source, multi_provider, [((17,23,0),[0,23]), ((17,23,1),[0,17])])
    print('Surface: checked source and real providers; exact, competing, fresh and opaque origins; 9 Reference/native comparisons', flush=True)


def main(argv):
    if len(argv) not in (2,3) or (len(argv)==3 and argv[2] not in ('core','surface')):
        raise SystemExit('usage: check_experiments.py LEAN [core|surface] (with matching LEAN_PATH)')
    lean = Path(argv[1]).resolve()
    with tempfile.TemporaryDirectory(prefix='vive-pilots-') as out:
        if len(argv)==2 or argv[2]=='core':
            core_cases(lean, Path(out))
        if len(argv)==2 or argv[2]=='surface':
            owner_cases(lean, Path(out))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
