"""Retain real receiver receipts and check independent resource observations."""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
VECTOR = json.loads((HERE.parent/'vector/cases.json').read_text())
PEER = json.loads((HERE/'peer/fixture/cases.json').read_text())
LABELS = {kind+'-'+mode for kind in ('library', 'guarded') for mode in ('inline', 'shared')}


def validate_vector(record):
    assert record['status'] == 'passed' and record['oracle_freeze'] == '61e26a79'
    assert record['source_state_start'] == record['source_state_end']
    assert record['reference_count'] == 128 and record['native_count'] == 384
    assert set(record['reference']) == LABELS
    assert set(record['native']) == {name+'-'+profile for name in LABELS for profile in ('O0', 'O2', 'sanitized')}
    commands = {r['label']: r for r in record['commands']}
    assert len(commands) == len(record['commands'])
    assert all(r['exit_code']==0 for r in commands.values())
    for label in LABELS:
        rows = record['reference'][label]
        assert len(rows) == len(VECTOR['cases']) == 32
        assert commands[label+'-admit']['stdout'].startswith('checked ')
        assert rows == [json.loads(line) for line in commands[label+'-reference']['stdout'].splitlines()]
        for row, case in zip(rows, VECTOR['cases']):
            wanted = case['expected']
            assert row['status'] == ('trap' if wanted['status']=='trapped' else wanted['status'])
            assert row['words'] == wanted['words'] and row['allocation_attempts'] == wanted['allocation_attempts']
            assert row['elements_held'] == 0 and row['fault'] is None
        for profile in ('O0', 'O2', 'sanitized'):
            name = label+'-'+profile
            assert record['native'][name] == [c['expected'] for c in VECTOR['cases']]
            assert record['native'][name] == [json.loads(line) for line in commands[name]['stdout'].splitlines()]
            assert name+'-cc' in commands and name+'-export' in commands
        assert commands[label+'-sanitized']['stderr'] == ''
    controls = {r['id']: r for r in record['controls']}
    assert len(controls) == len(record['controls']) == 8
    assert set(controls) == {name+'-'+mutation for name in LABELS for mutation in VECTOR['controls']}
    for label in LABELS:
        for mutation, case_id in VECTOR['controls'].items():
            name = label+'-'+mutation; control = controls[name]
            case = next(c for c in VECTOR['cases'] if c['id']==case_id)
            wrong = [0,0,0,1] if mutation=='wrong-pop' else [2,0,0,0]
            assert control['admitted'] is True and control['detected'] is True
            assert control['native'] == case['expected'] | dict(words=wrong)
            ref = control['reference']
            assert ref['words'] == wrong != case['expected']['words']
            assert ref['status'] == 'returned' and ref['fault'] is None and ref['elements_held']==0
            assert ref['allocation_attempts'] == case['expected']['allocation_attempts']
            assert commands[name+'-admit']['stdout'].startswith('checked ')
            assert json.loads(commands[name+'-reference']['stdout']) == ref
            assert json.loads(commands[name+'-native']['stdout']) == control['native']


def validate_peer(record):
    assert record['status'] == 'passed' and record['exit_code']==0
    assert record['source_state_start'] == record['source_state_end']
    assert record['counts'] == dict(
        inline=dict(cases=192, reference=192, native_profiles=['gcc','clang'], native=384),
        shared=dict(cases=192, reference=192, native_profiles=['gcc','clang','sanitized'], native=576))
    assert all(c['exit']==0 for c in record['commands'])
    commands = {(c['mode'], c['step']): c for c in record['commands']}
    assert len(commands)==len(record['commands'])
    assert len(PEER)==192
    streams = []
    for mode in ('inline', 'shared'):
        for profile in ('reference', 'gcc', 'clang') + (('sanitized',) if mode=='shared' else ()):
            file = 'reference' if profile=='reference' else profile+'.jsonl'
            original = 'clang-18.jsonl' if profile=='clang' else file
            streams.append(mode+'/'+original)
            rows = record['observations'][mode][profile]
            assert len(rows)==192
            assert rows == [json.loads(line) for line in commands[mode,file]['stdout'].splitlines()]
            assert rows == [json.loads(line) for line in (HERE/'peer/recorded'/mode/original).read_text().splitlines()]
            for row, case in zip(rows, PEER):
                assert (row['status'], row['words']) == (case['status'], case['words'])
                assert row['allocation_attempts'] == int(max(case['input'])<=63)
                if profile=='reference':
                    assert row['elements_held']==0 and row['fault'] is None
                else:
                    assert row['live_blocks']==0
                    assert row['successful_allocations'] == row['released_blocks']
                    assert row['successful_allocations'] == int(max(case['input'])<=63 and case['deny_allocation']!=0)
            if profile=='sanitized':
                assert commands[mode,file]['stderr']==''
    assert record['original_peer_streams_equal'] == streams


def expand(record):
    def visit(value):
        if isinstance(value, dict):
            if set(value)=={'$ref'}:
                return visit(record['pool'][value['$ref']])
            return {k:visit(v) for k,v in value.items()}
        return list(map(visit, value)) if isinstance(value, list) else value
    return visit(record['records'])


def validate_forgery(record):
    assert record['status']=='passed' and record['source_start']==record['source_end']
    assert record['baseline_surface']=='d552744349c5213f3c9e8eaea4e492d60d73d8bc'
    assert set(record['old'])=={'inline','shared'}
    commands={c['label']:c for c in record['commands']}
    assert len(commands)==len(record['commands'])
    assert all(c['exit_code']==(2 if name.endswith('-refuse') else 0) for name,c in commands.items())
    assert {r['mode'] for r in record['refusals']}=={'inline','shared'} and len(record['refusals'])==2
    for refusal in record['refusals']:
        mode=refusal['mode']; diagnostic=refusal['diagnostic']
        assert diagnostic['code']=='S_VISIBILITY' and 'only bag may bind' in diagnostic['message']
        assert diagnostic['line']==3 and diagnostic['source']=='consumer.vive'
        assert refusal['outputs_unchanged'] is True
        assert commands[mode+'-refuse']['stdout']==''
        assert json.loads(commands[mode+'-refuse']['stderr'])['diagnostic']==diagnostic
        old=record['old'][mode]
        assert [r['words'] for r in old['reference']]==[[42],[7],[63]]
        assert all(r['status']=='returned' and r['fault'] is None and r['elements_held']==0 for r in old['reference'])
        assert old['reference']==[json.loads(line) for line in commands[mode+'-reference']['stdout'].splitlines()]
        assert commands[mode+'-admit']['stdout'].startswith('checked ')
        assert old['native']==dict(gcc=[42,7,63],clang=[42,7,63])
        for cc in ('gcc','clang'):
            assert list(map(int,commands[mode+'-'+cc]['stdout'].splitlines()))==[42,7,63]


def retain(raw):
    records = dict(vector={cc:json.loads((raw/('vector-'+cc+'-1.json')).read_text()) for cc in ('clang','gcc')})
    peer = json.loads((raw/'peer-replay-2.json').read_text())
    peer['commands'] = json.loads((raw/'peer-replay-2/commands.json').read_text())
    peer['observations'] = {}
    for command in peer['commands']:
        file = raw/'peer-replay-2'/command['mode']/command['step']
        command['stderr'] = file.with_name(file.name+'.stderr').read_text()
        command['stdout_artifact' if file.name=='unit.c' else 'stdout'] = (
            'Generated C stays outside retained evidence' if file.name=='unit.c' else file.read_text())
        if file.name=='reference' or file.suffix=='.jsonl':
            peer['observations'].setdefault(command['mode'], {})[file.stem] = [json.loads(line) for line in file.read_text().splitlines()]
    records['peer'] = peer
    failed = json.loads((raw/'peer-replay-1.json').read_text())
    failed['commands'] = json.loads((raw/'peer-replay-1/commands.json').read_text())
    failed['disposition'] = ('The first attempt selected Lean\'s bundled clang after adding Lake to PATH; '
        'its standard headers were absent. The same frozen sources and cases passed with absolute '
        'host compiler paths. This failed attempt is not qualification.')
    records['failed_peer_attempt'] = failed
    records['forgery'] = json.loads((raw/'forgery-2/report.json').read_text())
    records['failed_forgery_attempt'] = json.loads((raw/'forgery-1/report.json').read_text())
    records['failed_forgery_attempt']['disposition'] = (
        'The first receiver used a native symbol without the required vive_ prefix. '
        'Only the C observer/export name was corrected; the source fixture, old compiler '
        'and literal expectations were unchanged. This attempt is not qualification.')
    for r in records['vector'].values(): validate_vector(r)
    validate_peer(peer)
    validate_forgery(records['forgery'])
    def normalize(value):
        if isinstance(value, dict): return {k:normalize(v) for k,v in value.items()}
        if isinstance(value, list): return list(map(normalize,value))
        if isinstance(value, str):
            return value.replace(str(ROOT/'.local/spec-tools/lean-4.19.0-linux/bin/lake'),'$LAKE').replace(str(raw),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
        return value
    records = normalize(records)
    pool, seen = {}, {}
    def compact(value):
        if isinstance(value, dict): value = {k:compact(v) for k,v in value.items()}
        elif isinstance(value, list): value = list(map(compact,value))
        key = json.dumps(value,sort_keys=True,separators=(',',':'))
        if isinstance(value,(dict,list,str)) and len(key)>500:
            if key not in seen:
                name = 'value-'+str(len(pool)); seen[key]=name; pool[name]=value
            return {'$ref':seen[key]}
        return value
    result = dict(schema_version=1, records=compact(records), pool=pool,
        provenance='Source/tool pins, observations and command receipts retained. Local prefixes normalized; repeated data pooled reversibly. Raw stdout byte lengths refer to the original streams. Original peer observations are separately attributed. No generated source, binaries, new execution or native proof is implied by retention.')
    assert expand(result)==records
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('raw','output','check'): parser.add_argument('--'+name,type=Path)
    args = parser.parse_args()
    if args.check:
        records = expand(json.loads(args.check.read_text()))
        assert set(records['vector'])=={'clang','gcc'}
        for record in records['vector'].values(): validate_vector(record)
        validate_peer(records['peer'])
        validate_forgery(records['forgery'])
        failed = records['failed_peer_attempt']
        assert failed['status']=='failed' and failed['exit_code']==1
        assert 'stdbool.h' in failed['error']
        assert records['failed_forgery_attempt']['status']=='failed'
        print('PASS: independent values, allocation histories, controls, custody and execution receipts')
    else:
        assert args.raw and args.output
        args.output.write_text(json.dumps(retain(args.raw.resolve()),indent=2)+'\n')


if __name__=='__main__': main()
