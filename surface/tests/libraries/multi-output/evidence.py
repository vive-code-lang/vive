"""Validate complete process receipts against the preimplementation literals."""
from copy import deepcopy
import json
from pathlib import Path
import re

from .check import MODES, expected

HERE = Path(__file__).resolve().parent
PREFIX = '$VIVE_ROOT/surface/tests/libraries/multi-output/'


def expand(data):
    result = deepcopy(data)
    if 'format' not in result:
        return result
    assert result.pop('format') == 'structured-word-receipts-v1'
    pools = result.pop('receipt_pools')
    def fetch(name, index):
        assert type(index) is int and 0 <= index < len(pools[name])
        return deepcopy(pools[name][index])
    for row in result['commands']:
        if 'stdout_receipt' in row:
            row['stdout'] = fetch('stdout', row.pop('stdout_receipt'))
    for row in result.get('surface', []):
        for key in ('source', 'api', 'mappings'):
            row[key] = fetch(key, row.pop(key + '_receipt'))
    for row in result.get('programs', []):
        for key in ('source', 'ordinary_core', 'mutated_core', 'mappings'):
            row[key] = fetch(key, row.pop(key + '_receipt'))
    return result


def archive(data):
    (validate_mutations if data['route'] == 'admitted-structured-word-mutations-v1' else validate)(data)
    result = deepcopy(data)
    result['format'] = 'structured-word-receipts-v1'
    pools = result['receipt_pools'] = {name: [] for name in
        ('stdout', 'source', 'api', 'mappings', 'ordinary_core', 'mutated_core')}
    def intern(name, value):
        if value not in pools[name]:
            pools[name].append(value)
        return pools[name].index(value)
    for row in result['commands']:
        if 'stdout' in row:
            row['stdout_receipt'] = intern('stdout', row.pop('stdout'))
    for row in result.get('surface', []):
        for key in ('source', 'api', 'mappings'):
            row[key + '_receipt'] = intern(key, row.pop(key))
    for row in result.get('programs', []):
        for key in ('source', 'ordinary_core', 'mutated_core', 'mappings'):
            row[key + '_receipt'] = intern(key, row.pop(key))
    assert expand(result) == data
    return result


def validate(data):
    data = expand(data)
    assert data['status'] == 'passed' and data['source_dirty'] is False
    assert data['route'] == 'internal-structured-word-calls-v1'
    assert data['oracle_freeze'] == '58534d0b'
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    cases = json.loads((HERE/'cases.json').read_text())['cases']
    source = (HERE/'program.vive').read_text()
    entries = {c['entry'] for c in cases}
    subjects = {(storage, strategy, entry) for storage in ('ordinary', 'temporary', 'lazy')
                for strategy in ('inline', 'shared') for entry in entries}
    subjects.add(('manual', 'core', 'direct'))
    commands = {row['label']: row for row in data['commands']}
    assert len(commands) == len(data['commands'])
    for label, row in commands.items():
        assert 'outcome' not in row
        if label == 'normal-closed':
            assert row['exit_code'] == 2 and not row['stdout']
            assert json.loads(row['stderr'])['diagnostic']['code'] == 'S_LIBRARY'
        else:
            assert row['exit_code'] == 0 and not row['stderr']
    wanted_commands = {'compiler-version', 'lean-version', 'declarations', 'normal-closed'}
    assert commands['declarations']['argv'] == [
        '$VIVE_ROOT/core/.lake/build/bin/declarations', PREFIX + 'provider.vive']
    interface = json.loads(commands['declarations']['stdout'])
    proc, = interface['procedures']
    assert proc['name'] == 'triple' and not any(proc[k] for k in ('params', 'keyParams', 'orderParams'))
    assert [(f['name'], f['ty'], f['entry'], f['ok'], f['err'], f['loanFrom']) for f in proc['formals']] == [
        (n, {'kind':'word'}, present, True, present, None)
        for n, present in [('n', True), ('mode', True), ('a', False), ('b', False), ('c', False)]]
    normal = commands['normal-closed']['argv']
    assert normal == ['$VIVE_ROOT/surface/vive', 'check', PREFIX+'program.vive',
        '--core-library', PREFIX+'provider.vive', '--core-query', 'compiled', '--lake', '$LAKE']
    captured = {}
    for row in data['surface']:
        label = row['subject']
        assert label not in captured
        captured[label] = row
        assert row['status'] == 'experimental-structured-word-emission' and row['public_admission'] is False
        assert row['source'] == source and row['mappings']
        for mapping in row['mappings']:
            assert 0 < mapping['line'] <= len(source.splitlines()) and mapping['column'] > 0
            assert mapping['core_line'] > 0
    runs = {(row['subject'], row['receiver'], row.get('mode', 'reference')): row for row in data['runs']}
    assert len(runs) == len(data['runs'])
    wanted_runs = set()
    for storage, strategy, entry in subjects:
        label = storage+'-'+strategy+'-'+entry
        program = '$RUNS/'+label+'/program.vive'
        selected = [c for c in cases if c['entry'] == entry]
        width, arity = (4 if entry in ('direct','via','repeated') else 2), len(selected[0]['inputs'])
        if strategy != 'core':
            emission = commands[label+'-emit']
            assert emission['argv'][1:] == [PREFIX+'emit.py', PREFIX+'program.vive',
                '--provider', PREFIX+'provider.vive', '--interface', '$RUNS/interface.json',
                '--entry', entry, '--calls', strategy, '--storage', storage, '--output', program]
            receipt = json.loads(emission['stdout'])
            assert {k:v for k,v in captured[label].items() if k != 'subject'} == receipt
            assert receipt['storage'] == storage and receipt['inputs'] == arity and receipt['outputs'] == width
            wanted_commands.add(label+'-emit')
        assert commands[label+'-check']['argv'] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', program]
        procedure = 'observe' if strategy == 'core' else 'surface_export'
        assert commands[label+'-reference']['argv'] == ['$LAKE','env','lean','--run',
            '$VIVE_ROOT/surface/tests/results/Reference.lean',program,procedure,
            *(','.join(map(str,c['inputs'])) for c in selected)]
        assert commands[label+'-export']['argv'] == [
            '$VIVE_ROOT/core/.lake/build/bin/nativeC','export',program,procedure,'vive_outcome']
        assert commands[label+'-export']['stdout_bytes'] > 0
        wanted_commands.update(label+suffix for suffix in ('-check','-reference','-export'))
        for receiver, modes in (('reference', ['reference']), ('native', MODES)):
            for mode in modes:
                key = (label, receiver, mode)
                wanted_runs.add(key)
                row = runs[key]
                assert row['cases'] == selected
                if receiver == 'reference':
                    actual = [json.loads(line) for line in commands[label+'-reference']['stdout'].splitlines()]
                else:
                    binary = '$RUNS/'+label+'/'+mode
                    assert commands[label+'-'+mode+'-build']['argv'] == ['clang-18','-std=c11',*MODES[mode],
                        '-DINPUTS='+str(arity),'-DOUTPUTS='+str(width),'-I','$VIVE_ROOT/core/runtime',
                        '$RUNS/'+label+'/generated.c',PREFIX+'observer.c','-o',binary]
                    wanted_commands.add(label+'-'+mode+'-build')
                    actual = []
                    for i, case in enumerate(selected):
                        command = label+'-'+mode+'-'+str(i)
                        wanted_commands.add(command)
                        assert commands[command]['argv'] == [binary,*map(str,case['inputs'])]
                        actual.append(json.loads(commands[command]['stdout']))
                assert row['observed'] == actual == [expected(c) for c in selected]
    assert set(runs) == wanted_runs and set(commands) == wanted_commands
    assert set(captured) == {'-'.join(s) for s in subjects if s[1] != 'core'}
    assert data['reference_observations'] == 160 and data['native_observations'] == 480


def validate_mutations(data):
    from .mutations import MUTANTS, mutate
    data = expand(data)
    assert data['status'] == 'passed' and data['source_dirty'] is False
    assert data['route'] == 'admitted-structured-word-mutations-v1'
    assert data['public_admission'] is False and data['oracle_freeze'] == '58534d0b'
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    literals = json.loads((HERE/'cases.json').read_text())['cases']
    expected_wrong = {
        'swap-second-and-third-fields': [1,8,10,9],
        'map-Core-refusal-to-source-Ok': [1,0,0,0],
        'skip-ignored-third-field-guard': [0,9],
        'reuse-first-call-outputs-on-refusal': [1,8,9,10],
    }
    commands = {row['label']:row for row in data['commands']}
    assert len(commands) == len(data['commands'])
    for row in commands.values():
        assert row['exit_code'] == 0 and not row['stderr'] and 'outcome' not in row
    assert commands['declarations']['argv'] == [
        '$VIVE_ROOT/core/.lake/build/bin/declarations',PREFIX+'provider.vive']
    programs = {row['subject']:row for row in data['programs']}
    assert len(programs) == len(data['programs'])
    runs = {(row['subject'],row['receiver'],row.get('mode','reference')):row for row in data['runs']}
    assert len(runs) == len(data['runs'])
    wanted_programs,wanted_runs,wanted_commands = set(),set(),{'declarations'}
    for storage in ('ordinary','temporary','lazy'):
        for strategy in ('inline','shared'):
            for kind,(entry,inputs) in MUTANTS.items():
                label=storage+'-'+strategy+'-'+kind
                wanted_programs.add(label)
                program=programs[label]
                assert (program['storage'],program['strategy'],program['entry'],program['mutation']) == (storage,strategy,entry,kind)
                assert program['source'] == (HERE/'program.vive').read_text() and program['mappings']
                assert program['mutated_core'] == mutate(program['ordinary_core'],kind)
                path='$RUNS/'+label+'/program.vive'
                assert commands[label+'-check']['argv'] == ['$VIVE_ROOT/core/.lake/build/bin/vive','check',path]
                assert commands[label+'-reference']['argv'] == ['$LAKE','env','lean','--run',
                    '$VIVE_ROOT/surface/tests/results/Reference.lean',path,'surface_export',','.join(map(str,inputs))]
                assert commands[label+'-export']['argv'] == [
                    '$VIVE_ROOT/core/.lake/build/bin/nativeC','export',path,'surface_export','vive_outcome']
                assert commands[label+'-export']['stdout_bytes'] > 0
                wanted_commands.update(label+suffix for suffix in ('-check','-reference','-export'))
                case=next(c for c in literals if c['entry']==entry and c['inputs']==inputs)
                wrong=dict(inputs=inputs,ok=True,words=expected_wrong[kind],fault=None)
                for receiver,modes in (('reference',['reference']),('native',MODES)):
                    for mode in modes:
                        key=(label,receiver,mode);wanted_runs.add(key)
                        row=runs[key]
                        assert row['case'] == case and row['intended'] == expected(case)
                        assert row['detected'] is True and row['observed'] == wrong != row['intended']
                        command=label+'-reference'
                        if receiver=='native':
                            command=label+'-'+mode
                            wanted_commands.update((command,command+'-build'))
                            binary='$RUNS/'+label+'/'+mode
                            assert commands[command]['argv'] == [binary,*map(str,inputs)]
                            width=2 if entry=='ignore' else 4
                            assert commands[command+'-build']['argv'] == ['clang-18','-std=c11',*MODES[mode],
                                '-DINPUTS='+str(len(inputs)),'-DOUTPUTS='+str(width),'-I','$VIVE_ROOT/core/runtime',
                                '$RUNS/'+label+'/generated.c',PREFIX+'observer.c','-o',binary]
                        assert json.loads(commands[command]['stdout']) == row['observed']
    assert set(programs)==wanted_programs and set(runs)==wanted_runs and set(commands)==wanted_commands
    assert data['reference_observations']==24 and data['native_observations']==72


def validate_reconciliation(data):
    assert data['status']=='passed' and data['source_dirty'] is False
    assert data['route']=='structured-word-core-reconciliation-v1' and data['runtime_reexecuted'] is False
    for key in ('source_revision','core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}',data[key])
    reports=HERE.parents[3]/'docs/research/results/structured-word-calls'
    commands={row['label']:row for row in data['commands']}
    assert len(commands)==len(data['commands'])
    wanted,priors=set(),[]
    counts=dict(admissions=0,exact_c=0,declaration_snapshots=0)
    for kind,filename,validator in [('baseline','qualification',validate),
            ('mutations','admitted-mutations',validate_mutations)]:
        prior=expand(json.loads((reports/(filename+'.json')).read_text()));validator(prior)
        priors.append(dict(kind=kind,source=prior['source_revision'],core_tools=prior['core_tools_built_from']))
        for row in prior['commands']:
            argv=row['argv']
            if argv[0] not in ('$VIVE_ROOT/core/.lake/build/bin/vive',
                    '$VIVE_ROOT/core/.lake/build/bin/nativeC','$VIVE_ROOT/core/.lake/build/bin/declarations'):
                continue
            label=kind+'-'+row['label'];wanted.add(label)
            current=commands[label]
            assert current['exit_code']==0 and not current['stderr'] and 'outcome' not in current
            assert current['argv']==[v.replace('$RUNS','$'+kind.upper()+'_RUNS') for v in argv]
            if argv[0].endswith('/declarations'):
                assert json.loads(current['stdout'])==json.loads(row['stdout'])
                counts['declaration_snapshots']+=1
            elif argv[0].endswith('/nativeC'):
                assert current['stdout_bytes']==row['stdout_bytes'] and current['exact_original_c'] is True
                counts['exact_c']+=1
            else:
                assert current['stdout']==row['stdout']
                counts['admissions']+=1
    assert set(commands)==wanted and data['prior']==priors
    assert counts==dict(admissions=61,exact_c=61,declaration_snapshots=2)
    assert all(data[k]==v for k,v in counts.items())
