"""Check the complete actual normal-route replay against unchanged literals."""
from surface.tests.retained_evidence.core_source import declarations
from copy import deepcopy
from importlib import import_module
import json
import re

inputs = import_module('surface.tests.libraries.multi-output.admission.normal_runtime_inputs')
controls = import_module('surface.tests.libraries.multi-output.admission.fault_controls')
CORE = '$VIVE_ROOT/core/.lake/build/bin/'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


FIELDS = {'commands': ('stdout',), 'providers': ('source', 'program', 'dependencies', 'interface'),
          'artifacts': ('cases', 'program', 'api', 'mappings', 'observer'), 'runs': ('observed', 'fault_sites')}


def expand(data):
    if 'format' not in data:return deepcopy(data)
    result=deepcopy(data);assert result.pop('format')=='normal-word-runtime-receipts-v1'
    pools=result.pop('receipt_pools')
    for section,names in FIELDS.items():
        for row in result[section]:
            for name in names:
                if name+'_receipt' in row:
                    index=row.pop(name+'_receipt');assert type(index) is int and 0<=index<len(pools[name])
                    row[name]=deepcopy(pools[name][index])
    return result


def archive(data):
    validate(data)
    result=deepcopy(data);result['format']='normal-word-runtime-receipts-v1'
    result['receipt_pools']=pools={name:[] for names in FIELDS.values() for name in names}
    keys={name:{} for name in pools}
    for section,names in FIELDS.items():
        for row in result[section]:
            for name in names:
                if name in row:
                    value=row.pop(name);key=json.dumps(value,sort_keys=True,separators=(',',':'))
                    if key not in keys[name]:keys[name][key]=len(pools[name]);pools[name].append(value)
                    row[name+'_receipt']=keys[name][key]
    assert expand(result)==data
    return result


def write_archive(path,data):
    """Standard JSON with one receipt/pool value per line, preserving content."""
    encoded=archive(data);lines=['{']
    for index,(name,value) in enumerate(encoded.items()):
        prefix='  '+json.dumps(name)+': '
        if isinstance(value,list):
            lines.append(prefix+'[')
            lines.extend('    '+json.dumps(row,separators=(',',':'))+(',' if i+1<len(value) else '') for i,row in enumerate(value))
            lines.append('  ]'+(',' if index+1<len(encoded) else ''))
        elif name=='receipt_pools':
            lines.append(prefix+'{')
            for j,(key,pool) in enumerate(value.items()):
                lines.append('    '+json.dumps(key)+': [')
                lines.extend('      '+json.dumps(row,separators=(',',':'))+(',' if i+1<len(pool) else '') for i,row in enumerate(pool))
                lines.append('    ]'+(',' if j+1<len(value) else ''))
            lines.append('  }'+(',' if index+1<len(encoded) else ''))
        else:lines.append(prefix+json.dumps(value)+(',' if index+1<len(encoded) else ''))
    lines.append('}');path.write_text('\n'.join(lines)+'\n')
    assert expand(json.loads(path.read_text()))==data



def validate(data):
    diagnostic = controls.recorded_diagnostic(data)
    data = expand(data)
    assert data['status'] == 'passed' and data['route'] == 'normal-word-complete-runtime-v1'
    assert data['source_dirty'] is False and data['normal_loader_candidate'] is True and data['qualified_release'] is False
    assert data['base_contract_freeze'] == 'fb5e040c' and data['source_profile_freeze'] == '704f8194'
    assert data['source_comment_profile_freeze'] == '1096fa7b'
    assert data['native_projection'] == ['inputs', 'ok', 'words'] and data['reference_chunk_subjects'] == 8
    assert data['deferred_wide_literals'] == 576
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    corpus = inputs.families()
    families = {f['id']: f for f in corpus}
    assert data['planned'] == inputs.dimensions(corpus) == dict(families=176, artifacts=916, reference=13696, native=41088)
    commands = {r['label']: r for r in data['commands']}
    providers = {r['family']: r for r in data['providers']}
    artifacts = {r['subject']: r for r in data['artifacts']}
    runs = {(r['subject'], r['receiver'], r.get('mode', 'reference')): r for r in data['runs']}
    assert len(commands) == len(data['commands']) == 9098
    assert len(providers) == len(data['providers']) == 176 and set(providers) == set(families)
    assert len(artifacts) == len(data['artifacts']) == 916
    assert len(runs) == len(data['runs']) == 3664
    used, wanted, observed = set(), set(), set()

    def command(label, argv, cwd='$VIVE_ROOT'):
        used.add(label)
        row = commands[label]
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == 0 and not row['stderr'] and 'outcome' not in row
        return row

    command('compiler-version', ['clang-18', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], '$VIVE_ROOT/core')
    for family in corpus:
        name = family['id']
        directory = '$RUNS/' + name
        provider, source = directory + '/provider.vive', directory + '/source.vive'
        record = providers[name]
        captured = dict(record, program=declarations(record['program']),
                        dependencies={path: declarations(text) for path, text in record['dependencies'].items()})
        assert captured == dict(family=name, profile=family['profile'], freeze=family['freeze'], source=family['source'],
            program=declarations(family['provider']), dependencies={path: declarations(text) for path, text in family['dependencies'].items()},
            interface=record['interface'])
        command(name + '-provider-check', [CORE + 'vive', 'check', provider])
        queried = command(name + '-declarations', [CORE + 'declarations', provider])
        assert json.loads(queried['stdout']) == record['interface']
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']
        checked = json.loads(command(name + '-check', ['$VIVE_ROOT/surface/vive', 'check', source, *common])['stdout'])
        assert checked['status'] == 'checked' and checked['core_admission'] == 'not-run'
        for entry in list(dict.fromkeys(c['entry'] for c in family['cases'])):
            api = json.loads(command(name + '-' + entry + '-api', ['$VIVE_ROOT/surface/vive', 'api', source,
                '--entry', entry, *common])['stdout'])
            assert set(api['functions']) == {entry} and re.fullmatch('[0-9a-f]{64}', api['fingerprint'])
            for calls in ('inline', 'shared'):
                subject = name + '-' + calls + '-' + entry
                wanted.add(subject)
                artifact = artifacts[subject]
                place = directory + '/' + calls + '-' + entry
                program, mapping = place + '/program.vive', place + '/program.map.json'
                emitted = command(subject + '-emit', ['$VIVE_ROOT/surface/vive', 'emit-core-export', source,
                    '--entry', entry, '--calls', calls, '--output', program, '--map', mapping, *common])
                assert emitted['stdout'] == '' and artifact['api'] == api
                assert artifact['mappings']['source'] == 'source.vive' and artifact['mappings']['mappings']
                for span in artifact['mappings']['mappings']:
                    assert 1 <= span['core_line'] <= len(artifact['program'].splitlines())
                assert (artifact['entry'], artifact['calls'], artifact['procedure'], artifact['path']) == (entry, calls, 'surface_export', program)
        if family['manual']:
            wanted.add(name + '-manual')
            artifact = artifacts[name + '-manual']
            assert artifact['program'] == family['manual'] and artifact['api'] is None and artifact['mappings'] is None
            assert artifact['calls'] == 'manual' and artifact['entry'] == 'run' and artifact['procedure'] == 'observe'
    assert wanted == set(artifacts)
    for name, artifact in artifacts.items():
        family = families[artifact['family']]
        assert artifact['profile'] == family['profile']
        cases = [c for c in family['cases'] if c['entry'] == artifact['entry']]
        assert artifact['cases'] == cases
        assert artifact['inputs'] == len(cases[0]['inputs']) and artifact['outputs'] == (1 if artifact['entry'] == 'ignore' else family['width'])
        assert artifact['provider'] == '$RUNS/' + family['id'] + '/provider.vive'
        assert artifact['observer'] == controls.native_observer(artifact['inputs'], artifact['outputs'])
        assert isinstance(artifact['program'], str) and artifact['program']
        header = next(line for line in artifact['program'].splitlines() if line.startswith('proc ' + artifact['procedure'] + ' '))
        formals = header.split(' ok ', 1)[0]
        assert len(re.findall(r'\b\w+:word\b', formals)) == artifact['inputs']
        assert len(re.findall(r'\b\w+\?:word\b', formals)) == artifact['outputs']
        program = artifact['path']
        place = program.removesuffix('/program.vive')
        command(name + '-Core-check', [CORE + 'vive', 'check', program])
        export = command(name + '-export', [CORE + 'nativeC', 'export', program, artifact['procedure'], 'vive_arguments'])
        assert type(export['stdout_bytes']) is int and export['stdout_bytes'] > 0
        answers = [{k: c[k] for k in ('inputs', 'ok', 'words')} for c in cases]
        for mode, flags in MODES.items():
            binary = place + '/' + mode
            command(name + '-' + mode + '-build', ['clang-18', '-std=c11', *flags, '-I', '$VIVE_ROOT/core/runtime',
                place + '/generated.c', place + '/observer.c', '-o', binary])
            actual = command(name + '-' + mode, [binary, '--batch'])
            assert actual['stdin'] == ''.join(' '.join(map(str, c['inputs'])) + '\n' for c in cases)
            values = [json.loads(line) for line in actual['stdout'].splitlines()]
            assert values == answers and all(set(v) == {'inputs', 'ok', 'words'} for v in values)
            key = name, 'native', mode
            assert runs[key]['observed'] == answers and 'fault_sites' not in runs[key]
            observed.add(key)
    for offset in range(0, len(data['artifacts']), 8):
        index = offset // 8
        actual = command('reference-' + str(index), ['$LAKE', 'env', 'lean', '--run',
            '$VIVE_ROOT/surface/tests/cross_layer/WordFaultReference.lean', '$RUNS/reference-' + str(index) + '.json'], '$VIVE_ROOT/core')
        rows = [json.loads(line) for line in actual['stdout'].splitlines()]
        chunk = data['artifacts'][offset:offset + 8]
        assert [r['subject'] for r in rows] == [s['subject'] for s in chunk]
        for artifact, row in zip(chunk, rows):
            family = families[artifact['family']]
            controls.validate_fault_sites(family, row['fault_sites'], artifact['provider'])
            answers = [controls.reference_answer(c, artifact['provider'], row['fault_sites'], diagnostic) for c in artifact['cases']]
            assert row['observed'] == answers
            key = artifact['subject'], 'reference', 'reference'
            assert runs[key]['observed'] == answers and runs[key]['fault_sites'] == row['fault_sites']
            observed.add(key)
    assert observed == set(runs) and used == set(commands)
    assert data['core_admissions'] == 1092 and data['source_emissions'] == 750 and data['manual_controls'] == 166
    assert data['reference_observations'] == sum(len(r['observed']) for r in data['runs'] if r['receiver'] == 'reference') == 13696
    assert data['native_observations'] == sum(len(r['observed']) for r in data['runs'] if r['receiver'] == 'native') == 41088
