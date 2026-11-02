"""Validate actual declaration receipts against the independently frozen cases."""
import hashlib
import json
from pathlib import Path
import re
from surface.tests.retained_evidence.core_source import admitted, declarations

HERE = Path(__file__).resolve().parent
BASE = '$VIVE_ROOT/surface/tests/libraries/multi-output/admission'
CORE = '$VIVE_ROOT/core/.lake/build/bin/'


def validate(data):
    assert data['status'] == 'passed' and data['route'] == 'internal-word-declaration-acceptance-v1'
    assert data['source_dirty'] is False and data['normal_admission'] is False
    assert data['oracle_freeze'] == 'e18e9f34'
    for field in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[field])
    corpus = json.loads((HERE / 'declarations.json').read_text())['cases']
    cases = {row['id']: row for row in data['cases']}
    assert len(cases) == len(data['cases']) == len(corpus) == 24
    assert set(cases) == {row['id'] for row in corpus}
    commands = {row['label']: row for row in data['commands']}
    assert len(commands) == len(data['commands']) == 179
    emissions = {(row['case'], row['storage'], row['calls']): row for row in data['emissions']}
    assert len(emissions) == len(data['emissions']) == 18
    used, wanted = set(), set()

    def command(label, argv, code=0, cwd='$VIVE_ROOT'):
        used.add(label)
        row = commands[label]
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == code and 'outcome' not in row
        if code == 0:
            assert not row['stderr']
        return row

    def diagnostic(reply, code, name):
        value = reply['diagnostic']
        assert value['code'] == code and isinstance(value['message'], str) and value['message']
        column = 5 if name == 'public-source-prototype' else 9 if name == 'outcome-input' else 1
        assert (value['line'], value['column']) == (2, column)

    def probe(name, storage, calls, output, code=0):
        directory = '$RUNS/' + name
        label = (name + '-internal-probe' if (storage, calls) == ('ordinary', 'inline')
                 else '-'.join((name, storage, calls, 'emit')))
        row = command(label, ['$VIVE_ROOT/.venv/bin/python', BASE + '/declaration_probe.py',
            directory + '/source.vive', '--provider', directory + '/provider.vive',
            '--interface', directory + '/interface.json', '--output', output,
            '--calls', calls, '--storage', storage], code)
        assert not row['stderr']
        return json.loads(row['stdout'])

    command('python-version', ['$VIVE_ROOT/.venv/bin/python', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    accepted = refused = normal = 0
    for frozen in corpus:
        name = frozen['id']
        case = cases[name]
        directory = '$RUNS/' + name
        provider, source = directory + '/provider.vive', directory + '/source.vive'
        assert case['provider'] == frozen['provider'] and case['source'] == frozen['source']
        checked = command(name + '-provider-check', [CORE + 'vive', 'check', provider])
        assert admitted(checked['stdout'])
        query = command(name + '-declarations', [CORE + 'declarations', provider])
        interface = json.loads(query['stdout'])
        assert case['interface'] == interface
        procedures = {p['name']: p for p in interface['procedures']}
        assert len(procedures) == len(interface['procedures'])
        proc = procedures.get('deliver')
        if frozen['query_expectations'].get('exported') is False:
            assert proc is None
        for key in ('params', 'keyParams', 'orderParams'):
            if key in frozen['query_expectations']:
                assert proc[key] == frozen['query_expectations'][key]
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']
        actions = {row['action']: row for row in case['normal']}
        assert len(actions) == len(case['normal']) == 3 and set(actions) == {'check', 'inline', 'shared'}
        for action, row in actions.items():
            output = directory + '/normal-' + action + '.vive'
            mapping = output.removesuffix('.vive') + '.map.json'
            argv = (['$VIVE_ROOT/surface/vive', 'check', source, *common] if action == 'check' else
                ['$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', action,
                 '--output', output, '--map', mapping, *common])
            result = command(name + '-normal-' + action, argv, 2)
            assert not result['stdout']
            assert row['reply'] == json.loads(result['stderr'])
            assert row['reply']['status'] == 'rejected'
            diagnostic(row['reply'], frozen['normal_expected'], name)
            assert row['absent_outputs'] == [output, mapping]
            normal += 1
        initial_output = directory + '/ordinary-inline.vive'
        internal = case['internal']
        ok = frozen['internal_expected'] == 'accepted'
        assert probe(name, 'ordinary', 'inline', initial_output, 0 if ok else 2) == internal
        assert internal['public_admission'] is False and internal['source'] == frozen['source']
        if not ok:
            refused += 1
            assert internal['status'] == 'refused'
            assert set(internal) == {'status', 'public_admission', 'source', 'diagnostic'}
            diagnostic(internal, frozen['internal_expected'], name)
            assert case['absent_internal_outputs'] == [initial_output, directory + '/ordinary-inline.map.json']
            continue
        accepted += 1
        assert 'absent_internal_outputs' not in case
        empty = name == 'empty-alternatives'
        contract = dict(profile='scalar-0', module='word_declaration_candidate', domains={'N': [0, 9]},
            functions={'run': {'parameters': [['n', 'N']], 'result': 'Answer'}},
            sums={'Answer': [['Err', [] if empty else ['N']], ['Ok', [] if empty else ['N']]]})
        fingerprint = hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        api = {**contract, 'fingerprint': fingerprint}
        for storage in ('ordinary', 'temporary', 'lazy'):
            for calls in ('inline', 'shared'):
                key = name, storage, calls
                wanted.add(key)
                emission = emissions[key]
                output = directory + '/' + storage + '-' + calls + '.vive'
                reply = internal if (storage, calls) == ('ordinary', 'inline') else probe(name, storage, calls, output)
                assert emission['reply'] == reply
                assert reply['status'] == 'internal-declaration-emission' and reply['public_admission'] is False
                assert reply['source'] == frozen['source'] and reply['api'] == api
                assert (reply['inputs'], reply['outputs'], reply['storage'], reply['calls']) == (1, 1 if empty else 2, storage, calls)
                core = emission['core']
                assert declarations(core).startswith('import provider.vive\n') and core.endswith('end\n')
                headers = [line for line in core.splitlines() if line.startswith('proc surface_export ')]
                assert len(headers) == 1 and 'call deliver ' in core
                formals = headers[0].split(' ok ', 1)[0]
                assert len(re.findall(r'\bv\d+:word\b', formals)) == 1
                assert len(re.findall(r'\bv\d+\?:word\b', formals)) == (1 if empty else 2)
                assert reply['mappings']
                for mapping in reply['mappings']:
                    assert set(mapping) == {'core_line', 'line', 'column'}
                    assert 1 <= mapping['core_line'] <= len(core.splitlines())
                    line = mapping['line']
                    assert 1 <= line <= len(frozen['source'].splitlines())
                    assert 1 <= mapping['column'] <= len(frozen['source'].splitlines()[line - 1])
                command('-'.join((name, storage, calls, 'check')), [CORE + 'vive', 'check', output])
    assert wanted == set(emissions) and used == set(commands)
    assert (accepted, refused, normal) == (3, 21, 72)
    for name, count in dict(core_admissions=24, actual_queries=24, internal_acceptances=accepted,
            internal_refusals=refused, normal_cli_refusals=normal, emitted_admissions=len(wanted)).items():
        assert data[name] == count
