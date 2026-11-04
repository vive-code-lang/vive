"""Validate retained current admission; this is not a runtime qualification."""
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
BASE = '$VIVE_ROOT/'


def validate(data, phase='baseline'):
    assert phase in ('baseline', 'candidate')
    label = 'current' if phase == 'baseline' else 'candidate'
    assert data['status'] == f'passed-{label}-admission-only'
    assert data['route'] == f'literal-position-{label}-admission-v1'
    assert data.get('phase', 'baseline') == phase
    assert data['runtime_execution'] is False
    for key in ('source_revision', 'core_tools_built_from', 'contract_freeze', 'diagnostic_freeze'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    commands = {r['label']: r for r in data['commands']}
    assert len(commands) == len(data['commands'])
    corrections = json.loads((HERE / 'position-corrections.json').read_text())['corrections']
    wanted, cases, admissions = [], [], 0

    def command(label, argv, code=0):
        wanted.append(label)
        row = commands[label]
        assert row['argv'] == argv and row['exit_code'] == code and 'outcome' not in row
        assert not row['stderr'] if code == 0 else not row['stdout']
        return row['stdout'] if code == 0 else row['stderr']

    for name in ('literal-positions.json', 'literal-ordering.json'):
        corpus = json.loads((HERE / name).read_text())
        group = name.removesuffix('.json')
        directory = '$RUNS/' + group
        provider = (directory + '/provider.vive' if name == 'literal-ordering.json'
                    else BASE + corpus['provider'])
        if name == 'literal-ordering.json':
            assert command(group + '-model-check', [BASE + 'core/.lake/build/bin/vive',
                'check', directory + '/reference-provider.vive']) == 'checked 3 procedures\n'
        assert command(group + '-provider-check', [BASE + 'core/.lake/build/bin/vive',
            'check', provider]) == ('checked 3 procedures\n' if name == 'literal-ordering.json'
                                    else 'checked 1 procedures\n')
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']
        for frozen in corpus['cases']:
            case = data['cases'][len(cases)]
            expected = dict(frozen[phase])
            for correction in corrections:
                if correction['corpus'] == name and correction['case'] == frozen['id']:
                    assert expected == dict(status='rejected', code=correction['old_code'])
                    expected['code'] = correction['new_code']
            assert case['corpus'] == name and case['id'] == frozen['id']
            assert case['source'] == frozen['source']
            assert case['frozen_expected'] == frozen[phase] and case['expected'] == expected
            prefix = group + '-' + frozen['id']
            folder = directory + '/' + frozen['id']
            source = folder + '/source.vive'
            code = 0 if expected['status'] == 'checked' else 2
            reply = json.loads(command(prefix + '-check',
                [BASE + 'surface/vive', 'check', source, *common], code))
            assert reply['status'] == expected['status']
            if code:
                assert reply['diagnostic']['code'] == expected['code']
            else:
                assert reply['core_admission'] == 'not-run'
                assert reply['profile'] == 'scalar-0-readonly-bytes'
            for index, strategy in enumerate(('inline', 'shared')):
                product, mapping = folder + '/' + strategy + '.vive', folder + '/' + strategy + '.map.json'
                emitted = command(prefix + '-' + strategy, [BASE + 'surface/vive', 'emit-core-export',
                    source, '--entry', frozen.get('entry', 'run'), '--calls', strategy,
                    '--output', product, '--map', mapping, *common], code)
                if code:
                    assert json.loads(emitted)['diagnostic']['code'] == expected['code']
                    assert case['products'] == []
                else:
                    assert emitted == '' and len(case['products']) == 2
                    assert command(prefix + '-' + strategy + '-Core-check',
                        [BASE + 'core/.lake/build/bin/vive', 'check', product]).startswith('checked ')
                    saved = case['products'][index]
                    assert saved['strategy'] == strategy and saved['core'].strip()
                    assert saved['mapping']['mappings']
                    assert all(1 <= m['core_line'] <= len(saved['core'].splitlines())
                               for m in saved['mapping']['mappings'])
                    admissions += 1
            cases.append((name, frozen['id']))
    assert len(data['cases']) == len(cases) == 41
    assert list(commands) == wanted and len(wanted) == 126 + admissions
    assert data['core_admissions'] == admissions
    if phase == 'baseline': assert admissions == 18
