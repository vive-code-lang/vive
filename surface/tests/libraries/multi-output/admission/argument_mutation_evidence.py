"""Check admitted wrong-program receipts against the two frozen literal corpora."""
from surface.tests.retained_evidence.core_source import declarations
from importlib import import_module
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
matrix = import_module('surface.tests.libraries.multi-output.admission.argument_evidence')
mutations = import_module('surface.tests.libraries.multi-output.admission.argument_mutations')
factory = import_module('surface.tests.libraries.multi-output.admission.argument_sources')
BASE = matrix.BASE
CORE = matrix.CORE


def validate(data):
    assert data['status'] == 'passed'
    assert data['route'] == 'admitted-word-argument-mutations-v1'
    assert data['source_dirty'] is False and data['normal_admission'] is False
    assert data['oracle_freeze'] == 'cc6a9b0a' and data['mutation_freeze'] == 'fa551ea1'
    for name in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[name])
    corpus = json.loads((HERE / 'arguments.json').read_text())
    families = {f['id']: f for f in corpus['families']}
    frozen = json.loads((HERE / 'argument-mutants.json').read_text())['mutants']
    commands = {r['label']: r for r in data['commands']}
    assert len(commands) == len(data['commands']) == 246
    used = set()

    def command(label, argv, cwd='$VIVE_ROOT'):
        used.add(label)
        row = commands[label]
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == 0 and row['stderr'] == '' and 'outcome' not in row
        return row

    command('compiler-version', ['clang-18', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], '$VIVE_ROOT/core')
    programs = {p['subject']: p for p in data['programs']}
    assert len(programs) == len(data['programs']) == 24
    wanted = set()
    observations = {}
    for mutation in frozen:
        family = families[mutation['family']]
        case = next(c for c in family['cases'] if c['id'] == mutation['case'])
        intended = matrix.answer(case)
        assert intended == mutation['intended'] and intended != mutation['mutated']
        directory = '$RUNS/' + mutation['id']
        provider = directory + '/provider.vive'
        declaration = json.loads(command(mutation['id'] + '-declarations', [CORE + 'declarations', provider])['stdout'])
        assert any(p['name'] == 'deliver' for p in declaration['procedures'])
        for storage in ('ordinary', 'temporary', 'lazy'):
            for calls in ('inline', 'shared'):
                name = '-'.join((mutation['id'], storage, calls))
                wanted.add(name)
                program = programs[name]
                assert {k: program[k] for k in ('mutation', 'scope', 'family', 'entry', 'storage', 'calls')} == dict(
                    mutation=mutation['id'], scope=mutation['scope'], family=family['id'], entry=mutation['entry'], storage=storage, calls=calls)
                assert program['source'] == factory.source(family)
                width = 1 if mutation['entry'] == 'ignore' else family['width']
                assert program['outputs'] == width
                assert program['inputs'] == len(case['inputs'])
                assert declarations(program['ordinary_provider']) == factory.provider(family)
                changed = mutations.mutate(program['ordinary_core'], program['ordinary_provider'], mutation['kind'], family)
                assert (program['mutated_core'], program['mutated_provider']) == changed
                if mutation['scope'] == 'provider':
                    assert program['ordinary_core'] == program['mutated_core']
                    assert program['ordinary_provider'] != program['mutated_provider']
                else:
                    assert mutation['scope'] == 'wrapper'
                    assert program['ordinary_core'] != program['mutated_core']
                    assert program['ordinary_provider'] == program['mutated_provider']
                place = directory + '/' + storage + '-' + calls
                path = place + '/program.vive'
                receipt = json.loads(command(name + '-emit', ['$VIVE_ROOT/.venv/bin/python', BASE + '/emit.py',
                    directory + '/source.vive', '--provider', provider, '--interface', directory + '/interface.json',
                    '--entry', mutation['entry'], '--calls', calls, '--storage', storage, '--output', path])['stdout'])
                assert receipt['status'] == 'experimental-structured-word-emission'
                assert receipt['public_admission'] is False and receipt['inputs'] == len(case['inputs'])
                assert receipt['outputs'] == width and receipt['storage'] == storage
                assert receipt['source'] == program['source'] and receipt['api'] == program['api']
                assert receipt['mappings'] == program['ordinary_mappings'] and program['ordinary_mappings']
                assert 'mappings' not in program and 'public_admission' not in program
                command(name + '-check', [CORE + 'vive', 'check', path])
                reference = command(name + '-reference', ['$LAKE', 'env', 'lean', '--run',
                    '$VIVE_ROOT/surface/tests/results/Reference.lean', path, 'surface_export',
                    ','.join(map(str, case['inputs'])) if case['inputs'] else '-'], '$VIVE_ROOT/core')
                assert json.loads(reference['stdout']) == mutation['mutated']
                exported = command(name + '-export', [CORE + 'nativeC', 'export', path, 'surface_export', 'vive_arguments'])
                assert type(exported['stdout_bytes']) is int and exported['stdout_bytes'] > 0
                observations[name, 'reference', 'reference'] = (case, intended, mutation['mutated'])
                for mode, flags in matrix.MODES.items():
                    binary = place + '/' + mode
                    command(name + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                        '-I', '$VIVE_ROOT/core/runtime', place + '/generated.c', place + '/observer.c', '-o', binary])
                    actual = command(name + '-' + mode, [binary, *map(str, case['inputs'])])
                    assert json.loads(actual['stdout']) == mutation['mutated']
                    observations[name, 'native', mode] = (case, intended, mutation['mutated'])
    assert set(programs) == wanted and set(commands) == used
    seen = set()
    counts = dict(reference=0, native=0)
    for row in data['runs']:
        key = row['subject'], row['receiver'], row.get('mode', 'reference')
        assert key not in seen
        seen.add(key)
        case, intended, observed = observations[key]
        assert row['case'] == case and row['intended'] == intended
        assert row['observed'] == observed and observed != intended and row['detected'] is True
        counts[row['receiver']] += 1
    assert seen == set(observations)
    assert data['reference_observations'] == counts['reference'] == 24
    assert data['native_observations'] == counts['native'] == 72
