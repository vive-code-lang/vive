"""Original frozen controls through normal tools; no compiler-answer reads."""
from importlib import import_module
import json
from pathlib import Path

from .candidate_sources import read
from surface.tests.retained_evidence.core_source import frozen

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]


def cases(rows):
    return [dict(id=r.get('id', r['entry'] + '-' + str(i)), entry=r['entry'], inputs=r['inputs'],
        ok=r.get('ok', not r.get('trap', False)), words=r.get('words', []), fault=r.get('fault'))
        for i, r in enumerate(rows)]


def families():
    result = []
    for profile, filename, freeze in [('arities', 'arities/cases.json', 'fc514362'),
                                      ('edge-values', 'edge-values/cases.json', 'a34cc032'),
                                      ('arguments', 'admission/arguments.json', 'cc6a9b0a')]:
        path = HERE.parent / filename
        corpus = json.loads(path.read_text())
        if profile == 'edge-values':
            selected = json.loads((HERE.parent / 'edge-values/bounded32.json').read_text())
            assert selected['deferred_original_literals'] == 576
            selections = {f['family']: f for f in selected['families']}
            for family in corpus['families']:
                choice = selections[family['id']]
                original = {c['id']: c for c in family['cases']}
                family['cases'] = [original[key] for key in choice['selected_case_ids']] + choice['additional_literals']
        module = ('surface.tests.libraries.multi-output.admission.argument_sources' if profile == 'arguments' else
                  'surface.tests.libraries.multi-output.' + profile + '.sources')
        factory = import_module(module)
        for family in corpus['families']:
            result.append(dict(id=profile + '-' + family['id'], profile=profile, freeze=freeze,
                source=factory.source(family), provider=factory.provider(family), dependencies={},
                width=family['width'], cases=cases(family['cases']), manual=factory.manual(family, '../provider.vive')))
    for family in json.loads((HERE / 'faults.json').read_text())['families']:
        control = import_module('surface.tests.libraries.multi-output.admission.fault_controls')
        result.append(dict(id='faults-' + family['id'], profile='faults', freeze='3ee094f8',
            source=family['source'], provider=family['provider'], dependencies={}, width=family['width'],
            cases=cases(family['cases']), manual=control.manual(family, 'run')))
    candidate = read()
    for order, source in candidate['sources'].items():
        history = next(h for h in candidate['histories'] if h['order'] == order)
        for variant, key in [('baseline', 'baseline'), ('provider', 'provider_body_changed'),
                             ('transitive', 'transitive_body_changed'), ('edited', 'edited_body')]:
            files = dict(candidate['files'])
            if variant in ('provider', 'transitive'):
                name = 'provider-body' if variant == 'provider' else 'provider-transitive-body'
                change = next(c for c in candidate['cases'] if c['id'] == name)
                assert files[change['path']].count(change['before']) == 1
                files[change['path']] = files[change['path']].replace(change['before'], change['after'], 1)
            current = (source.replace('{ return deliver(n); }', '{ return Ok(n,7); }', 1) if variant == 'edited' else source)
            result.append(dict(id='candidate-' + order + '-' + variant, profile='candidate', freeze='fb5e040c',
                source=current, provider=files.pop('provider.vive'), dependencies=files, width=3,
                cases=cases([dict(c, entry='run') for c in history[key]]), manual=None))
    result.append(dict(id='legacy-scalar-result', profile='legacy', freeze='fb5e040c',
        source=candidate['files']['legacy.vive'], provider=candidate['files']['legacy-provider.vive'],
        dependencies={}, width=2, manual=None, cases=cases([
            dict(entry='run', inputs=[0], words=[1, 4]), dict(entry='run', inputs=[1], words=[0, 1]),
            dict(entry='run', inputs=[9], words=[0, 9]), dict(entry='run', inputs=[10], trap=True),
            dict(entry='run', inputs=[18446744073709551615], trap=True)])))
    singleton = LIBRARIES / 'singletons'
    rows = []
    for i, case in enumerate(json.loads((singleton / 'cases.json').read_text())['cases']):
        expected = case['expected']
        rows.append(dict(id='singleton-' + str(i), entry=case['entry'], inputs=case['inputs'],
                         ok=expected['status'] == 'returned', words=expected.get('words', []), fault=None))
    result.append(dict(id='legacy-singletons', profile='singletons', freeze='existing-frozen-corpus',
        source=frozen('fb5e040c', singleton / 'program.vive'), provider=frozen('fb5e040c', singleton / 'library.vive'),
        dependencies={}, width=2, cases=rows, manual=None))
    return result


def dimensions(data):
    artifacts = observations = 0
    for family in data:
        entries = {c['entry'] for c in family['cases']}
        artifacts += len(entries) * 2 + (1 if family['manual'] else 0)
        observations += len(family['cases']) * 2
        if family['manual']:
            observations += sum(c['entry'] == 'run' for c in family['cases'])
    return dict(families=len(data), artifacts=artifacts, reference=observations, native=observations * 3)
