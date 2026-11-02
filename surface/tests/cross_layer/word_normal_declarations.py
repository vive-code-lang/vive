#!/usr/bin/env python3
"""Actual normal declaration/refusal neighbors and legacy singleton rejections."""
from importlib import import_module
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.retained_evidence.core_source import for_replay
support = import_module('surface.tests.libraries.multi-output.admission.candidate_run')
HERE = ROOT / 'surface/tests/libraries/multi-output/admission'


def main():
    with support.CandidateRun('normal-word-declaration-neighbors-v1', __doc__) as run:
        corpus = json.loads((HERE / 'declarations.json').read_text())['cases']
        data = run.data
        data.update(declaration_freeze='e18e9f34', provider_admissions=0, actual_queries=0,
                    accepted_tools=0, refused_tools=0, singleton_refusals=0)
        run.run('python-version', [sys.executable, '--version'])
        run.run('lean-version', [run.lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')
        for case in corpus:
            name = case['id']
            directory = run.out / name
            directory.mkdir()
            provider, source = directory / 'provider.vive', directory / 'source.vive'
            case = dict(case, provider=for_replay(case['provider']))
            provider.write_text(case['provider'])
            source.write_text(case['source'])
            run.run(name + '-provider-check', [support.CORE / 'vive', 'check', provider])
            data['provider_admissions'] += 1
            interface = json.loads(run.run(name + '-declarations', [support.CORE / 'declarations', provider]))
            data['actual_queries'] += 1
            record = dict(id=name, provider=case['provider'], source=case['source'], interface=interface, routes=[])
            data['cases'].append(record)
            accepted = case['internal_expected'] == 'accepted'
            for action in ('check', 'api', 'inline', 'shared'):
                product, mapping = directory / (action + '.vive'), directory / (action + '.map.json')
                if action in ('check', 'api'):
                    options = ['--entry', 'run'] if action == 'api' else []
                    operation = [action]
                else:
                    operation = ['emit-core-export']
                    options = ['--entry', 'run', '--calls', action, '--output', product, '--map', mapping]
                if accepted:
                    reply = run.cli(name + '-' + action, operation, source, provider, options,
                                    json_reply=action in ('check', 'api'))
                    if action == 'check':
                        assert reply['status'] == 'checked' and reply['core_admission'] == 'not-run'
                    elif action == 'api':
                        assert reply['functions']['run']['result'] == 'Answer'
                    else:
                        assert reply == '' and mapping.is_file()
                        run.run(name + '-' + action + '-Core-check', [support.CORE / 'vive', 'check', product])
                        data['artifacts'].append(dict(case=name, calls=action, source=case['source'],
                            provider=case['provider'], core=product.read_text(), mappings=json.loads(mapping.read_text())))
                    data['accepted_tools'] += 1
                else:
                    reply = run.cli(name + '-' + action, operation, source, provider, options, 2)
                    assert reply['status'] == 'rejected' and reply['diagnostic']['code'] == case['internal_expected']
                    assert not product.exists() and not mapping.exists()
                    data['refused_tools'] += 1
                record['routes'].append(dict(action=action, reply=reply, outputs_present=product.exists(),
                    mapping_present=mapping.exists()))
                assert source.read_text() == case['source']
                run.save('declaration', name + '-' + action)
        singleton = ROOT / 'surface/tests/libraries/singletons'
        original = (singleton / 'program.vive').read_text()
        rejected = json.loads((singleton / 'cases.json').read_text())['rejected']
        for case in rejected:
            directory = run.out / ('singleton-' + case['name'])
            directory.mkdir()
            provider, source = directory / 'provider.vive', directory / 'source.vive'
            provider.write_text((singleton / 'library.vive').read_text())
            target = case['source'].split('(', 1)[0]
            line = next(line for line in original.splitlines() if line.startswith(target + '('))
            source.write_text(original.replace(line, case['source'], 1))
            for calls in ('check', 'inline', 'shared'):
                product, mapping = directory / (calls + '.vive'), directory / (calls + '.map.json')
                operation = ['check'] if calls == 'check' else ['emit-core-export']
                options = [] if calls == 'check' else ['--entry', 'none', '--calls', calls, '--output', product, '--map', mapping]
                reply = run.cli('singleton-' + case['name'] + '-' + calls, operation, source, provider, options, 2)
                assert reply['diagnostic']['code'] == 'S_LIBRARY' and not product.exists() and not mapping.exists()
                data['singleton_refusals'] += 1
                data['cases'].append(dict(id='singleton-' + case['name'], action=calls, source=source.read_text(),
                    provider=provider.read_text(), reply=reply, output_publications=0))
        assert (data['provider_admissions'], data['actual_queries'], data['accepted_tools'],
                data['refused_tools'], data['singleton_refusals']) == (24, 24, 12, 84, 12)
        assert len(data['artifacts']) == 6 and len(data['commands']) == 164
    print('PASS:24 actual declarations,12 accepted/84 refused tools,12 singleton refusals,6 emitted admissions')


if __name__ == '__main__':
    main()
