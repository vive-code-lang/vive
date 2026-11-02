#!/usr/bin/env python3
"""Separate invalid Core declarations from valid-but-unbound byte interfaces."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.retained_evidence.core_source import for_replay
from surface.tests.cross_layer.byte_normal_support import CORE, HERE, NormalByteRun


def main():
    with NormalByteRun('normal-source-byte-declarations-v1') as run:
        path = HERE / 'declarations.json'
        freeze = run.git('log', '-1', '--format=%H', '--', str(path.relative_to(ROOT)))
        assert path.read_bytes() == subprocess.check_output(['git', 'show', freeze + ':' + str(path.relative_to(ROOT))], cwd=ROOT)
        corpus = json.loads(path.read_text())
        data = run.data
        data.update(declaration_freeze=freeze, core_admitted=0, core_refused=0,
            source_binding_refusals=0, normal_refused_operations=0, repair_inspections=0,
            emitted_core_admissions=0, interfaces=[])
        run.run('lean-version', [run.lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')
        for row in corpus['cases']:
            run.unchanged()
            directory = run.out / row['id']
            directory.mkdir()
            provider, source = directory / 'provider.vive', directory / 'source.vive'
            row = dict(row, provider=for_replay(row['provider']))
            provider.write_text(row['provider'])
            source.write_bytes((ROOT / corpus['source']).read_bytes())
            source.chmod(run.contract['file_mode'])
            core_reply = run.run(row['id'] + '-provider-check', [CORE / 'vive', 'check', provider], row['core_exit'])
            if row['core_exit']:
                data['core_refused'] += 1
            else:
                data['core_admitted'] += 1
                interface = json.loads(run.run(row['id'] + '-provider-query', [CORE / 'declarations', provider]))
                data['interfaces'].append(dict(id=row['id'], interface=interface, provider=row['provider']))
                if row['source_exit']:data['source_binding_refusals'] += 1
            replies = {}
            for action in ('check', 'api', 'context', 'inline', 'shared'):
                product, mapping = directory / (action + '.vive'), directory / (action + '.map.json')
                if action == 'context':
                    reply = run.context(row['id'] + '-context', source, corpus['entry'], provider, row['source_exit'])
                elif action in ('inline', 'shared'):
                    reply = run.cli(row['id'] + '-' + action, ['emit-core-export'], source, provider,
                        ['--entry', corpus['entry'], '--calls', action, '--output', product, '--map', mapping],
                        row['source_exit'], json_reply=bool(row['source_exit']))
                    if row['source_exit'] == 0:
                        assert reply == '' and mapping.is_file()
                        run.run(row['id'] + '-' + action + '-Core-check', [CORE / 'vive', 'check', product])
                        data['emitted_core_admissions'] += 1
                else:
                    reply = run.cli(row['id'] + '-' + action, [action], source, provider,
                        ['--entry', corpus['entry']] if action == 'api' else (), row['source_exit'])
                if row['source_exit']:
                    assert reply['diagnostic']['code'] == row['diagnostic']
                    assert not product.exists() and not mapping.exists()
                    data['normal_refused_operations'] += 1
                replies[action] = reply
                assert source.read_bytes() == (ROOT / corpus['source']).read_bytes()
                assert source.stat().st_mode & 0o777 == run.contract['file_mode']
            if row['core_exit'] == 0 and row['source_exit']:
                repair = run.cli(row['id'] + '-repair', ['edit', 'inspect'], source, provider, ['--entry', corpus['entry']])
                assert repair['validation'] == 'surface-check-failed' and repair['core_admission'] == 'not-run'
                assert repair['diagnostic']['code'] == row['diagnostic']
                replies['repair'] = repair
                data['repair_inspections'] += 1
            data['cases'].append(dict(id=row['id'], provider=row['provider'], core_reply=core_reply,
                refusal_layer=row['refusal_layer'], replies=replies, source_after=source.read_text(),
                mode=source.stat().st_mode & 0o777, partial_products=False))
            run.save()
        assert all(data[k] == v for k, v in corpus['expected'].items())
        run.save()
    print('PASS:10 valid/6 refused Core declarations;9 Source binding refusals;75 refused operations;2 emitted admissions')


if __name__ == '__main__':
    main()
