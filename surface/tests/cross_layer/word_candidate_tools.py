#!/usr/bin/env python3
"""Actual normal word tools and frozen edit/provider freshness cases."""
from importlib import import_module
import json
import os
from pathlib import Path
import re
import shutil
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
support = import_module('surface.tests.libraries.multi-output.admission.candidate_run')


def main():
    with support.CandidateRun('normal-word-tools-freshness-v1', __doc__) as run:
        data = run.data
        data.update(public_tool_orders=0, freshness_cases=0, emitted_admissions=0,
                    host_cases='separate-receiver', runtime='separate-receiver')
        run.run('python-version', [sys.executable, '--version'])
        run.run('lean-version', [run.lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')
        wanted = [c for c in run.corpus['cases'] if c['kind'] not in ('native-export', 'legacy')]
        assert len(wanted) == 21
        for order in run.corpus['sources']:
            directory, source, provider = run.fixture(order, 'public-tools')
            original = source.read_text()
            run.run(order + '-provider-check', [support.CORE / 'vive', 'check', provider])
            interface = json.loads(run.run(order + '-provider-query', [support.CORE / 'declarations', provider]))
            checked = run.cli(order + '-check', ['check'], source, provider)
            assert checked['status'] == 'checked' and checked['core_admission'] == 'not-run'
            api = run.cli(order + '-api', ['api'], source, provider, ['--entry', 'run'])
            assert api['functions']['run']['result'] == 'word_candidate.Reply'
            assert api['functions']['run']['parameters'] == [['n', 'word_candidate.N']]
            core_api = json.loads(run.run(order + '-core-api', [ROOT / 'surface/vive', 'core-api', provider,
                '--select', 'deliver', '--core-query', 'compiled', '--lake', run.lake]))
            assert core_api['procedures'] == [p for p in interface['procedures'] if p['name'] == 'deliver']
            contexts = []
            for mode in ('structured', 'source', 'auto'):
                reply = json.loads(run.run(order + '-context-' + mode, [sys.executable, ROOT / 'surface/tools/context.py',
                    source, '--entry', 'run', '--format', mode, *run.common(provider)]))
                assert reply['validation'] == 'surface-check-passed'
                contexts.append(dict(format=mode, reply=reply))
            inspected = run.inspect(order + '-inspect', source, provider)
            assert inspected['body'] == '{ return deliver(n); }'
            for calls in ('inline', 'shared'):
                program, mapping = directory / (calls + '.vive'), directory / (calls + '.map.json')
                reply = run.cli(order + '-' + calls + '-emit', ['emit-core-export'], source, provider,
                    ['--entry', 'run', '--calls', calls, '--output', program, '--map', mapping], json_reply=False)
                assert reply == ''
                run.run(order + '-' + calls + '-Core-check', [support.CORE / 'vive', 'check', program])
                assert mapping.is_file() and json.loads(mapping.read_text())
                data['artifacts'].append(dict(order=order, calls=calls, source=original,
                    provider=provider.read_text(), dependencies=run.corpus['files'], core=program.read_text(),
                    mappings=json.loads(mapping.read_text()), api=api, emission_reply=reply))
                data['emitted_admissions'] += 1
            run.unchanged(source, original, directory)
            data['cases'].append(dict(id='public-tools', order=order, status='passed', source=original,
                provider_interface=interface, api=api, contexts=contexts, inspection=inspected))
            data['public_tool_orders'] += 1
            for case in wanted:
                name, kind = case['id'], case['kind']
                directory, source, provider = run.fixture(order, name)
                prefix = order + '-' + name
                original = source.read_text()
                old_target = None
                if kind == 'equal-byte-symlink-retarget':
                    path = directory / case['path']
                    if case['path'] == 'provider.vive':
                        for leaf in ('first', 'second'):
                            place = directory / leaf
                            place.mkdir()
                            for file in ('provider.vive', 'helper.vive', 'unused.vive'):
                                shutil.copyfile(directory / file, place / file)
                    else:
                        for leaf in ('first', 'second'):
                            place = directory / leaf
                            place.mkdir()
                            shutil.copyfile(path, place / path.name)
                    path.unlink()
                    path.symlink_to(directory / 'first' / path.name)
                    old_target = path.resolve()
                    old_bytes = old_target.read_bytes()
                before = run.inspect(prefix + '-inspect', source, provider)
                body = directory / 'body.txt'
                body.write_text('{ return Ok(n,7); }')
                expected = before['revision']
                facts = dict(id=name, order=order, kind=kind, before=before, source_before=original,
                             source_mode_before=0o640, mutations=[])
                if kind in ('apply', 'retry'):
                    body.write_text(case.get('body', '{ return Ok(n,7); }'))
                    reply = run.cli(prefix + '-apply', ['edit', 'apply'], source, provider,
                        ['--entry', 'run', '--expect', expected, '--body-file', body])
                    assert reply['status'] == 'applied' and reply['validation'] == 'surface-check-passed'
                    assert reply['core_admission'] == 'not-run'
                    updated = original.replace('{ return deliver(n); }', body.read_text(), 1)
                    run.unchanged(source, updated, directory)
                    after = run.inspect(prefix + '-inspect-applied', source, provider)
                    assert after['revision'] == reply['revision'] != expected
                    facts.update(applied=reply, after=after)
                    if kind == 'apply':
                        facts.update(status='passed', source_after=source.read_text(), source_mode_after=0o640)
                        data['cases'].append(facts)
                        data['freshness_cases'] += 1
                        run.save('case', prefix)
                        continue
                    original = updated
                elif kind == 'replace':
                    path = directory / case['path']
                    text = path.read_text()
                    assert text.count(case['before']) == 1
                    path.write_text(text.replace(case['before'], case['after'], 1))
                    facts['mutations'].append(dict(path=case['path'], before=text, after=path.read_text()))
                elif kind == 'append-restore-mtime':
                    path = directory / case['path']
                    text, times = path.read_text(), path.stat()
                    path.write_text(text + case['text'])
                    os.utime(path, ns=(times.st_atime_ns, times.st_mtime_ns))
                    assert path.stat().st_mtime_ns == times.st_mtime_ns
                    facts['mutations'].append(dict(path=case['path'], before=text, after=path.read_text(), mtime_restored=True))
                elif kind == 'equal-byte-symlink-retarget':
                    path = directory / case['path']
                    path.unlink()
                    path.symlink_to(directory / 'second' / path.name)
                    assert path.read_bytes() == old_bytes and old_target.read_bytes() == old_bytes
                    facts['mutations'].append(dict(path=case['path'], old_target=run.norm(old_target),
                        new_target=run.norm(path.resolve()), equal_bytes=True, old_target_intact=True, text=old_bytes.decode()))
                elif kind == 'rename-input':
                    text = provider.read_text()
                    provider.write_text(re.sub(r'\bn\b', 'other', text))
                    run.run(prefix + '-valid-changed-Core', [support.CORE / 'vive', 'check', provider])
                    facts['mutations'].append(dict(path='provider.vive', before=text, after=provider.read_text()))
                elif kind == 'invalid-body':
                    body.write_text(case['body'])
                elif kind == 'wrong-revision':
                    expected = (run.run(prefix + '-source-blob', ['git', 'hash-object', '--no-filters', '--stdin'],
                        stdin=source.read_text()).strip() if case['revision'] == 'source-blob' else api['fingerprint'])
                else:
                    assert kind == 'selection'
                # Mutating the selected root externally changes the bytes we
                # require a refused editor to preserve, not its old edit token.
                refused_bytes = source.read_text()
                if kind == 'selection':
                    reply = run.cli(prefix + '-refuse', ['edit', 'inspect'], source, provider,
                                    ['--entry', case['entry']], 2)
                else:
                    reply = run.cli(prefix + '-refuse', ['edit', 'apply'], source, provider,
                        ['--entry', 'run', '--expect', expected, '--body-file', body], 2)
                code = reply.get('code', reply.get('diagnostic', {}).get('code'))
                assert code == case.get('old_edit', case.get('expected')), (prefix, reply)
                run.unchanged(source, refused_bytes, directory)
                assert not any(directory.glob('*.map.json')) and not (directory / 'emitted.vive').exists()
                facts.update(refusal=reply, source_after=source.read_text(), source_mode_after=0o640,
                             absent_products=[run.norm(directory / 'emitted.vive'), run.norm(directory / 'emitted.map.json')])
                if kind == 'rename-input':
                    fresh = run.cli(prefix + '-fresh-check', ['check'], source, provider, code=2)
                    assert fresh['diagnostic']['code'] == case['fresh_check']
                    facts['fresh_check'] = fresh
                elif code == 'E_STALE':
                    fresh = run.inspect(prefix + '-fresh-inspect', source, provider)
                    assert fresh['revision'] != expected
                    if kind == 'wrong-revision':
                        assert fresh['revision'] == before['revision']
                    else:
                        assert fresh['revision'] != before['revision']
                    current_api = run.cli(prefix + '-fresh-api', ['api'], source, provider, ['--entry', 'run'])
                    assert current_api['fingerprint'] == api['fingerprint']
                    facts.update(after=fresh, before_api=api, after_api=current_api)
                facts['status'] = 'passed'
                data['cases'].append(facts)
                data['freshness_cases'] += 1
                run.save('case', prefix)
        assert data['public_tool_orders'] == 2 and data['freshness_cases'] == 42
        assert data['emitted_admissions'] == 4 and len(data['cases']) == 44
    print('PASS:two normal tool orders,42 independent edit/freshness cases,four emitted Core admissions')


if __name__ == '__main__':
    main()
