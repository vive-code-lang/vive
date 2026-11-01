#!/usr/bin/env python3
"""Exercise actual normal byte commands, body edits, stale tokens and targets."""
import json
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.byte_normal_support import CORE, HERE, NormalByteRun


def main():
    with NormalByteRun('normal-source-byte-tools-v1') as run:
        data = run.data
        data.update(accepted_operations=0, refused_operations=0, repair_inspections=0,
                    core_admissions=0, stale_refusals=0, invalid_body_refusals=0, target_refusals=0,
                    freshness=[], products=[])
        run.run('python-version', [sys.executable, '--version'])
        run.run('lean-version', [run.lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')

        def emit(label, directory, source, provider, entry, calls):
            product, mapping = directory / (label + '.vive'), directory / (label + '.map.json')
            assert run.cli(label + '-emit', ['emit-core-export'], source, provider,
                ['--entry', entry, '--calls', calls, '--output', product, '--map', mapping], json_reply=False) == ''
            run.run(label + '-Core-check', [CORE / 'vive', 'check', product])
            data['core_admissions'] += 1
            data['accepted_operations'] += 1
            record = dict(subject=label, core=run.norm(product.read_text()), map=json.loads(mapping.read_text()))
            data['products'].append(record)
            return record

        for row in run.corpus['accepted']:
            run.unchanged()
            directory, source, provider = run.fixture(row)
            checked = run.cli(row['id'] + '-check', ['check'], source, provider)
            api = run.cli(row['id'] + '-api', ['api'], source, provider, ['--entry', row['entry']])
            context = run.context(row['id'] + '-context', source, row['entry'], provider)
            assert checked['status'] == 'checked' and checked['core_admission'] == 'not-run'
            assert checked['profile'] == api['profile'] == context['profile'] == row['profile']
            assert context['validation'] == 'surface-check-passed'
            assert context['boundaries']['core_admission'] == 'not-run'
            original = [emit(row['id'] + '-' + calls, directory, source, provider, row['entry'], calls)
                        for calls in ('inline', 'shared')]
            inspected = run.cli(row['id'] + '-inspect', ['edit', 'inspect'], source, provider, ['--entry', row['entry']])
            assert inspected['validation'] == 'surface-check-passed' and inspected['core_admission'] == 'not-run'
            assert inspected['profile'] == row['profile']
            body = next(r['body'] for r in run.contract['replacements'] if r['id'] == row['id'])
            fragment = directory / 'body.txt'
            fragment.write_text(body)
            applied = run.cli(row['id'] + '-apply', ['edit', 'apply'], source, provider,
                ['--entry', row['entry'], '--expect', inspected['revision'], '--body-file', fragment])
            assert applied['validation'] == 'surface-check-passed' and applied['core_admission'] == 'not-run'
            assert applied['revision'] != inspected['revision']
            after_api = run.cli(row['id'] + '-after-api', ['api'], source, provider, ['--entry', row['entry']])
            after_context = run.context(row['id'] + '-after-context', source, row['entry'], provider)
            assert after_api == api and after_context['profile'] == row['profile']
            assert body in source.read_text() and source.stat().st_mode & 0o777 == run.contract['file_mode']
            changed = [emit(row['id'] + '-after-' + calls, directory, source, provider, row['entry'], calls)
                       for calls in ('inline', 'shared')]
            current = source.read_bytes()
            stale = run.cli(row['id'] + '-stale', ['edit', 'apply'], source, provider,
                ['--entry', row['entry'], '--expect', inspected['revision'], '--body-file', fragment], code=2)
            assert stale['diagnostic']['code'] == run.contract['stale_edit_diagnostic']
            assert source.read_bytes() == current
            data['stale_refusals'] += 1
            if row['profile'] == 'scalar-0-readonly-bytes':
                fragment.write_text(run.contract['bad_byte_body'])
                bad = run.cli(row['id'] + '-invalid-body', ['edit', 'apply'], source, provider,
                    ['--entry', row['entry'], '--expect', applied['revision'], '--body-file', fragment], code=2)
                assert bad['diagnostic']['code'] == run.contract['bad_byte_body_diagnostic']
                assert source.read_bytes() == current
                data['invalid_body_refusals'] += 1
            assert not list(directory.glob('.*.tmp'))
            data['cases'].append(dict(id=row['id'], source_after=current.decode(), api=api,
                context=context, inspection=inspected, application=applied, after_context=after_context,
                mode=source.stat().st_mode & 0o777, original=original, after=changed))
            data['accepted_operations'] += 7  # check/api/context/inspect/apply/after-api/after-context

        for row in run.corpus['rejected']:
            directory = run.out / ('refused-' + row['id'])
            directory.mkdir()
            source = directory / 'source.vive'
            source.write_text(row['source'])
            source.chmod(run.contract['file_mode'])
            provider = None
            if row['provider']:
                provider = directory / 'provider.vive'
                shutil.copyfile(ROOT / run.corpus['providers'][row['provider']], provider)
            replies = {}
            for action in run.contract['rejected_routes']:
                product, mapping = directory / (action + '.vive'), directory / (action + '.map.json')
                if action == 'context':
                    reply = run.context(row['id'] + '-refused-context', source, row['entry'], provider, code=2)
                elif action in ('inline', 'shared'):
                    reply = run.cli(row['id'] + '-refused-' + action, ['emit-core-export'], source, provider,
                        ['--entry', row['entry'], '--calls', action, '--output', product, '--map', mapping], code=2)
                elif action == 'inspect':
                    reply = run.cli(row['id'] + '-repair-inspect', ['edit', 'inspect'], source, provider,
                                    ['--entry', row['entry']])
                    assert reply['validation'] == 'surface-check-failed' and reply['core_admission'] == 'not-run'
                    data['repair_inspections'] += 1
                else:
                    reply = run.cli(row['id'] + '-refused-' + action, [action], source, provider,
                                    ['--entry', row['entry']] if action == 'api' else (), code=2)
                assert reply['diagnostic']['code'] == row['diagnostic']
                assert source.read_text() == row['source'] and source.stat().st_mode & 0o777 == run.contract['file_mode']
                assert not product.exists() and not mapping.exists() and not list(directory.glob('.*.tmp'))
                replies[action] = reply
                if action != 'inspect':
                    data['refused_operations'] += 1
            data['cases'].append(dict(id=row['id'], refused=replies, source_after=source.read_text(),
                                     mode=source.stat().st_mode & 0o777, partial_products=False))

        for case_id in ('no-provider-root', 'provider-root'):
            row = next(r for r in run.corpus['accepted'] if r['id'] == case_id)
            directory, source, provider = run.fixture(row, 'targets-' + case_id)
            for target in run.contract['unsupported_targets']:
                if provider is not None and 'with_provider' not in target:
                    continue
                command = target['command']
                product, mapping = directory / (command + '.out'), directory / (command + '.map.json')
                if command == 'emit-core-exports':
                    extra = ['--entry', row['entry'], '--output-dir', product]
                else:
                    extra = ['--entry', row['entry'], '--output', product, '--map', mapping]
                reply = run.cli(case_id + '-target-' + command, [command], source, provider, extra, code=2)
                assert reply['diagnostic']['code'] == target['with_provider' if provider is not None else 'without_provider']
                assert not product.exists() and not mapping.exists()
                data['target_refusals'] += 1

        # A revision covers content and canonical targets, not just API shape.
        for defect in run.contract['freshness']:
            directory, source, provider = run.host_fixture('fresh-' + defect)
            text = source.read_text().replace('pub run(', 'unused()->Bool{return true;}\npub run(', 1)
            text = text.replace('pub domain N', 'import lib.unused as ignored;\npub domain N', 1)
            source.write_text(text)
            library = directory / 'lib'
            library.mkdir()
            unused = library / 'unused.vive'
            unused.write_text('module lib.unused;pub value()->Bool{return true;}\n')
            if defect == 'used-import-body':
                used = library / 'used.vive'
                used.write_text('module lib.used;pub value()->Bool{return true;}\n')
                source.write_text(source.read_text().replace('import lib.unused', 'import lib.used as used;\nimport lib.unused'))
                source.write_text(source.read_text().replace('return probe(last,input[first..last],first);',
                    'if used.value(){return probe(last,input[first..last],first);}'
                    'else{return probe(last,input[first..last],first);}', 1))
            if defect == 'source-symlink-target':
                unused.rename(library / 'a.vive')
                (library / 'b.vive').write_bytes((library / 'a.vive').read_bytes())
                unused.symlink_to('a.vive')
            if defect == 'Core-import-target':
                leaf = directory / 'leaf.vive'
                leaf.rename(directory / 'leaf-a.vive')
                (directory / 'leaf-b.vive').write_bytes((directory / 'leaf-a.vive').read_bytes())
                leaf.symlink_to('leaf-a.vive')
            if defect == 'Core-private-body':
                provider.write_text(provider.read_text() + '\nprivate proc hidden in value:word ok value err value\n  set value 0\n  return ok\nend\n')
            inspected = run.cli('fresh-' + defect + '-inspect', ['edit', 'inspect'], source, provider, ['--entry', 'run'])
            before_api = run.cli('fresh-' + defect + '-api', ['api'], source, provider, ['--entry', 'run'])
            if defect == 'root-body':
                source.write_text(source.read_text().replace('return probe(last,input[first..last],first);',
                    'answer:=probe(last,input[first..last],first);return answer;', 1))
            elif defect == 'private-unused-body':
                source.write_text(source.read_text().replace('unused()->Bool{return true;}', 'unused()->Bool{return false;}'))
            elif defect == 'used-import-body':
                used.write_text(used.read_text().replace('true', 'false'))
            elif defect == 'unused-import-body':
                unused.write_text(unused.read_text().replace('true', 'false'))
            elif defect == 'source-symlink-target':
                unused.unlink()
                unused.symlink_to('b.vive')
            elif defect == 'Core-private-body':
                provider.write_text(provider.read_text().replace('  set value 0\n', '  set value 1\n'))
            elif defect == 'Core-unused-text':
                provider.write_text(provider.read_text() + '\n# Unused Source-independent provider text.\n')
            elif defect == 'Core-import-target':
                leaf.unlink()
                leaf.symlink_to('leaf-b.vive')
            elif defect == 'foreign-declaring-module':
                leaf = directory / 'leaf.vive'
                leaf.write_text(leaf.read_text() + '\n# Foreign declaration module text.\n')
            else:
                raise AssertionError(defect)
            current = source.read_bytes()
            mode = source.stat().st_mode & 0o777
            after_api = run.cli('fresh-' + defect + '-after-api', ['api'], source, provider, ['--entry', 'run'])
            assert before_api == after_api
            fragment = directory / 'body.txt'
            fragment.write_text('{return probe(last,input[first..last],first);}')
            refused = run.cli('fresh-' + defect + '-stale', ['edit', 'apply'], source, provider,
                ['--entry', 'run', '--expect', inspected['revision'], '--body-file', fragment], code=2)
            assert refused['diagnostic']['code'] == run.contract['stale_edit_diagnostic']
            assert source.read_bytes() == current and source.stat().st_mode & 0o777 == mode
            assert not list(directory.glob('.*.tmp'))
            fresh = run.cli('fresh-' + defect + '-refresh', ['edit', 'inspect'], source, provider, ['--entry', 'run'])
            assert fresh['revision'] != inspected['revision']
            accepted = run.cli('fresh-' + defect + '-apply', ['edit', 'apply'], source, provider,
                ['--entry', 'run', '--expect', fresh['revision'], '--body-file', fragment])
            assert accepted['validation'] == 'surface-check-passed'
            data['freshness'].append(dict(id=defect, api_before=before_api, api_after=after_api,
                old=inspected, refused=refused, fresh=fresh, accepted=accepted, before=current.decode(),
                after=source.read_text(), mode=source.stat().st_mode & 0o777, temporaries=0))
            data['stale_refusals'] += 1
            run.save()
        assert data['accepted_operations'] == 88 and data['refused_operations'] == 75
        assert data['repair_inspections'] == 15 and data['core_admissions'] == 32
        assert data['stale_refusals'] == 17 and data['invalid_body_refusals'] == 5
        assert data['target_refusals'] == 7 and len(data['freshness']) == 9
        run.save()
    print('PASS: actual normal byte tools;32 Core admissions,75 refusals,15 repair inspections,17 stale refusals,9 freshness cases')


if __name__ == '__main__':
    main()
