#!/usr/bin/env python3
"""Exercise real public tools against frozen lexical admission expectations."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEXICAL = HERE.parent
ROOT = HERE.parents[5]
CORE = ROOT / 'core'


def main():
    assert __debug__, 'qualification requires assertions'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--closed', action='store_true', help='retain the actual pre-admission refusal')
    args = parser.parse_args(); out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert revision == tools
    status = ['git', 'status', '--porcelain', '--', 'surface/compiler', 'surface/tools',
              str(LEXICAL.relative_to(ROOT)), 'core']
    assert not subprocess.check_output(status, cwd=ROOT, text=True).strip(), 'commit qualification sources first'
    corpus = json.loads((HERE / 'public-cases.json').read_text())
    scopes = json.loads((HERE / corpus['scope_and_import_refusals']).read_text())
    negatives = json.loads((HERE / corpus['source_refusals']).read_text())['negative']
    boundary = json.loads((LEXICAL / 'source/boundary.json').read_text())['formals']
    provider = out / 'provider.vive'
    provider.write_text((CORE / 'bench/resource/owned-read/protocol.vive').read_text() +
                        (CORE / 'bench/resource/read-continuations/fixture.vive.in').read_text())
    report = dict(status='running', source_revision=revision, core_tools_built_from=tools,
        working_changes=[], route='normal public CLI', public_admission=False,
        phase='closed-boundary' if args.closed else 'admission', commands=[], cases=[], refusals=[],
        physical_adapter=False, native_execution=False, limits=corpus['limits'])

    def save():
        temp = out / 'report.tmp'; temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(out / 'report.json')

    def run(label, argv, *, expected=0, decode=True):
        result = subprocess.run(list(map(str, argv)), cwd=ROOT, capture_output=True, text=True, timeout=180)
        norm = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
        report['commands'].append(dict(label=label, argv=[norm(str(a)) for a in argv], exit_code=result.returncode,
            stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save(); assert result.returncode == expected, (label, result.stdout, result.stderr)
        assert not (result.stderr if expected == 0 else result.stdout)
        text = result.stdout if expected == 0 else result.stderr
        return json.loads(text) if decode else text

    def command(action, path, *extra):
        return [ROOT / 'surface/vive', action, path, *extra, '--core-library', provider,
                '--core-query', 'compiled', '--lake', lake]

    def reject(label, path, code, *, action='check', extra=()):
        failure = run(label, command(action, path, *extra), expected=2)
        assert failure['diagnostic']['code'] == code, (label, failure)
        report['refusals'].append(dict(id=label, diagnostic=failure['diagnostic']))

    save()
    try:
        query = run('provider', [ROOT / 'surface/vive', 'core-api', provider, '--core-query', 'compiled', '--lake', lake])
        assert not {'fixture_ready', 'decode_ack', 'decode_target'} & {p['name'] for p in query['procedures']}
        for name in corpus['positive']:
            directory = out / name; directory.mkdir(); path = directory / 'candidate.vive'
            source = (LEXICAL / 'source' / (name + '.vive')).read_text(); path.write_text(source)
            context_command = [sys.executable, ROOT / 'surface/tools/context.py', path, '--entry', 'finish',
                               '--core-library', provider, '--lake', lake]
            if args.closed:
                for tool, argv in [('check', command('check', path)), ('context', context_command)]:
                    refusal = run(name + '-' + tool, argv, expected=2)
                    assert refusal['diagnostic'] == corpus['closed_diagnostic']
                    report['refusals'].append(dict(id=name + '-' + tool, diagnostic=refusal['diagnostic']))
                continue
            checked = run(name + '-check', command('check', path))
            assert checked['private_unit_profile'] == corpus['profile'] and checked['core_admission'] == 'not-run'
            assert run(name + '-api', command('api', path))['functions'] == {}
            unit = directory / 'unit.vive'; mapping = directory / 'map.json'
            assert run(name + '-emit', command('emit-core-unit', path, '--entry', 'finish', '--output', unit,
                       '--map', mapping), decode=False) == ''
            run(name + '-core', [CORE / '.lake/build/bin/vive', 'check', unit], decode=False)
            contracts = []
            for mode in corpus['context_formats']:
                context = run(name + '-context-' + mode, [*context_command, '--format', mode])
                contract = context.get('functions', context.get('operation_contracts'))['finish']
                assert contract['public'] is False and 'experimental' not in contract
                assert contract['admission'] == corpus['profile'] and contract['source_form'] == corpus['source_form']
                assert contract['roles'] == boundary
                assert contract['ordinary_exits'] == {e: [f['name'] for f in boundary if f[e]] for e in ('ok', 'err')}
                assert contract['result_fields'] == ['identity', 'kind', 'payload', 'receipt']
                assert contract['declaration'] == source.split(';', 1)[1].strip()
                assert contract['body'] == 'private lexical operation continuations'
                assert len(contract['locations']['calls']) == len(contract['resolved_calls']) == 7
                assert context['boundaries']['core_admission'] == 'not-run'
                assert 'libraries unbound' in context['boundaries']['revision']
                contracts.append(contract)
            assert contracts[0] == contracts[1] == contracts[2]
            maps = json.loads(mapping.read_text())['mappings']
            assert [r['core_line'] for r in maps] == list(range(4, 39))
            assert all(r['source'] == 'candidate.vive' and r['line'] > 0 and r['column'] > 0 for r in maps)
            report['cases'].append(dict(id=name, contract=contracts[0], source_map=maps))
        if not args.closed:
            source = (LEXICAL / 'source/selector.vive').read_text()
            path = out / 'candidate.vive'; path.write_text(source)
            for case in corpus['closed_tools']:
                destination = out / ('forbidden-' + case['command'])
                extra = ['--entry', case['entry'], '--output', destination]
                reject('tool-' + case['command'], path, case['code'], action=case['command'], extra=extra)
                assert not destination.exists()
            reject('shared-export', path, 'S_ENTRY', action='emit-core-export',
                   extra=['--entry', 'finish', '--calls', 'shared', '--output', out / 'forbidden-shared'])
            assert not (out / 'forbidden-shared').exists()
            refusal = run('scalar-edit', [sys.executable, ROOT / 'surface/tools/edit.py', 'inspect', path,
                                         '--entry', 'finish'], expected=2)
            assert refusal['code'] == 'E_ENTRY'; report['refusals'].append(dict(id='scalar-edit', code='E_ENTRY'))
            missing = run('missing-provider', [ROOT / 'surface/vive', 'check', path], expected=2)
            assert missing['diagnostic']['code'] == 'S_LIBRARY'
            report['refusals'].append(dict(id='missing-provider', diagnostic=missing['diagnostic']))
            for case in negatives:
                path.write_text(source.replace(case['old'], case['new']))
                reject('source-' + case['id'], path, case['code'])
            head, body = source.split(';', 1)
            for case in scopes['scope_refusals']:
                text = head + ';\n' + case.get('prefix', '') + body.lstrip() + case.get('suffix', '')
                if 'extra_lexical' in case: text += body.replace('finish(', case['extra_lexical'] + '(', 1)
                path.write_text(text)
                for filename, contents in case.get('files', {}).items(): (out / filename).write_text(contents)
                reject('scope-' + case['id'], path, case['code'])
            for case in scopes['import_refusals']:
                path.write_text(case['entry'])
                (out / 'dependency.vive').write_text(source.replace('module lexical;', 'module dependency;'))
                if 'bridge' in case: (out / 'bridge.vive').write_text(case['bridge'])
                reject('import-' + case['id'], path, case['code'])
        assert not subprocess.check_output(status, cwd=ROOT, text=True).strip()
        assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == revision
        report.update(status='closed-confirmed' if args.closed else 'passed', public_admission=not args.closed)
        save(); print('PASS: lexical normal tools', report['status'], len(report['commands']), 'receipts')
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__':
    main()
