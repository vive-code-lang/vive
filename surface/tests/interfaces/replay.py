#!/usr/bin/env python3
"""Compare the public Surface query adapter with independent declaration facts."""
import argparse
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'


def spelling(ty):
    # Oracle-side projection only, never imported by the Surface adapter.
    if ty['kind'] == 'nominal':
        assert ty['arguments'] == []
        return ty['name']
    if ty['kind'] == 'ref':
        return 'ref<' + spelling(ty['element']) + '>'
    assert ty == {'kind': 'word'}, ty
    return 'word'


def formals(procedure):
    assert procedure['params'] == [] and procedure['keyParams'] == [] and procedure['orderParams'] == []
    return [[f['name'], spelling(f['ty']), f['entry'], f['ok'], f['err'], f['loanFrom']]
            for f in procedure['formals']]


def check_facts(interface, facts):
    assert [{'name': p['name'], 'slots': formals(p)} for p in interface['procedures']] == facts['procedures']
    nominals = interface['nominals']
    assert [n['name'] for n in nominals] == [n['name'] for n in facts['types']]
    for actual, wanted in zip(nominals, facts['types'], strict=True):
        assert actual['params'] == [] and actual['hostOwned'] is False
        # Current projection explicitly exposes absent anchor metadata. These
        # independent source fixtures are unanchored; do not ignore a real one.
        assert actual['anchor'] is None
        assert actual['resource'] == (wanted['kind'] == 'resource')
        assert actual['constructible'] == (not wanted['opaque'])
        assert bool(actual['fields']) == wanted['fields_exposed']


def lexical_facts(facts):
    def spellings(row):
        n = row['name']
        provider = 'other' if n == 'other_probe' else 'provider'
        return [n] if n == 'client' else sorted((n, f'{provider}.{n}'))

    return {kind: [dict(row, name=n) for row in facts[kind] for n in spellings(row)]
            for kind in ('procedures', 'types')}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--lake', default=os.environ.get('LAKE', shutil.which('lake')))
    parser.add_argument('--core-query', choices=['interpreted', 'compiled'], default='interpreted')
    args = parser.parse_args()
    report = {'status': 'running', 'passed': False, 'generated_surface_resources': False,
              'engine': args.core_query,
              'original_freeze_commit': 'bfe19d5', 'order_correction_commit': 'f9273eb',
              'observations': [], 'rejections': [], 'mutations': []}
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        temp = args.report.with_suffix('.json.tmp')
        temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(args.report)

    def run(label, command, *, reject=False):
        if len(command) > 1 and command[:2] == [ROOT / 'surface/vive', 'core-api']:
            command = [*command, '--core-query', args.core_query]
        result = subprocess.run([str(arg) for arg in command], cwd=ROOT, capture_output=True,
                                text=True, timeout=120)
        (out / (label + '.stdout')).write_text(result.stdout)
        (out / (label + '.stderr')).write_text(result.stderr)
        if reject:
            assert result.returncode != 0 and not result.stdout, (label, result)
        elif result.returncode:
            raise RuntimeError(f'{label}: {result.stderr[-2000:]}')
        return result

    def query(label, source, within=False):
        command = [ROOT / 'surface/vive', 'core-api', source, '--lake', lake]
        if within:
            command += ['--within']
        return json.loads(run(label, command).stdout)

    save()
    try:
        out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
        lake = shutil.which(args.lake) if args.lake else None
        if not lake:
            raise RuntimeError('Pinned Core Lake is required; no skipped query stage')
        # Preserve argv[0] for executable-name-dispatched toolchain shims.
        lake = Path(lake).absolute()
        report['git_base'] = run('git', ['git', 'rev-parse', 'HEAD']).stdout.strip()
        report['lake'] = run('lake', [lake, '--version']).stdout.strip()
        facts = json.loads((HERE / 'facts.json').read_text())
        public = query('public-client', HERE / 'client.vive')
        lexical = query('lexical-client', HERE / 'client.vive', True)
        for name, value in (('public-client', public), ('lexical-client', lexical)):
            check_facts(value, facts if name == 'public-client' else lexical_facts(facts))
            report['observations'].append({'id': name, 'procedures': len(value['procedures']),
                'formals': sum(len(p['formals']) for p in value['procedures']), 'observed': value})
        own = query('lexical-provider', HERE / 'provider.vive', True)
        assert [p['name'] for p in own['procedures']] == ['helper', 'issue', 'consume', 'try_consume', 'secret', 'secret_field']
        for nominal in own['nominals']:
            assert nominal['constructible'] is True
            assert nominal['fields'] == [{'name': 'value', 'ty': {'kind': 'word'}}]
        report['observations'].append({'id': 'lexical-provider', 'observed': own})
        cursor = query('public-cursor', CORE / 'examples/resource/cursor.vive')
        cursor_facts = json.loads((HERE.parent / 'resources/interface-facts.json').read_text())
        assert [p['name'] for p in cursor['procedures']] == list(cursor_facts['procedures'])
        for procedure in cursor['procedures']:
            rows = formals(procedure)
            assert all(row[-1] is None for row in rows)
            assert [row[:-1] for row in rows] == cursor_facts['procedures'][procedure['name']]['slots']
        assert cursor['nominals'] == [{'resource': True, 'params': [], 'name': 'Cursor',
            'hostOwned': False, 'fields': [], 'constructible': False, 'anchor': None}]
        report['observations'].append({'id': 'public-cursor', 'observed': cursor})
        for within in (False, True):
            label = 'invalid-lexical' if within else 'invalid-public'
            command = [ROOT / 'surface/vive', 'core-api', HERE / 'invalid.vive', '--lake', lake]
            if within:
                command += ['--within']
            error = json.loads(run(label, command, reject=True).stderr)
            assert error['diagnostic']['code'] == 'S_CORE_REJECTED' and "'ticket' must be vacant" in error['diagnostic']['message']
            report['rejections'].append({'id': label, 'stdout_empty': True, 'diagnostic': 'ticket must be vacant'})
        for flag in ('--entry', '--inputs'):
            value = 'client' if flag == '--entry' else '[1]'
            error = json.loads(run('invalid-option-' + flag[2:], [ROOT / 'surface/vive', 'core-api',
                HERE / 'client.vive', '--lake', lake, flag, value], reject=True).stderr)
            assert error['status'] == 'tool-error' and flag in error['message']
            report['rejections'].append({'id': 'invalid-option-' + flag[2:], 'stdout_empty': True})

        # Later holdouts are recorded separately from the original fact freeze.
        boxed = query('boxed-resource', HERE / 'holdouts/boxed.vive')
        envelope = next(n for n in boxed['nominals'] if n['name'] == 'Envelope')
        assert envelope == {'name': 'Envelope', 'params': [], 'resource': False,
                            'hostOwned': False, 'constructible': False, 'fields': [], 'anchor': None}
        refusal = json.loads(run('drop-box', [ROOT / 'surface/vive', 'core-api',
            HERE / 'holdouts/drop-box.vive', '--lake', lake], reject=True).stderr)
        assert "'Envelope' has no implicit disposer" in refusal['diagnostic']['message']
        report['holdouts'] = [{'id': 'non-resource-record-still-owns',
            'nominal': envelope, 'drop_rejected': True, 'selected_after_implementation': True}]

        changed_dir = out / 'source-edit'; changed_dir.mkdir()
        for name in ('client.vive', 'provider.vive', 'other.vive'):
            shutil.copyfile(HERE / name, changed_dir / name)
        provider = changed_dir / 'provider.vive'
        text = provider.read_text().replace('ok refused err ticket refused', 'ok refused err refused')
        text = text.replace('  eq refused 0 else retain\n  unpack ticket value',
                            '  unpack ticket value\n  eq refused 0 else retain')
        provider.write_text(text)
        changed = query('changed-provider', changed_dir / 'client.vive')
        changed_facts = copy.deepcopy(facts)
        next(p for p in changed_facts['procedures'] if p['name'] == 'try_consume')['slots'][0][4] = False
        check_facts(changed, changed_facts)
        report['holdouts'].append({'id': 'source-edit-consumes-on-error',
            'before': [True, False, True], 'after': [True, False, False],
            'checked_changed_program': True, 'selected_after_implementation': True})

        for mutation in ('wrong-order', 'lost-error-custody', 'lost-loan-source', 'exposed-private-field'):
            changed = copy.deepcopy(public)
            if mutation == 'wrong-order':
                changed['procedures'] = changed['procedures'][1:] + changed['procedures'][:1]
            elif mutation == 'lost-error-custody':
                proc = next(p for p in changed['procedures'] if p['name'] == 'try_consume')
                proc['formals'][0]['err'] = False
            elif mutation == 'lost-loan-source':
                proc = next(p for p in changed['procedures'] if p['name'] == 'secret_field')
                proc['formals'][1]['loanFrom'] = None
            else:
                changed['nominals'][0]['fields'] = [{'name': 'value', 'ty': {'kind': 'word'}}]
            try:
                check_facts(changed, facts)
            except AssertionError:
                report['mutations'].append({'id': mutation, 'detected': True})
            else:
                raise AssertionError('Oracle did not detect ' + mutation)
        report.update(status='passed', passed=True, limitations=[
            'Query-only Surface tooling; no source imports, resource values, using or generated cleanup.',
            'Core checks and projects declarations; Surface preserves data rather than inferring custody or disposal.',
            'The resource declaration flag is not a disposability proof; private records may contain resource obligations.',
            'Query results confer no host execution grant, trap/cancellation policy or immutable source snapshot.',
            'Mutations corrupt observed query data to test the independent comparison; they are not admitted runtime mutations.',
            'Core C/native execution is not exercised by this metadata query replay.'
        ])
        save()
        print('PASS: four query views, two later holdouts, four rejection controls, four detected data mutations')
        return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error)); save()
        print('FAIL:', error)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
