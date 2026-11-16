#!/usr/bin/env python3
"""Observe same-path provider edits through fresh internal modules and native C."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[6]
CORE = ROOT / 'core'
sys.path.insert(0, str(ROOT))
from surface.tests.native import Provider
from surface.tests.native import Diagnostic
from surface.tests.native import load
from surface.tests.fixtures.operations import emit_unit, operation_contract
from surface.tests.operations.settlement.nested.source.ordering.check import PROFILES, ENVIRONMENT


def main():
    if not __debug__:
        raise SystemExit('qualification requires assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    work = out / 'same-path'; work.mkdir()
    lake = args.lake.absolute()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert revision == tools, 'qualify matching source and tools'
    status = ['git', 'status', '--porcelain', '--', 'core/Vive/Surface', 'surface/tools',
              'surface/tests/operations', 'surface/tests/results/Reference.lean', 'core']
    assert not subprocess.check_output(status, cwd=ROOT, text=True).strip()
    corpus = json.loads((HERE / 'provider-order.json').read_text())
    ordering = HERE.parent / 'ordering'
    report = dict(status='running', source_revision=revision, core_tools_built_from=tools,
                  working_changes=[], entry_route='modules.load(experimental_nested=True)', frontend='Lean',
                  public_admission=False, environment=ENVIRONMENT, commands=[], variants=[],
                  private_refusals=[], observations={}, limits=corpus['limits'])

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        temporary.replace(out / 'report.json')

    def run(label, argv, *, export=False):
        proc = subprocess.run(list(map(str, argv)), cwd=CORE, capture_output=True, text=True,
                              timeout=180, env={**os.environ, **ENVIRONMENT})
        norm = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
        receipt = dict(label=label, argv=[norm(str(s)) for s in argv], exit_code=proc.returncode,
                       stdout=norm(proc.stdout), stderr=norm(proc.stderr))
        if export:
            receipt.update(stdout='Generated C remains outside Git.', stdout_bytes=len(proc.stdout.encode()))
        report['commands'].append(receipt); save()
        assert proc.returncode == 0 and not proc.stderr, (label, proc.returncode, proc.stderr)
        return proc.stdout

    save()
    try:
        cc = shutil.which('clang'); assert cc, 'Clang required'
        run('clang-version', [cc, '--version'])
        base = (CORE / 'bench/resource/owned-read/protocol.vive').read_text()
        path = work / 'protocol.vive'; source = work / 'candidate.vive'; client = work / 'client.vive'
        before = None
        for case in corpus['variants']:
            name = case['id']; helper = corpus['helper']; provider = base
            if case['reordered']:
                edit = corpus['order_edit']; assert helper.count(edit['old']) == 1
                helper = helper.replace(edit['old'], edit['new'])
            if case['helper_exit'] == 'err':
                assert helper.count('  return ok') == 1
                helper = helper.replace('  return ok', '  return err')
            if case['initial_exit'] == 'err':
                start = provider.index('proc close_ready in'); end = provider.index('\nend', start)
                body = provider[start:end]; assert body.count('  return ok') == 1
                provider = provider[:start] + body.replace('  return ok', '  return err') + provider[end:]
            provider += '\n' + helper
            path.write_text(provider); source.write_text(corpus['source'])
            interface = json.loads(run(name + '-query', [ROOT / 'surface/vive', 'core-api', path,
                '--core-query', 'compiled', '--lake', lake]))
            pair = next(p for p in interface['procedures'] if p['name'] == 'fixture_pair')
            expected_order = ['slot', 'right', 'left'] if case['reordered'] else ['slot', 'left', 'right']
            assert [f['name'] for f in pair['formals']] == expected_order
            assert not set(corpus['private_callees']) & {p['name'] for p in interface['procedures']}
            library = Provider(path, interface, output_directory=work)
            if case['emission'] == 'fresh':
                checked = load(source, library, experimental_nested=True)
                emitted, mappings = emit_unit(checked,'finish')
                contract = operation_contract(checked,'finish')
                assert contract['result_fields'] == corpus['result_fields']
                assert {edge: [f['name'] for f in contract['roles'] if f[edge]]
                        for edge in ('entry', 'ok', 'err')} == corpus['contract']
                if before is None:
                    before = emitted, mappings, contract
            else:
                assert name == 'stale-unit' and before is not None
                emitted, mappings, contract = before
            report['variants'].append(dict(id=name, emission_origin='before' if name == 'stale-unit' else name,
                                           provider_formals=expected_order, contract=contract))
            (out / (name + '.map.json')).write_text(json.dumps(mappings, indent=2) + '\n')
            if name == 'before':
                for private in corpus['private_callees']:
                    source.write_text(corpus['source'].replace('fixture_pair()', private + '()'))
                    try:
                        load(source, library, experimental_nested=True)
                    except Diagnostic as error:
                        assert error.code == corpus['private_diagnostic']
                        report['private_refusals'].append(dict(callee=private, diagnostic=error.record()))
                    else:
                        raise AssertionError('private issuer became callable: ' + private)
                source.write_text(corpus['source'])
            # Test-only issuer and public scalar observer stay inside the copied provider.
            client.write_text(emitted + '\n' + (ordering / 'forward.vive.inc').read_text())
            path.write_text(provider + '\n' + (ordering / 'driver.vive.inc').read_text())
            run(name + '-check', [CORE / '.lake/build/bin/vive', 'check', path])
            reference = json.loads(run(name + '-reference', [lake, 'env', 'lean', '--run',
                ROOT / 'surface/tests/results/Reference.lean', path, 'fixture_observe', '-']))
            success = case['initial_exit'] == 'ok'
            expected = dict(ok=success, words=case['words'] if success else corpus['reference_refusal_words'])
            assert reference == dict(inputs=[], fault=None, **expected)
            report['observations'][name + '-reference'] = reference
            (work / 'generated.c').write_text(run(name + '-export', [CORE / '.lake/build/bin/nativeC',
                'export', path, 'fixture_observe', 'vive_order_observe'], export=True))
            for profile, flags in PROFILES.items():
                binary = work / (name + '-' + profile + '.bin')
                run(name + '-' + profile + '-cc', [cc, '-std=c11', *flags, '-I', CORE / 'runtime',
                    '-I', work, ordering / 'observer.c', '-o', binary])
                native = json.loads(run(name + '-' + profile, [binary]))
                assert native == dict(ok=success, words=case['words'])
                report['observations'][name + '-' + profile] = native; save()
        assert len(report['private_refusals']) == 2
        assert not subprocess.check_output(status, cwd=ROOT, text=True).strip()
        assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == revision
        report.update(status='passed', normal_reference=4, normal_native=12,
                      stale_reference=1, stale_native=3)
        save()
        print('PASS: four fresh profiles 4 Reference/12 native; stale-unit control 1/3; two private-callee refusals')
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__':
    main()
