#!/usr/bin/env python3
"""Qualify hand-Core, internal-plan or actual Surface split-result behavior."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'


def main():
    if not __debug__:
        raise SystemExit('qualification requires Python assertions; do not use -O or PYTHONOPTIMIZE')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--planned', action='store_true', help='generate the client from checked operation/literal plans; no Surface source parsing')
    parser.add_argument('--surface', action='store_true', help='compile the private Surface forwarding candidate through the normal CLI')
    parser.add_argument('--compact', action='store_true', help='use the concise independent Core control')
    parser.add_argument('--literal', action='store_true', help='use the Core reviewer direct-literal control')
    parser.add_argument('--composition', action='store_true', help='use the independent client that releases backing while retaining LateAck')
    parser.add_argument('--composition-plan', action='store_true', help='emit the bounded internal branch plan; no Surface body parsing')
    parser.add_argument('--role-plan', action='store_true', help='emit a closed selected-role plan; no Surface body parsing')
    parser.add_argument('--body-probe', action='store_true', help='compile experimental body source outside the public Surface loader')
    parser.add_argument('--body-surface', action='store_true', help='compile the continuation through the public Surface CLI')
    parser.add_argument('--composition-compact', action='store_true', help='use the shorter independently admitted Core body with explicit release')
    parser.add_argument('--body-syntax', choices=('explicit', 'continuation'), default='explicit')
    parser.add_argument('--nested-source', choices=('flat','helper','helper-refusal'), help='qualify old flat actions through the isolated nested planner')
    parser.add_argument('--nested-module', action='store_true', help='use the internal module loader gate, not the standalone probe or public CLI')
    parser.add_argument('--public-source', action='store_true', help='require normal CLI nested check, emission and context; no internal fallback')
    args = parser.parse_args()
    if args.nested_module and args.nested_source not in ('helper','helper-refusal'):
        parser.error('--nested-module requires a nested helper source')
    if args.public_source and (args.nested_source not in ('helper','helper-refusal') or args.nested_module):
        parser.error('--public-source requires a nested helper source without --nested-module')
    if args.body_syntax != 'explicit' and not args.body_probe:
        parser.error('--body-syntax requires --body-probe')
    if sum((args.planned, args.surface, args.compact, args.literal, args.composition, args.composition_plan, args.role_plan, args.body_probe, args.composition_compact, args.body_surface, bool(args.nested_source))) > 1:
        parser.error('select only one source mode')
    composition = args.composition or args.composition_plan or args.role_plan or args.body_probe or args.composition_compact or args.body_surface or args.nested_source
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.resolve()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    subprocess.run(['git', 'diff', '--exit-code', tools, '--', 'core'], cwd=ROOT,
                   check=True, capture_output=True, text=True)
    corpus = json.loads((HERE/'cases.json').read_text())
    report = dict(status='running', source_revision=revision, core_tools_built_from=tools,
        source_kind=(f'public nested compatibility: {args.nested_source}' if args.public_source else
                     f'experimental module nested compatibility: {args.nested_source}; public loader unchanged' if args.nested_module else
                     f'nested compatibility source: {args.nested_source}; public loader unchanged' if args.nested_source else
                     'generated Surface private operation body' if args.body_surface else
                     'generated Surface private operation forwarding' if args.surface else
                     'compact hand-Core branch composition; Surface body not implemented' if args.composition_compact else
                     ('experimental direct-continuation source probe; outside public Surface loader' if args.body_syntax == 'continuation'
                      else 'experimental explicit source-body probe; outside public Surface loader') if args.body_probe else
                     'generated closed selected-role plan; no Surface body admission' if args.role_plan else
                     'generated internal branch plan; no Surface body admission' if args.composition_plan else
                     'hand-Core branch composition; Surface body not implemented' if args.composition else
                     'literal hand-Core split-result control; Surface candidate not compiled' if args.literal else
                     'concise hand-Core split-result control; Surface candidate not compiled' if args.compact else
                     'generated internal literal plan; no Surface source admission' if args.planned
                     else 'hand-Core split-result control; Surface candidate not compiled'),
        working_changes=subprocess.check_output(['git', 'status', '--porcelain', '--',
            str(HERE.relative_to(ROOT)), *(['surface/compiler'] if args.planned or args.surface or args.composition_plan or args.role_plan or args.body_probe or args.body_surface or args.nested_source else []),
            *(['surface/tests/operations/composition'] if composition else []),
            *(['surface/tools'] if args.surface or args.body_surface or args.public_source else []),
            *(['surface/tests/operations/settlement/nested/source/integration'] if args.nested_source else [])],
            cwd=ROOT, text=True).splitlines(), commands=[], observations={})

    if args.nested_module:report['entry_route']='modules.load(experimental_nested=True)'
    if args.public_source:report['entry_route']='normal public CLI'
    if args.nested_source:
        assert not report['working_changes'] and revision==tools,'qualify clean matching source and tools'

    def save():
        path = out/'report.tmp'; path.write_text(json.dumps(report, indent=2)+'\n')
        os.replace(path, out/'report.json')

    def run(label, argv, expected_exit=0):
        command = list(map(str, argv))
        result = subprocess.run(command, cwd=CORE, text=True, capture_output=True, timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        norm = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
        receipt = dict(label=label, argv=[norm(s) for s in command], exit_code=result.returncode,
                       stdout=norm(result.stdout), stderr=norm(result.stderr))
        if label.endswith('-export'):
            receipt['stdout_bytes'] = len(result.stdout.encode())
            receipt['stdout'] = 'Generated C remains outside Git.'
        report['commands'].append(receipt); save()
        assert result.returncode == expected_exit and (expected_exit != 0 or not result.stderr), (label, result.returncode, result.stderr)
        return result.stdout

    save()
    try:
        original = (CORE/'bench/resource/owned-read/protocol.vive').read_text()
        fixtures = HERE.parent/'composition' if composition else HERE
        client_path = 'direct-literal.vive' if args.literal else 'compact.vive' if args.compact or args.composition_compact else 'direct.vive'
        forward_path = 'compact-forward.vive.inc' if args.composition_compact else 'forward.vive.inc'
        client = (fixtures/client_path).read_text()+'\n'+(fixtures/forward_path).read_text()
        if args.planned or args.composition_plan or args.role_plan:
            sys.path.insert(0, str(ROOT/'surface'))
            from compiler.core_calls import CoreLibrary
            from compiler.operation_calls import project
            from compiler.operation_literals import specialize, emit_private
            provider_path = CORE/'bench/resource/owned-read/protocol.vive'
            interface = json.loads(run('provider-query', [ROOT/'surface/vive', 'core-api', provider_path,
                '--core-query', 'compiled', '--lake', lake]))
            plan = specialize(project(CoreLibrary(provider_path, interface), 'target_first'), {'value': 0})
            if args.composition_plan or args.role_plan:
                from compiler.operation_branches import derive, emit_private as emit_branch
                contract = json.loads((fixtures/'plan-cases.json').read_text())['positive']
                assert contract['operation'] == 'target_first' and contract['literals'] == {'value':0}
                if args.role_plan:
                    from compiler.operation_roles import replace_role
                    selected = json.loads((fixtures/'role-cases.json').read_text())['positive']
                    branches = replace_role(plan, selected)
                else:
                    branches = derive(plan, contract['arms'])
                emitted = emit_branch(branches, 'finish')
            else:
                emitted = emit_private(plan, 'finish')
            client = 'import protocol.vive\n\n'+emitted+'\n'+(fixtures/'forward.vive.inc').read_text()
        driver = (fixtures/'driver.vive.inc').read_text()
        compilers = {name: shutil.which(name) for name in ('clang', 'gcc')}
        assert all(compilers.values()), 'Clang and GCC are required'
        for name, cc in compilers.items(): run(name+'-version', [cc, '--version'])
        profiles = {'clang_O0': ('clang', ['-O0']), 'clang_O2': ('clang', ['-O2']),
            'gcc_O2': ('gcc', ['-O2']), 'sanitized': ('clang', ['-O1', '-g',
            '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'])}

        def without_generation_check(procedure):
            start = original.index(procedure)
            end = original.index('\nend', start)
            body = original[start:end]
            check = '  call matches p n else wrong\n'
            assert body.count(check) == 1
            return original[:start]+body.replace(check, '')+original[end:]

        if args.literal or args.composition or args.body_probe or args.composition_compact or args.body_surface or args.nested_source:
            value = '  call target_first slot both notice 0 data late ?'
            assert client.count(value) == 1
            wrong_value = client.replace(value, value.replace('notice 0', 'notice 1'))
        else:
            initializers = re.findall(r'^  set \w+ 0$', client, re.MULTILINE)
            assert len(initializers) == 1
            wrong_value = client.replace(initializers[0], initializers[0][:-1]+'1')
        controls = {'baseline': (original, client),
            'wrong-local-value': (original, wrong_value),
            'accept-stale-target': (without_generation_check('private proc take_target<P>'), client),
            'accept-stale-ack': (without_generation_check('proc late_ack in'), client)}
        for label, (provider, implementation) in controls.items():
            directory = out/label; directory.mkdir()
            path = directory/'protocol.vive'
            if args.nested_source:
                sys.path.insert(0, str(ROOT))
                from surface.compiler.core_calls import CoreLibrary
                from surface.compiler.operation_source import probe
                source_dir=HERE.parent/'settlement/nested/source/integration'
                sources=json.loads((source_dir/'cases.json').read_text())
                candidate=(fixtures/'continuation-candidate.vive').read_text() if args.nested_source=='flat' else (source_dir/sources['source']).read_text()
                if args.nested_source!='flat':
                    helper=sources['helper']
                    if args.nested_source=='helper-refusal':
                        assert helper.count('  return ok')==1
                        helper=helper.replace('  return ok','  return err')
                    provider+='\n'+helper
                if label=='wrong-local-value':
                    assert candidate.count('value:0')==1
                    candidate=candidate.replace('value:0','value:1')
                path.write_text(provider)
                (directory/'client.nested.vive').write_text(candidate)
                interface=json.loads(run(label+'-nested-query',[ROOT/'surface/vive','core-api',path,
                    '--core-query','compiled','--lake',lake]))
                library=CoreLibrary(path,interface,directory)
                if args.public_source:
                    authored=directory/'client.nested.vive';emitted=directory/'emitted.vive';mapping=directory/'client.map.json'
                    checked=json.loads(run(label+'-surface-check',[ROOT/'surface/vive','check',authored,
                        '--core-library',path,'--core-query','compiled','--lake',lake]))
                    assert checked['private_unit_profile']=='private-nested-operation-continuation'
                    assert checked['core_admission']=='not-run'
                    run(label+'-surface-emit',[ROOT/'surface/vive','emit-core-unit',authored,'--entry','finish',
                        '--core-library',path,'--core-query','compiled','--lake',lake,'--output',emitted,'--map',mapping])
                    implementation=emitted.read_text();mappings=json.loads(mapping.read_text())['mappings']
                    context=json.loads(run(label+'-surface-context',[sys.executable,ROOT/'surface/tools/context.py',authored,
                        '--entry','finish','--format','structured','--core-library',path,'--lake',lake]))
                    contract=context['functions']['finish']
                    assert contract['admission']=='private-nested-operation-continuation' and not contract.get('experimental',False)
                    assert context['boundaries']['core_admission']=='not-run'
                elif args.nested_module:
                    from surface.compiler.modules import load
                    from surface.compiler.operation_units import emit_unit
                    checked=load(directory/'client.nested.vive',library,experimental_nested=True)
                    implementation,mappings=emit_unit(checked,'finish')
                    contract=checked.operation_contract('finish')
                else:
                    body=probe(candidate,library,source_name='client.nested.vive',result_mode='scoped-row')
                    implementation,mappings=body.emit();contract=body.contract()
                report.setdefault('source_maps',{})[label]=mappings
                report.setdefault('derived_contracts',{})[label]=contract
                implementation+='\n'+(fixtures/'forward.vive.inc').read_text()
            if args.body_probe:
                sys.path.insert(0, str(ROOT/'surface'))
                from compiler.core_calls import CoreLibrary
                from compiler.operation_bodies import probe
                path.write_text(provider)
                interface = json.loads(run(label+'-body-query', [ROOT/'surface/vive', 'core-api', path,
                    '--core-query', 'compiled', '--lake', lake]))
                candidate = (fixtures/('continuation-candidate.vive' if args.body_syntax == 'continuation' else 'body-candidate.vive')).read_text()
                assert candidate.count('value:0') == 1
                if label == 'wrong-local-value': candidate = candidate.replace('value:0', 'value:1')
                (directory/'client.body.vive').write_text(candidate)
                library = CoreLibrary(path, interface, directory)
                if label == 'baseline':
                    from compiler.frontend import Diagnostic
                    sources = json.loads((fixtures/('continuation-source.json' if args.body_syntax == 'continuation' else 'body-source.json')).read_text())
                    rows = report['body_sources'] = {'positive': [], 'negative': []}
                    for case in sources['positive']:
                        source_name = case['id']+'.body.vive'
                        (directory/source_name).write_text(case['source'])
                        parsed = probe(case['source'], library, source_name=source_name, syntax=args.body_syntax)
                        emitted, mapped = parsed.emit()
                        unit_path = directory/(case['id']+'.core.vive'); unit_path.write_text(emitted)
                        run('body-source-'+case['id'], [CORE/'.lake/build/bin/vive', 'check', unit_path])
                        rows['positive'].append(dict(id=case['id'], contract=parsed.contract(), source_map=mapped))
                    for case in sources['negative']:
                        assert candidate.count(case['old']) == 1
                        source_name = case['id']+'.body.vive'
                        source = candidate.replace(case['old'], case['new'])
                        (directory/source_name).write_text(source)
                        try:
                            probe(source, library, source_name=source_name, syntax=args.body_syntax)
                        except Diagnostic as error:
                            assert (error.code, error.token.line) == (case['code'], case['line'])
                            rows['negative'].append(dict(id=case['id'], diagnostic=error.record()))
                        else:
                            raise AssertionError('source refusal admitted: '+case['id'])
                    run('body-public-cli', [ROOT/'surface/vive', 'check', directory/'client.body.vive'], expected_exit=2)
                    diagnostic = json.loads(report['commands'][-1]['stderr'])['diagnostic']['code']
                    assert diagnostic == ('S_LIBRARY' if args.body_syntax == 'continuation' else 'S_BODY_SCOPE')
                    report['body_public_cli_diagnostic'] = diagnostic
                body = probe(candidate, library, source_name='client.body.vive', syntax=args.body_syntax)
                implementation, mappings = body.emit()
                report.setdefault('source_maps', {})[label] = mappings
                report.setdefault('derived_contracts', {})[label] = body.contract()
                implementation += '\n'+(fixtures/'forward.vive.inc').read_text()
            if args.surface or args.body_surface:
                path.write_text(provider)
                candidate = (fixtures/('continuation-candidate.vive' if args.body_surface else 'forwarding-candidate.vive')).read_text()
                assert candidate.count('value:0') == 1
                if label == 'wrong-local-value': candidate = candidate.replace('value:0', 'value:1')
                source = directory/'client.surface.vive'; source.write_text(candidate)
                run(label+'-surface', [ROOT/'surface/vive', 'emit-core-unit', source, '--entry', 'finish',
                    '--core-library', path, '--core-query', 'compiled', '--lake', lake,
                    '--output', directory/'client.vive', *(['--map', directory/'source-map.json'] if args.body_surface else [])])
                if args.body_surface:
                    context = json.loads(run(label+'-surface-context', [sys.executable, ROOT/'surface/tools/context.py',
                        source, '--entry', 'finish', '--core-library', path, '--lake', lake]))
                    report.setdefault('derived_contracts', {})[label] = context['functions']['finish']
                    report.setdefault('source_maps', {})[label] = json.loads((directory/'source-map.json').read_text())['mappings']
                implementation = (directory/'client.vive').read_text()+'\n'+(fixtures/'forward.vive.inc').read_text()
            path.write_text(provider+'\n'+driver)
            (directory/'client.vive').write_text(implementation)
            run(label+'-check', [CORE/'.lake/build/bin/vive', 'check', path])
            inputs = [','.join(map(str, case['inputs'])) for case in corpus['cases']]
            raw = run(label+'-reference', [lake, 'env', 'lean', '--run',
                ROOT/'surface/tests/results/Reference.lean', path, 'fixture_observe', *inputs])
            reference = [json.loads(line) for line in raw.splitlines()]
            assert len(reference) == len(corpus['cases'])
            disagreement = []
            for case, observed in zip(corpus['cases'], reference):
                assert observed['ok'] and observed['fault'] is None and observed['inputs'] == case['inputs']
                if observed['words'] != case['words']: disagreement.append(case['id'])
            assert disagreement == ([] if label == 'baseline' else corpus['mutants'][label])
            report['observations'][label+'-reference'] = reference
            (directory/'generated.c').write_text(run(label+'-export', [CORE/'.lake/build/bin/nativeC',
                'export', path, 'fixture_observe', 'vive_split_observe']))
            for profile in (profiles if label == 'baseline' else ('clang_O2',)):
                compiler, flags = profiles[profile]
                binary = directory/(profile+'.bin')
                run(label+'-'+profile+'-cc', [compilers[compiler], '-std=c11', *flags,
                    '-I', CORE/'runtime', '-I', directory, HERE/'observer.c', '-o', binary])
                rows, disagreement = [], []
                for denied in ((0, 1) if label == 'baseline' else (0,)):
                    for case in corpus['cases']:
                        observed = json.loads(run(label+'-'+profile+'-'+case['id']+'-'+str(denied),
                            [binary, *case['inputs'], denied]))
                        expected = corpus['allocation_denied'] if denied else dict(
                            ok=True, words=case['words'], **corpus['allocation_allowed'])
                        if label == 'baseline': assert observed == expected, (case, denied, observed, expected)
                        else:
                            assert observed['ok'] and {k:v for k,v in observed.items() if k != 'words'} == {
                                k:v for k,v in expected.items() if k != 'words'}
                            if observed['words'] != case['words']: disagreement.append(case['id'])
                        rows.append(dict(case=case['id'], denied=denied, observed=observed))
                if label != 'baseline': assert disagreement == corpus['mutants'][label]
                report['observations'][label+'-'+profile] = rows; save()
        if args.nested_source:
            assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()==revision
            assert not subprocess.check_output(['git','status','--porcelain','--','surface/compiler',
                'surface/tests/operations/split','surface/tests/operations/composition',
                'surface/tests/operations/settlement/nested/source/integration','core'],cwd=ROOT,text=True).strip()
        report.update(status='passed', reference_observations=6, native_observations=48,
            admitted_policy_mutants=list(corpus['mutants']), mutant_reference_observations=18,
            mutant_native_observations=18,
            limits=('Bounded private Surface operation unit; no real I/O, quiescence proof or timing claim.' if args.surface or args.body_surface
                    else 'No Surface source admission, real I/O, quiescence proof or timing claim.'))
        save(); print('PASS: '+report['source_kind']+'; 6 Reference/48 native, three admitted policy mutants (18/18)')
    except Exception as error:
        report.update(status='failed', error=repr(error)); save()
        raise


if __name__ == '__main__':
    main()
