"""Six real Source consumed-terminal-error contexts; separate informed route fault."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'


def require(value, message):
    if not value: raise ValueError(message)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def exact(value): return json.dumps(value, sort_keys=True, separators=(',', ':'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path); parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True); parser.add_argument('--cc', default='cc')
    args = parser.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], pointer=[], value=[], faults=[], controls=[], products=[], retired=[], limits='Six Source release/cleanup contexts reuse an existing conditional-terminal provider policy. No new compiler feature, physical resource family, retained-error behavior, terminal/native-free counts, allocator-refusal injection, performance or theorem claim. Informed Source error-routing fault is separate from unchanged normal oracles; earlier Core-only controls are not fresh Source observations.')
    owned = []; exit_code = 1
    def git(*args): return subprocess.check_output(['git', *map(str, args)], cwd=ROOT, text=True).strip()
    def save(): (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    try:
        head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs from revision')
        cc = shutil.which(args.cc); require(cc and args.lake.is_absolute() and args.lake.is_file(), 'require cc and absolute Lake')
        helper_path = ROOT / 'surface/tests/resources/stack-four/check.py'; native_path = ROOT / 'surface/tests/records/native/check.py'
        helper, reuse = load('owned_source_guard', helper_path), load('owned_source_consumer', native_path)
        identity, guarded, stat = helper.identity, helper.guarded_identity, helper.stat_identity
        pins = [('08c23118b', HERE / name) for name in ('source.vive', 'CASES.json', 'README.md')]
        pins += [('3bb5b8990', helper_path), ('948344a7d', native_path), ('ef5a21d84', ROOT / 'surface/tests/owned-products/terminal-errors/provider.vive')]
        for revision, path in pins:
            require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), 'frozen input differs: ' + str(path))
        packet = json.loads((HERE / 'CASES.json').read_text()); cases = packet['cases']; fault = packet['admitted_fault']
        require(len(cases) == 6 and len(packet['static_controls']) == 3 and len(packet['parameters']) == 2, 'frozen counts changed')
        require([row['id'] for row in fault['cases']] == [row['id'] for row in cases], 'fault case association changed')
        plans = {'run': dict(inputs=2, outputs=2, output_formals=['v0', 'v1'])}
        physical = [dict(id=c['id'], entry='run', flat_inputs=c['inputs'], expected={f + '_root': dict(ok=c['expected']['native_ok'], words=c['expected']['words'] if c['expected']['native_ok'] else packet['failure_publication']['pointer_words' if f == 'pointer' else 'value_root_words']) for f in ('pointer', 'value')}) for c in cases]
        reader = out / 'Reference.lean'; text = helper.REFERENCE.read_text(); selector = '("fault", toJson result.fault)'
        require(text.count(selector) == 1, 'review Reference reader change')
        reader.write_text(text.replace(selector, selector + ', ("reference_elements_held", toJson result.elementsHeld)', 1))
        roots, modules, sdk = helper.lean_project_closure()
        paths = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
        paths += [p for _, p in pins] + [HERE / 'check.py', helper.REFERENCE, CORE / 'lean-toolchain', ROOT / 'surface/vive']
        paths += [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
        require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core', *paths), 'guarded sources must be clean')
        inputs = {str(p): guarded(p) for p in sorted(set(paths))}; inputs[str(reader)] = guarded(reader)
        artifacts = {n: guarded(v['artifact']) for n, v in modules.items()}
        tools = {n: CORE / '.lake/build/bin' / n for n in ('vive', 'nativeC', 'declarations')}
        tools.update(lake=args.lake, lean=args.lake.parent / 'lean', cc=Path(cc), python=Path(sys.executable).resolve())
        before = {n: dict(path=str(p), **guarded(p)) for n, p in tools.items()}; snapshot = None
        report.update(revision=head, core_tree=git('rev-parse', 'HEAD:core'), inputs=inputs, tools_before=before, packet=packet, fault_contract=fault, freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins], build_provenance='UNKNOWN prebuilt executable association; no receiver build/repair', lean_closure=dict(roots=roots, modules={n: dict(source=str(v['source']), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_boundaries=sdk))
        def guard():
            require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
            require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core'), 'Core sources changed')
            require(all(stat(Path(n)) == v['stat'] for n, v in inputs.items()), 'input changed')
            require(all(stat(tools[n]) == v['stat'] for n, v in before.items()), 'tool changed')
            require(all(stat(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'Lean artifact changed')
            if snapshot is not None: snapshot.check_bytes()
        env = dict(os.environ, LC_ALL='C', PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
        def run(label, argv, expected=0):
            guard(); result = subprocess.run(list(map(str, argv)), cwd=CORE, env=env, text=True, capture_output=True, timeout=600)
            report['commands'].append(dict(label=label, argv=list(map(str, argv)), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
            require(result.returncode == expected, f'{label}: unexpected exit {result.returncode}'); guard()
            return result
        provider = ROOT / packet['provider']; options = ['--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]
        snapshot = helper.decode(provider, json.loads(run('provider-before', [tools['declarations'], '--snapshot', provider]).stdout))
        report['provider'] = dict(entry=snapshot.entry, revision=snapshot.revision, sources=snapshot.sources, interface=snapshot.interface)
        terminal, = [p for p in snapshot.interface['procedures'] if p['name'] == 'conditional_finish']
        require(terminal['params'] == [] and len(terminal['formals']) == 1, 'terminal must have no extra physical/result ports')
        formal = terminal['formals'][0]
        require(formal['ty'] == {'kind':'buffer','element':{'kind':'word'}} and [formal[k] for k in ('entry','ok','err')] == [True,False,False], 'actual terminal must consume sole buffer on both exits')
        require(guarded(provider)['sha256'] == packet['provider_sha256'], 'provider digest differs from frozen packet')
        report['terminal_projection'] = dict(procedure=terminal, physical_result_words=0, interpretation='actual checked declaration: sole buffer is consumed on both exits; Source singleton Err0 remains represented, not a retained owner')
        for name, _ in snapshot.sources: inputs[name] = guarded(Path(name))
        source = HERE / 'source.vive'; original = source.read_text()
        run('source-admission', [ROOT / 'surface/vive', 'check', source, *options])
        api = json.loads(run('source-api', [ROOT / 'surface/vive', 'api', source, '--entry', 'run', *options]).stdout)
        require(api['profile'] == 'scalar-0' and api['module'] == 'owned_source_terminal_errors' and api['domains'] == {'Code':[0,0], 'Wide':[0,63], 'Flow':[0,2], 'Item':[0,7]} and api['functions'] == {'run':dict(parameters=packet['parameters'], result=packet['result'])} and not any(api.get(k) for k in ('records', 'record_words', 'resources', 'sums')), 'scalar public API changed')
        report['api'] = api
        for actor in packet['static_controls']:
            text = original
            if 'old' in actor:
                require(original.count(actor['old']) == 1, 'static selector changed')
                text = original.replace(actor['old'], actor['new'], 1)
            text += actor.get('append', '')
            path = out / (actor['id'] + '.vive'); path.write_text(text)
            inputs[str(path)] = guarded(path)
            result = run('static-' + actor['id'], [ROOT / 'surface/vive', 'check', path, *options], 2)
            code = json.loads(result.stderr)['diagnostic']['code']; require(code == actor['expected_code_forecast'] and not result.stdout, 'static diagnostic differs')
            report['controls'].append(dict(id=actor['id'], code=code, source=identity(path)))
        def reference(label, core):
            observed = [json.loads(line) for line in run(label, [args.lake, 'env', 'lean', '--run', reader, core, 'owned_terminal_run', *[','.join(map(str, c['inputs'])) for c in cases]]).stdout.splitlines()]
            require(len(observed) == 6, 'Reference omitted a case'); return observed
        def native(calls, form, core, directory, informed=False):
            prefix = 'vive_owp_' if form == 'pointer' else 'vive_owv_'; symbol = prefix + 'run'
            flags = ['--value-root', symbol] if form == 'value' else []
            run(directory.name + '-export', [tools['nativeC'], 'export-many', core, directory, 'owned_terminal_run', symbol, *flags])
            bindings = {'run':reuse.value_binding(directory / (symbol + '.h'), symbol, plans['run'])} if form == 'value' else None
            consumer = reuse.consumer(physical, plans, bindings=bindings).replace('vive_r411_', prefix)
            if informed:
                require(consumer.count('return 1;') == consumer.count('return 0;') == 1, 'consumer failure aggregation selector changed')
                consumer = consumer.replace('return 1;', 'failed=1;').replace('int main(void) {', 'int main(void) { int failed=0;').replace('return 0;', 'return failed;')
            caller = directory / 'consumer.c'; caller.write_text(consumer)
            header = directory / 'pointer-contract.h'
            if form == 'pointer': header.write_text(reuse.pointer_header(plans).replace('vive_r411_', prefix))
            for path in directory.iterdir():
                if path.is_file(): inputs[str(path)] = guarded(path)
            report['products'].append(dict(calls=calls, form=form, informed_fault=informed, bindings=bindings, files={str(p.relative_to(out)):identity(p) for p in directory.iterdir() if p.is_file()}))
            observations = []
            for opt in (('2',) if informed else ('0', '2')):
                binary = out / (directory.name + '-O' + opt + '.bin'); owned.append(binary)
                run(directory.name + '-cc-O' + opt, [tools['cc'], '-std=c11', '-O' + opt, '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-I', directory, *(['-include', header] if form == 'pointer' else []), directory / (symbol + '.c'), caller, '-o', binary])
                rows = [json.loads(line) for line in run(directory.name + '-consumer-O' + opt, [binary], 1 if informed else 0).stdout.splitlines()]
                require(len(rows) == 6, 'consumer omitted a call')
                wanted = [dict(id=c['id'], ok=c['expected'][form + '_root']['ok'], words=c['expected'][form + '_root']['words']) for c in physical]
                if informed:
                    wrong = [dict(id=row['id'], ok=row['ok'], words=row['words'] if row['ok'] else packet['failure_publication']['pointer_words' if form == 'pointer' else 'value_root_words']) for row in fault['cases']]
                    require(rows == wrong and rows != wanted, 'native fault differs from frozen route forecast')
                else:
                    require(rows == wanted, 'unchanged native oracle failed')
                observations.append(dict(calls=calls, opt=opt, rows=rows, binary=identity(binary)))
            return observations
        for calls in ('inline', 'shared'):
            directory = out / calls; directory.mkdir(); core = directory / 'source.vive'
            run(calls + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'run', '--export-name', 'owned_terminal_run', '--calls', calls, *options, '--output', core])
            run(calls + '-core', [tools['vive'], 'check', core]); inputs[str(core)] = guarded(core)
            core_api = json.loads(run(calls + '-core-api', [tools['declarations'], core]).stdout)
            observed = reference(calls + '-reference', core)
            wanted = [dict(inputs=c['inputs'], ok=c['expected']['native_ok'], words=c['expected']['words'], fault=None, reference_elements_held=c['expected']['reference_elements_held']) for c in cases]
            require(exact(observed) == exact(wanted), 'Reference differs from frozen words/status/heap'); report['reference'].extend(dict(calls=calls, observed=r) for r in observed)
            for form in ('pointer', 'value'):
                report[form].extend(native(calls, form, core, directory / (calls + '-' + form)))
            require(original.count(fault['old']) == 1, 'frozen Source fault selector changed')
            mutant_source = directory / 'wrong-route-source.vive'
            mutant_source.write_text(original.replace(fault['old'], fault['new'], 1))
            inputs[str(mutant_source)] = guarded(mutant_source)
            run(calls + '-fault-source-admission', [ROOT / 'surface/vive', 'check', mutant_source, *options])
            mutant_api = json.loads(run(calls + '-fault-source-api', [ROOT / 'surface/vive', 'api', mutant_source, '--entry', 'run', *options]).stdout)
            require(mutant_api == api, 'Source fault changed public API')
            mutant = directory / 'wrong-route-core.vive'
            run(calls + '-fault-emit', [ROOT / 'surface/vive', 'emit-core-export', mutant_source, '--entry', 'run', '--export-name', 'owned_terminal_run', '--calls', calls, *options, '--output', mutant])
            inputs[str(mutant)] = guarded(mutant)
            run(calls + '-fault-admission', [tools['vive'], 'check', mutant])
            require(json.loads(run(calls + '-fault-api', [tools['declarations'], mutant]).stdout) == core_api, 'Core fault changed public API')
            actual = reference(calls + '-fault-reference', mutant)
            wrong = [dict(inputs=case['inputs'], ok=row['ok'], words=row['words'], fault=fault['reference_fault'], reference_elements_held=fault['reference_elements_held']) for case, row in zip(cases, fault['cases'])]
            require(actual == wrong and actual != wanted, 'Reference fault differs from frozen route forecast')
            report['faults'].append(dict(calls=calls, chronology=fault['classification'], reference=actual, source=identity(mutant), native=native(calls, 'pointer', mutant, directory / (calls + '-fault'), True)))
        after = helper.decode(provider, json.loads(run('provider-after', [tools['declarations'], '--snapshot', provider]).stdout))
        require(after.revision == snapshot.revision and after.sources == snapshot.sources and after.interface == snapshot.interface, 'provider changed')
        guard(); report.update(inputs_after={n:identity(Path(n)) for n in inputs}, tools_after={n:identity(p) for n,p in tools.items()}, lean_artifacts_after={n:identity(v['artifact']) for n,v in modules.items()})
        require(all(report['inputs_after'][n]['sha256'] == v['sha256'] for n,v in inputs.items()), 'input bytes changed')
        require(all(report['tools_after'][n]['sha256'] == v['sha256'] for n,v in before.items()), 'tool bytes changed')
        require(all(report['lean_artifacts_after'][n]['sha256'] == v['sha256'] for n,v in artifacts.items()), 'Lean bytes changed')
        report.update(status='passed', counts=dict(Source_contexts=len(cases), new_physical_resource_families=0, reused_Core_terminal_policy=True, acquisition_refusal_injected=False, reference=len(report['reference']), pointer=sum(len(g['rows']) for g in report['pointer']), value_root=sum(len(g['rows']) for g in report['value']), static_actors=len(report['controls']), informed_fault_reference=sum(len(g['reference']) for g in report['faults']), informed_fault_pointer=sum(len(n['rows']) for g in report['faults'] for n in g['native'])), command_exits={str(code):sum(c['exit']==code for c in report['commands']) for code in sorted({c['exit'] for c in report['commands']})}); exit_code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    finally:
        for path in owned:
            if not path.is_file(): continue
            with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
            if elf:
                row = dict(path=str(path), **identity(path)); path.unlink(); report['retired'].append(row)
        save(); (out / 'actual.exit').write_text(str(exit_code) + '\n')
    print('Six Source consumed terminal-error contexts (reused Core policy): ' + report['status']); return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
