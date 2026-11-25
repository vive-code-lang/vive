"""Frozen checked signed products over the existing uint64 Core/C transport."""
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
STACK = ROOT / 'surface/tests/resources/stack-four/check.py'
OBSERVER = ROOT / 'surface/tests/records/native/observer.py'
REFERENCE = ROOT / 'surface/tests/results/Reference.lean'


def require(value, message):
    if not value:
        raise ValueError(message)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def exact(value):
    """JSON type equality matters: Python True == 1 must not pass a wire check."""
    return json.dumps(value, sort_keys=True, separators=(',', ':'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path); parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True); parser.add_argument('--cc', default='cc')
    args = parser.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    def git(*argv): return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    cc, readelf = shutil.which(args.cc), shutil.which('readelf')
    require(cc is not None and args.lake.is_absolute(), 'require compiler and absolute pinned Lake')
    cc = str(Path(cc).absolute())
    pins = [('409377bb0', HERE / n) for n in ('source.vive', 'CASES.json', 'NEGATIVES.json', 'CONTRACT.md')]
    inherited = HERE.parent / 'NEGATIVES.json'
    pins += [('daa8bcbf7', inherited), ('9c4eb4617', HERE / 'ADOPTION.json')]
    pins += [('557d232630', OBSERVER), ('ea5b0d87a', STACK), ('624058c81', REFERENCE)]
    for revision, path in pins:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    adoption = json.loads((HERE / 'ADOPTION.json').read_text())
    original_rows = json.loads(inherited.read_text())['static_refusals']
    require(adoption['original_freeze'] == 'daa8bcbf7' and
            [row for row in original_rows if row['id'] == 'signed-multiplication-deferred'] == [adoption['original_row']],
            'signed multiplication adoption differs from the frozen scalar refusal')
    helper, reuse = load('signed_guard_helpers', STACK), load('signed_c_helpers', OBSERVER)
    identity, guarded_identity, stat_identity, word = helper.identity, helper.guarded_identity, helper.stat_identity, reuse.word
    roots, modules, sdk = helper.lean_project_closure(reader=REFERENCE, core=CORE)
    native_dependencies = helper.lean_native_dependencies(modules, core=CORE)
    native_artifacts = {str(p.relative_to(ROOT)): guarded_identity(p)
                        for p in native_dependencies if '.lake' in p.relative_to(CORE).parts}
    packet = json.loads((HERE / 'CASES.json').read_text()); cases = packet['cases']
    refusals = json.loads((HERE / 'NEGATIVES.json').read_text())['cases']
    require(len(cases) == 11 and len(refusals) == 2, 'frozen packet counts changed')
    # Mechanical transport normalization only: every input/output below is a frozen literal.
    def physical_case(case):
        ok = case['expected']['status'] == 'ok'; publication = packet['failure_publication']
        return dict(id=case['id'], entry=case['entry'], flat_inputs=case['physical_inputs'], expected={form + '_root': dict(ok=ok, words=case['expected']['physical_words'] if ok else publication['pointer_words' if form == 'pointer' else 'value_root_words']) for form in ('pointer', 'value')})
    physical = [physical_case(c) for c in cases]
    entries = list(dict.fromkeys(c['entry'] for c in cases))
    plans = {e: dict(inputs=len(next(c for c in cases if c['entry'] == e)['physical_inputs']), outputs=1, output_formals=['v0']) for e in entries}
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in pins] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
    guarded += [p for p in native_dependencies if str(p.relative_to(ROOT)) not in native_artifacts]
    guarded += [Path(__file__), CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    identities = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}
    require(not git('status', '--porcelain', '--', *identities), 'guarded sources must be committed and clean')
    artifacts = {n: dict(path=str(v['artifact']), **guarded_identity(v['artifact'])) for n, v in modules.items()}
    tools = {n: CORE / '.lake/build/bin' / n for n in ('surfaceCompiler', 'vive', 'nativeC')}
    tools.update(cc=Path(cc), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    if readelf: tools['readelf'] = Path(readelf)
    tool_ids = {n: dict(path=str(p), **guarded_identity(p)) for n, p in tools.items()}
    report = dict(status='running', revision=head, commands=[], inputs=identities, tools=tool_ids, api={}, reference=[], pointer=[], value=[], cli=[], controls=[], portable_fallback=[], products=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins],
        core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes; no matching/fresh Core build attestation',
        lean_import_closure=dict(roots=roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, native_artifacts_before=native_artifacts, sdk_import_boundaries=sdk,
            limits='Selected reader source-header imports and local native inputs; no artifact/source consistency attestation. SDK separately version/tool-hash bounded. No automatic builds or cache bundling.'),
        cohorts='11 independent product histories; route/optimization repeats reuse the frozen words. Portable mulhi fallback repeats, mutation and two Source refusals are separate. #412 packaging/unsigned evidence is inherited, not reexecuted or counted here.',
        limits='Existing uint64 transport only, with interpretation determined by Source domain. Pointer prototypes are authored tests; value carriers include actual generated headers. No C signed ABI, packaging requalification, native theorem, timing, size or whole-agent claim.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(stat_identity(ROOT / n) == v['stat'] for n, v in identities.items()), 'input stat changed')
        require(all(stat_identity(tools[n]) == v['stat'] for n, v in tool_ids.items()), 'tool stat changed')
        require(all(stat_identity(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'Lean artifact stat changed')
        require(all(stat_identity(ROOT / n) == v['stat'] for n, v in native_artifacts.items()), 'Lean native artifact stat changed')
    environment = dict(os.environ, PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
    def run(label, argv, expected=(0,)):
        guard(); argv = list(map(str, argv))
        try: result = subprocess.run(argv, cwd=CORE, env=environment, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
        report['commands'].append(dict(label=label, argv=argv, cwd=str(CORE), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(result.returncode in expected, f'{label} exited {result.returncode}: {result.stderr}'); guard(); return result
    save()
    try:
        for name in identities:
            path = out / 'captured' / name; path.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, path)
        report['adoption'] = dict(record=adoption, classification='informed fixed-HEAD Source-only adoption; component gate evidence outside this receiver, no added numerical history')
        run('cc-version', [cc, '--version']); report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip()
        for row in refusals:
            source = out / (row['id'] + '.vive'); source.write_text(row['source'] + '\n'); destination = out / (row['id'] + '.core.vive')
            result = run('refuse-source-' + row['id'], [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'run', '--output', destination], (2,))
            require(json.loads(result.stderr)['diagnostic']['code'] == row['expected_code'] and not destination.exists() and not result.stdout, 'static refusal cause/output changed')
            report['controls'].append(dict(id=row['id'], classification='separate frozen Source refusal', exit=result.returncode, expected=row, source=identity(source))); save()
        domains = dict(I=[-9223372036854775808, 9223372036854775807], Small=[-9, 9], Negative=[-9, -2])
        signatures = {e: ([['a', kind], ['b', kind]], kind) for e, kind in [('product', 'I'), ('zero_after', 'I'), ('bounded', 'Small')]}
        signatures['negative'] = ([['x', 'Negative']], 'Negative')
        for entry in entries:
            api = json.loads(run('api-' + entry, [ROOT / 'surface/vive', 'api', HERE / 'source.vive', '--entry', entry]).stdout)
            fn = api['functions'][entry]; parameters, result_type = signatures[entry]
            require(api['module'] == 'signed_product_packet' and api['profile'] == 'scalar-0' and fn == dict(parameters=parameters, result=result_type), 'logical signed scalar signature changed')
            kinds = {kind for _, kind in parameters} | {result_type}; wanted_domains = {k: v for k, v in domains.items() if k in kinds}
            require({k: list(map(int, bounds)) for k, bounds in api['domains'].items()} == wanted_domains, 'mathematical selected domain endpoints changed')
            require(set(api['functions']) == {entry} and len(fn['parameters']) == plans[entry]['inputs'] and 'surface_only' not in fn and 'native_words' not in fn, 'scalar selected contract changed')
            report['api'][entry] = api; save()
        for case in cases:
            wanted = dict(exit=0, json=dict(status='ok', value=case['expected']['semantic_value'])) if case['expected']['status'] == 'ok' else packet['failure_publication']['cli']
            result = run('cli-' + case['id'], [ROOT / 'surface/vive', 'run', HERE / 'source.vive', '--entry', case['entry'], '--inputs', json.dumps(case['semantic_inputs'])], (wanted['exit'],))
            observed = json.loads(result.stdout); require(exact(observed) == exact(wanted['json']), 'CLI differs from frozen mathematical JSON/type/status')
            report['cli'].append(dict(id=case['id'], exit=result.returncode, observed=observed, expected=wanted)); save()
        for calls in ('inline', 'shared'):
            directory = out / calls; directory.mkdir()
            for entry in entries:
                path = directory / (entry + '.vive')
                run('emit-' + calls + '-' + entry, [ROOT / 'surface/vive', 'emit-core-export', HERE / 'source.vive', '--entry', entry, '--export-name', 'product413_' + entry, '--calls', calls, '--output', path])
                run('core-' + calls + '-' + entry, [tools['vive'], 'check', path])
            core = directory / 'all.vive'; core.write_text(''.join('import ' + e + '.vive\n' for e in entries))
            run('core-group-' + calls, [tools['vive'], 'check', core])
            for case in cases:
                inputs = list(map(word, case['physical_inputs'])); expected = case['expected']
                wanted = dict(inputs=inputs, ok=expected['status'] == 'ok', words=list(map(word, expected['physical_words'])), fault=None)
                observed = json.loads(run('reference-' + calls + '-' + case['id'], [args.lake, 'env', 'lean', '--run', REFERENCE, directory / (case['entry'] + '.vive'), 'product413_' + case['entry'], ','.join(map(str, inputs)) if inputs else '-']).stdout)
                require(exact(observed) == exact(wanted), 'Reference differs from frozen physical words/trap')
                report['reference'].append(dict(calls=calls, id=case['id'], observed=observed, expected=wanted)); save()
            for form in ('pointer', 'value'):
                products = directory / form; prefix = 'vive_p413' + ('p_' if form == 'pointer' else 'v_')
                pairs = [p for e in entries for p in ('product413_' + e, prefix + e)]
                flags = [f for e in entries for f in ('--value-root', prefix + e)] if form == 'value' else []
                run('export-' + calls + '-' + form, [tools['nativeC'], 'export-many', core, products, *pairs, *flags])
                bindings = {e: reuse.value_binding(products / (prefix + e + '.h'), prefix + e, plans[e]) for e in entries} if form == 'value' else None
                caller = products / 'consumer.c'; caller.write_text(reuse.consumer(physical, plans, bindings=bindings).replace('vive_r411_', prefix))
                header = products / 'pointer-contract.h'
                if form == 'pointer': header.write_text(reuse.pointer_header(plans).replace('vive_r411_', prefix))
                report['products'].append(dict(calls=calls, form=form, bindings=bindings, files={str(p.relative_to(out)): identity(p) for p in directory.rglob('*') if p.is_file()})); save()
                for opt, portable in [('0', False), ('2', False)] + ([('2', True)] if form == 'pointer' else []):
                    label = calls + '-' + form + '-O' + opt + ('-portable' if portable else ''); binary = out / (label + '.bin')
                    compile_args = [cc, '-std=c11', '-O' + opt, '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-I', products]
                    if form == 'pointer': compile_args += ['-include', header]
                    if portable:
                        compile_args += ['-U__SIZEOF_INT128__']
                        runtime = CORE / 'runtime/vive_core.h'; branch = runtime.read_text()
                        emitted = ''.join((products / (prefix + e + '.c')).read_text() for e in entries)
                        require('#if defined(__SIZEOF_INT128__)' in branch and 'const uint64_t al = (uint32_t)a' in branch and 'vv_word_product(' in emitted and 'vive_core.h' in emitted, 'portable product branch/source linkage changed')
                        report.setdefault('portable_boundary', []).append(dict(calls=calls, compiler_flag='-U__SIZEOF_INT128__', runtime=str(runtime.relative_to(ROOT)), runtime_identity=identity(runtime), branch_condition='#if defined(__SIZEOF_INT128__)', fallback='32-bit split product', emitted_product_reference=True, limits='Compiler macro branch selection, no native architecture claim'))
                    run(label + '-cc', [*compile_args, *(products / (prefix + e + '.c') for e in entries), caller, '-o', binary])
                    result = run(label + '-consumer', [binary]); rows = [json.loads(line) for line in result.stdout.splitlines()]
                    require(len(rows) == len(cases), 'native consumer omitted a call')
                    for case, row in zip(physical, rows):
                        wanted = case['expected'][form + '_root']
                        require(exact(row) == exact(dict(id=case['id'], ok=wanted['ok'], words=list(map(word, wanted['words'])))), 'native differs from frozen physical words/status/nonpublication')
                        report['portable_fallback' if portable else form].append(dict(calls=calls, optimization=opt, observed=row))
                    if readelf: run(label + '-dependencies', [readelf, '-d', binary])
                    report.setdefault('consumers', []).append(dict(label=label, exit=result.returncode, binary=identity(binary), caller=identity(caller))); save()
        # Admitted wrong operation: reuse the original negative-times-positive oracle.
        text = (HERE / 'source.vive').read_text(); require(text.count('return a*b;') == 1, 'mutation selector changed')
        mutated = out / 'wrong-product.vive'; mutated.write_text(text.replace('return a*b;', 'return a+b;', 1))
        api = json.loads(run('mutation-api', [ROOT / 'surface/vive', 'api', mutated, '--entry', 'product']).stdout)
        require(exact(api) == exact(report['api']['product']), 'admitted mutation changed public API')
        core = out / 'wrong-product.core.vive'; products = out / 'wrong-product-exports'
        run('mutation-emit', [ROOT / 'surface/vive', 'emit-core-export', mutated, '--entry', 'product', '--export-name', 'product413_product', '--output', core])
        run('mutation-core', [tools['vive'], 'check', core]); run('mutation-export', [tools['nativeC'], 'export-many', core, products, 'product413_product', 'vive_p413p_product'])
        case = next(c for c in physical if c['id'] == 'negative-times-positive'); selected = {'product': plans['product']}
        caller = products / 'consumer.c'; caller.write_text(reuse.consumer([case], selected).replace('vive_r411_', 'vive_p413p_'))
        header = products / 'pointer-contract.h'; header.write_text(reuse.pointer_header(selected).replace('vive_r411_', 'vive_p413p_')); binary = out / 'wrong-product.bin'
        run('mutation-cc', [cc, '-std=c11', '-O2', '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-include', header, products / 'vive_p413p_product.c', caller, '-o', binary])
        result = run('mutation-consumer', [binary], (1,)); rows = [json.loads(line) for line in result.stdout.splitlines()]
        observed = json.loads(run('mutation-reference', [args.lake, 'env', 'lean', '--run', REFERENCE, core, 'product413_product', ','.join(map(str, case['flat_inputs']))]).stdout)
        wanted = list(map(word, case['expected']['pointer_root']['words']))
        require(len(rows) == 1 and rows[0]['ok'] and rows[0]['words'] != wanted and observed['ok'] and observed['words'] != wanted, 'unchanged oracle failed to expose admitted wrong product')
        report['controls'].append(dict(id='admitted-multiplication-to-addition', unchanged_api=True, unchanged_oracle=case, native=rows, native_assertion_exit=result.returncode, reference=observed, binary=identity(binary), files={str(p.relative_to(out)): identity(p) for p in products.iterdir()})); save()
        require(len(report['cli']) == 11 and len(report['reference']) == 22 and len(report['pointer']) == len(report['value']) == 44 and len(report['portable_fallback']) == 22, 'incomplete product gate')
        guard(); report.update(status='passed', original_histories=11, mathematical_cli=11, reference_observations=22, pointer_native=44, value_native=44, portable_fallback_repeated=22, separate_source_refusals=2, admitted_wrong_product=1)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        prior_pass, closing_error = report['status'] == 'passed', None
        try:
            final_inputs = {n: guarded_identity(ROOT / n) for n in identities}; final_tools = {n: guarded_identity(p) for n, p in tools.items()}; final_lean = {n: guarded_identity(v['artifact']) for n, v in modules.items()}
            report['final_inputs'] = final_inputs; report['final_tools'] = final_tools; report['lean_import_closure']['artifacts_after'] = final_lean
            final_native = {n: guarded_identity(ROOT / n) for n in native_artifacts}
            report['lean_import_closure']['native_artifacts_after'] = final_native
            require(final_native == native_artifacts, 'Lean native artifact bytes/stat changed')
            require(final_inputs == identities, 'input bytes/stat changed')
            require(all(v == {k: w for k, w in tool_ids[n].items() if k != 'path'} for n, v in final_tools.items()), 'tool bytes/stat changed')
            require(all(v == {k: w for k, w in artifacts[n].items() if k != 'path'} for n, v in final_lean.items()), 'Lean artifact bytes/stat changed')
        except BaseException as error: closing_error = error; report.update(status='failed', final_guard_error=repr(error))
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
                if elf: report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        report['retired_logical_bytes'] = sum(r['bytes'] for r in report['retired_binaries']); report['retired_allocated_bytes'] = sum(r['allocated_bytes'] for r in report['retired_binaries']); save()
        if prior_pass and closing_error is not None: raise closing_error
    print('PASS:11 signed product histories, CLI/Reference/pointer/value; separate portable fallback, refusals and admitted wrong-operation control')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
