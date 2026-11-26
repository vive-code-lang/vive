"""Frozen signed scalar leaves in copyable records over Core word-leaf transport."""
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
DECLARATIONS = CORE / 'tools/declarations.lean'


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


def validate_layout(api, entry, parameters, result, records, domains, frozen):
    """Expand independent schemas/paths first; bind factored physical formals last."""
    seen, leaves = set(), set()
    def expand(kind, prefix=()):
        if kind in records:
            seen.add(kind)
            return [leaf for field, child in records[kind] for leaf in expand(child, (*prefix, field))]
        require(kind == 'Bool' or kind in domains, 'unknown independent leaf type'); leaves.add(kind)
        return [(list(prefix), kind)]
    inputs, positions, start = [], [], 0
    for name, kind in parameters:
        part = expand(kind, (name,)); positions.append([name, start, len(part)]); start += len(part); inputs += part
    outputs = expand(result); width = len(frozen['result_paths'])
    require([p for p, _ in inputs] == frozen['input_paths'] and [p for p, _ in outputs] == frozen['result_paths'], 'independent field paths/order changed')
    require(api.get('records', {}) == {name: records[name] for name in seen}, 'nominal record schemas/types/closure changed')
    require({k: list(map(int, v)) for k, v in api['domains'].items()} == {k: domains[k] for k in leaves if k != 'Bool'}, 'signed/unsigned leaf domains changed')
    offsets = {}
    for name in list(seen):
        fields, position = [], 0
        for field, kind in records[name]:
            count = len(expand(kind)); fields.append([field, position, count]); position += count
        offsets[name] = fields
    require(api.get('record_words', {}) == offsets, 'factored field offset/width changed')
    plan = dict(carrier='word-leaves-v1', parameters=positions, result_words=width, input_formals=['v' + str(width + i) for i in range(len(inputs))], output_formals=['v' + str(i) for i in range(width)])
    require(api['functions'][entry] == dict(parameters=parameters, result=result, native_words=plan), 'logical signature or physical word mapping changed')
    return dict(inputs=len(frozen['input_paths']), outputs=width, output_formals=plan['output_formals'])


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
    pins = [('beab91a89', HERE / n) for n in ('source.vive', 'CASES.json', 'CONTRACT.md')]
    pins += [('4be2a7859', HERE / 'NEGATIVES.json'), *[('4be2a7859', ROOT / 'surface/tests/host-fields' / n) for n in ('candidate.vive', 'provider.vive')]]
    pins += [('557d232630', OBSERVER), ('ea5b0d87a', STACK), ('624058c81', REFERENCE)]
    for revision, path in pins:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    helper, reuse = load('signed_guard_helpers', STACK), load('signed_c_helpers', OBSERVER)
    identity, guarded_identity, stat_identity, word = helper.identity, helper.guarded_identity, helper.stat_identity, reuse.word
    inventory = out / 'inventory-reader.lean'
    imports = dict.fromkeys(n for reader in (REFERENCE, DECLARATIONS) for n in helper.lean_imports(reader.read_text()))
    inventory.write_text(''.join(f'import {name}\n' for name in imports))
    roots, modules, sdk = helper.lean_project_closure(reader=inventory, core=CORE)
    native_dependencies = helper.lean_native_dependencies(modules, core=CORE)
    native_artifacts = {str(p.relative_to(ROOT)): guarded_identity(p)
                        for p in native_dependencies if '.lake' in p.relative_to(CORE).parts}
    packet = json.loads((HERE / 'CASES.json').read_text()); cases = packet['cases']
    refusals = json.loads((HERE / 'NEGATIVES.json').read_text())['cases']
    require(len(cases) == 12 and len(packet['entry_layouts']) == 8 and len(refusals) == 4, 'frozen packet counts changed')
    # Mechanical transport normalization only: every input/output below is a frozen literal.
    def physical_case(case):
        ok = case['expected']['status'] == 'ok'; publication = packet['failure_publication']
        return dict(id=case['id'], entry=case['entry'], flat_inputs=case['physical_inputs'], expected={form + '_root': dict(ok=ok, words=case['expected']['physical_words'] if ok else publication[form + '_words_by_width' if form == 'pointer' else 'value_root_words_by_width'][str(len(packet['entry_layouts'][case['entry']]['result_paths']))]) for form in ('pointer', 'value')})
    physical = [physical_case(c) for c in cases]
    entries = list(dict.fromkeys(c['entry'] for c in cases))
    plans = {}
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in pins] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
    guarded += [p for p in native_dependencies if str(p.relative_to(ROOT)) not in native_artifacts]
    guarded += [Path(__file__), HERE / 'ADOPTION.json', DECLARATIONS, CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    identities = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}
    require(not git('status', '--porcelain', '--', *identities), 'guarded sources must be committed and clean')
    artifacts = {n: dict(path=str(v['artifact']), **guarded_identity(v['artifact'])) for n, v in modules.items()}
    tools = {n: CORE / '.lake/build/bin' / n for n in ('surfaceCompiler', 'vive', 'nativeC')}
    tools.update(cc=Path(cc), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    if readelf: tools['readelf'] = Path(readelf)
    tool_ids = {n: dict(path=str(p), **guarded_identity(p)) for n, p in tools.items()}
    report = dict(status='running', revision=head, commands=[], inputs=identities, tools=tool_ids, api={}, reference=[], pointer=[], value=[], controls=[], products=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins],
        core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes; no matching/fresh Core build attestation',
        lean_import_closure=dict(roots=roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, native_artifacts_before=native_artifacts, sdk_import_boundaries=sdk,
            limits='Reference and declaration reader source-header imports and local native inputs; no artifact/source consistency attestation. SDK separately version/tool-hash bounded. No receiver-initiated builds or cache bundling.'),
        cohorts='12 independent signed record histories; route/optimization repeats reuse frozen physical words. One nested field-route mutation, two refusals and two Source-only adoptions are separate. The resource actor adopts its earlier S_LIBRARY diagnosis without exercising the signed-resource fence. No record CLI JSON grant or historical native replays.',
        limits='Existing uint64 transport only, with interpretation determined by Source domain. Pointer prototypes are authored tests; value carriers include actual generated headers. Leaf domains retain separate signed/unsigned/Bool meaning. No standalone record JSON, application C record/padding layout, first-guard ordering, native theorem, timing, size or whole-agent claim. Actual host negative uses the normal CLI mandatory declaration-dependency refresh; receiver performs no separate builds.')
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
        run('cc-version', [cc, '--version']); report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip()
        adoption = json.loads((HERE / 'ADOPTION.json').read_text()); change = adoption['boundary_diagnostic_adoption']
        require(change['id'] == 'signed-resource-still-excluded' and change['forecast'] == 'S_UNSUPPORTED' and change['actual'] == 'S_LIBRARY', 'diagnostic adoption changed')
        report['adoption'] = adoption; save()
        for row in refusals:
            options = []; entry = 'run'
            if 'source_recipe' in row:
                recipe = row['source_recipe']; text = (ROOT / recipe['base_path']).read_text(); old, new = recipe['replace_once']
                require(text.count(old) == 1, 'host recipe selector changed'); text = text.replace(old, new, 1); entry = recipe['entry']
                options = ['--core-library', ROOT / recipe['core_library'], '--lake', args.lake]
            else: text = row['source']
            source = out / (row['id'] + '.vive'); source.write_text(text + '\n'); destination = out / (row['id'] + '.core.vive')
            if row['id'] in ('signed-sum-still-excluded', 'signed-host-still-excluded'):
                require(row['expected_code'] == 'S_UNSUPPORTED', 'historical signed profile forecast changed')
                result = run('adopt-source-' + row['id'], [ROOT / 'surface/vive', 'check', source, *options])
                require(json.loads(result.stdout)['status'] == 'checked' and not result.stderr, 'adopted Source control not checked')
                report['controls'].append(dict(id=row['id'], classification='current Source-only adoption',
                    exit=result.returncode, original_forecast=row['expected_code'], source=identity(source), runtime=False)); save()
                continue
            result = run('refuse-source-' + row['id'], [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', entry, '--output', destination, *options], (2,))
            code = 'S_LIBRARY' if row['id'] == change['id'] else row['expected_code']
            require(json.loads(result.stderr)['diagnostic']['code'] == code and not destination.exists() and not result.stdout, 'static refusal cause/output changed')
            report['controls'].append(dict(id=row['id'], exit=result.returncode, original_forecast=row['expected_code'], actual_diagnostic=code, source=identity(source), signed_resource_fence_exercised=False if row['id'] == change['id'] else None)); save()
        canon = lambda kind: 'Bool' if kind == 'Bool' else 'signed_records.' + kind
        records = {canon(name): [[field, canon(kind)] for field, kind in fields] for name, fields in packet['records'].items()}
        domains = {canon(k): v for k, v in dict(I=[-9223372036854775808, 9223372036854775807], S=[-9, 9], Negative=[-9, -2], U=[0, 18446744073709551615]).items()}
        signatures = {e: ([['value', 'Mixed']], 'Mixed') for e in ('snapshot', 'cancel')}
        signatures.update(make=([['value', 'I'], ['counter', 'U'], ['ready', 'Bool']], 'Mixed'), helper=([['value', 'Mixed'], ['amount', 'S']], 'Mixed'), nested=([['value', 'Bundle']], 'Bundle'), negative=([['value', 'Neg']], 'Neg'), raw=([['value', 'Raw']], 'Raw'), scalar=([['value', 'Mixed']], 'S'))
        for entry in entries:
            api = json.loads(run('api-' + entry, [ROOT / 'surface/vive', 'api', HERE / 'source.vive', '--entry', entry]).stdout)
            parameters, result = signatures[entry]; parameters = [[name, canon(kind)] for name, kind in parameters]
            require(api['module'] == 'signed_records' and set(api['functions']) == {entry}, 'selected module/entry changed')
            plans[entry] = validate_layout(api, entry, parameters, canon(result), records, domains, packet['entry_layouts'][entry])
            report['api'][entry] = api; save()
        for calls in ('inline', 'shared'):
            directory = out / calls; directory.mkdir()
            for entry in entries:
                path = directory / (entry + '.vive')
                run('emit-' + calls + '-' + entry, [ROOT / 'surface/vive', 'emit-core-export', HERE / 'source.vive', '--entry', entry, '--export-name', 'record418_' + entry, '--calls', calls, '--output', path])
                run('core-' + calls + '-' + entry, [tools['vive'], 'check', path])
            core = directory / 'all.vive'; core.write_text(''.join('import ' + e + '.vive\n' for e in entries))
            run('core-group-' + calls, [tools['vive'], 'check', core])
            for case in cases:
                inputs = list(map(word, case['physical_inputs'])); expected = case['expected']
                wanted = dict(inputs=inputs, ok=expected['status'] == 'ok', words=list(map(word, expected['physical_words'])), fault=None)
                observed = json.loads(run('reference-' + calls + '-' + case['id'], [args.lake, 'env', 'lean', '--run', REFERENCE, directory / (case['entry'] + '.vive'), 'record418_' + case['entry'], ','.join(map(str, inputs)) if inputs else '-']).stdout)
                require(exact(observed) == exact(wanted), 'Reference differs from frozen physical words/trap')
                report['reference'].append(dict(calls=calls, id=case['id'], observed=observed, expected=wanted)); save()
            for form in ('pointer', 'value'):
                products = directory / form; prefix = 'vive_r418' + ('p_' if form == 'pointer' else 'v_')
                pairs = [p for e in entries for p in ('record418_' + e, prefix + e)]
                flags = [f for e in entries for f in ('--value-root', prefix + e)] if form == 'value' else []
                run('export-' + calls + '-' + form, [tools['nativeC'], 'export-many', core, products, *pairs, *flags])
                bindings = {e: reuse.value_binding(products / (prefix + e + '.h'), prefix + e, plans[e]) for e in entries} if form == 'value' else None
                caller = products / 'consumer.c'; caller.write_text(reuse.consumer(physical, plans, bindings=bindings).replace('vive_r411_', prefix))
                header = products / 'pointer-contract.h'
                if form == 'pointer': header.write_text(reuse.pointer_header(plans).replace('vive_r411_', prefix))
                report['products'].append(dict(calls=calls, form=form, bindings=bindings, files={str(p.relative_to(out)): identity(p) for p in directory.rglob('*') if p.is_file()})); save()
                for opt in ('0', '2'):
                    label = calls + '-' + form + '-O' + opt; binary = out / (label + '.bin')
                    compile_args = [cc, '-std=c11', '-O' + opt, '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-I', products]
                    if form == 'pointer': compile_args += ['-include', header]
                    run(label + '-cc', [*compile_args, *(products / (prefix + e + '.c') for e in entries), caller, '-o', binary])
                    result = run(label + '-consumer', [binary]); rows = [json.loads(line) for line in result.stdout.splitlines()]
                    require(len(rows) == len(cases), 'native consumer omitted a call')
                    for case, row in zip(physical, rows):
                        wanted = case['expected'][form + '_root']
                        require(exact(row) == exact(dict(id=case['id'], ok=wanted['ok'], words=list(map(word, wanted['words'])))), 'native differs from frozen physical words/status/nonpublication')
                        report[form].append(dict(calls=calls, optimization=opt, observed=row))
                    if readelf: run(label + '-dependencies', [readelf, '-d', binary])
                    report.setdefault('consumers', []).append(dict(label=label, exit=result.returncode, binary=identity(binary), caller=identity(caller))); save()
        # Admitted wrong nested route: unchanged six-word declaration-order oracle.
        text = (HERE / 'source.vive').read_text(); selector = 'return Bundle(value.head,value.tail);'; require(text.count(selector) == 1, 'mutation selector changed')
        mutated = out / 'wrong-route-source.vive'; mutated.write_text(text.replace(selector, 'return Bundle(value.tail,value.head);', 1))
        api = json.loads(run('mutation-api', [ROOT / 'surface/vive', 'api', mutated, '--entry', 'nested']).stdout)
        require(exact(api) == exact(report['api']['nested']), 'admitted mutation changed public API')
        core = out / 'wrong-route-core.vive'; products = out / 'wrong-route-exports'
        run('mutation-emit', [ROOT / 'surface/vive', 'emit-core-export', mutated, '--entry', 'nested', '--export-name', 'record418_nested', '--output', core])
        run('mutation-core', [tools['vive'], 'check', core]); run('mutation-export', [tools['nativeC'], 'export-many', core, products, 'record418_nested', 'vive_r418p_nested'])
        case = next(c for c in physical if c['id'] == 'nested-repeated-record-order'); selected = {'nested': plans['nested']}
        caller = products / 'consumer.c'; caller.write_text(reuse.consumer([case], selected).replace('vive_r411_', 'vive_r418p_'))
        header = products / 'pointer-contract.h'; header.write_text(reuse.pointer_header(selected).replace('vive_r411_', 'vive_r418p_')); binary = out / 'wrong-route.bin'
        run('mutation-cc', [cc, '-std=c11', '-O2', '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-include', header, products / 'vive_r418p_nested.c', caller, '-o', binary])
        result = run('mutation-consumer', [binary], (1,)); rows = [json.loads(line) for line in result.stdout.splitlines()]
        observed = json.loads(run('mutation-reference', [args.lake, 'env', 'lean', '--run', REFERENCE, core, 'record418_nested', ','.join(map(str, case['flat_inputs']))]).stdout)
        wanted = list(map(word, case['expected']['pointer_root']['words']))
        require(len(rows) == 1 and rows[0]['ok'] and rows[0]['words'] != wanted and observed['ok'] and observed['words'] != wanted, 'unchanged oracle failed to expose admitted nested-route fault')
        report['controls'].append(dict(id='admitted-nested-field-route', source=identity(mutated), unchanged_api=True, unchanged_oracle=case, native=rows, native_assertion_exit=result.returncode, reference=observed, binary=identity(binary), files={str(p.relative_to(out)): identity(p) for p in products.iterdir()})); save()
        require(len(report['reference']) == 24 and len(report['pointer']) == len(report['value']) == 48, 'incomplete signed record gate')
        guard(); report.update(status='passed', original_histories=12, reference_observations=24, pointer_native=48, value_native=48, separate_source_controls=4, static_refusal_commands=2, current_source_only_adoptions=2, admitted_wrong_route=1)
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
    print('PASS:12 signed record histories, Reference/pointer/value; separate static controls and admitted nested-route fault')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
