"""Frozen signed copyable outcomes over existing Core tag/payload word transport."""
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
    pins = [('95857cf9b', HERE / n) for n in ('source.vive', 'CASES.json', 'NEGATIVES.json', 'CONTRACT.md')]
    pins += [('aa322e766', HERE / 'inputs' / n) for n in ('source.vive', 'CASES.json')]
    pins += [('557d232630', OBSERVER), ('ea5b0d87a', STACK), ('624058c81', REFERENCE)]
    for revision, path in pins:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    helper, reuse = load('signed_guard_helpers', STACK), load('signed_c_helpers', OBSERVER)
    identity, guarded_identity, stat_identity, word = helper.identity, helper.guarded_identity, helper.stat_identity, reuse.word
    roots, modules, sdk = helper.lean_project_closure(reader=REFERENCE, core=CORE)
    native_dependencies = helper.lean_native_dependencies(modules, core=CORE)
    native_artifacts = {str(p.relative_to(ROOT)): guarded_identity(p)
                        for p in native_dependencies if '.lake' in p.relative_to(CORE).parts}
    packet = json.loads((HERE / 'CASES.json').read_text()); cases = packet['cases']
    refusals = json.loads((HERE / 'NEGATIVES.json').read_text())['cases']
    require(len(cases) == 10 and len(refusals) == 4, 'frozen packet counts changed')
    # Mechanical transport normalization only: every input/output below is a frozen literal.
    def physical_case(case):
        ok = case['expected']['status'] == 'ok'; publication = packet['failure_publication']
        return dict(id=case['id'], entry=case['entry'], flat_inputs=case['physical_inputs'], expected={form + '_root': dict(ok=ok, words=case['expected']['physical_words'] if ok else publication[form + '_words_by_width' if form == 'pointer' else 'value_root_words_by_width'][str(packet['layout'][case['result_kind']]['words'])]) for form in ('pointer', 'value')})
    physical = [physical_case(c) for c in cases]
    for layout in packet['layout'].values():
        if isinstance(layout, dict) and 'payload_types' in layout: require(layout['words'] == 1 + max(map(len, layout['payload_types'].values())) and sorted(layout['tags'].values()) == list(range(len(layout['tags']))), 'manual outcome tag/width metadata inconsistent')
    require(packet['layout']['Result[S,Code]']['tags'] == dict(Ok=0, Err=1), 'Result tag contract changed')
    entries = list(dict.fromkeys(c['entry'] for c in cases))
    plans = {e: dict(inputs=2, outputs=packet['layout'][next(c for c in cases if c['entry'] == e)['result_kind']]['words']) for e in entries}
    for plan in plans.values(): plan['output_formals'] = ['v' + str(i) for i in range(plan['outputs'])]
    inbound = json.loads((HERE / 'inputs/CASES.json').read_text()); require(len(inbound['cases']) == 4, 'input cohort count changed')
    require(inbound['input_layout']['kind'] == 'Report' and inbound['input_layout']['words'] == 3 and inbound['input_layout']['tags'] == dict(Empty=0, Item=1, Failure=2) and inbound['result_layout'] == dict(kind='S', words=1), 'input layout changed')
    input_cases = [dict(c, entry=inbound['entry']) for c in inbound['cases']]
    input_physical = [dict(id=c['id'], entry=inbound['entry'], flat_inputs=c['physical_inputs'], expected={form + '_root': dict(ok=c['expected']['status'] == 'ok', words=c['expected']['physical_words'] if c['expected']['status'] == 'ok' else inbound['failure_publication']['pointer_words' if form == 'pointer' else 'value_root_words']) for form in ('pointer', 'value')}) for c in input_cases]
    groups = [('outputs', HERE / 'source.vive', cases, physical, entries, plans, 'outcome419_', 'vive_o419'), ('inputs', HERE / 'inputs/source.vive', input_cases, input_physical, [inbound['entry']], {inbound['entry']: dict(inputs=inbound['input_layout']['words'], outputs=inbound['result_layout']['words'], output_formals=['v0'])}, 'outcome419in_', 'vive_i419')]
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in pins] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
    guarded += [p for p in native_dependencies if str(p.relative_to(ROOT)) not in native_artifacts]
    guarded += ([HERE / 'ADOPTION.json'] if (HERE / 'ADOPTION.json').is_file() else [])
    guarded += [Path(__file__), CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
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
            limits='Selected reader source-header imports and local native inputs; no artifact/source consistency attestation. SDK separately version/tool-hash bounded. No automatic builds or cache bundling.'),
        cohorts='10 original output/wrapper histories plus four separately frozen input histories; route/optimization repeats reuse frozen physical words. The admitted payload-route mutation, two refusals, one Source-only adoption and two producer-export commands are separate. No standalone outcome JSON or historical native replays.',
        limits='Existing uint64 transport only, with interpretation determined by Source domain. Pointer prototypes are authored tests; value carriers include actual generated headers. Outer native success is distinct from Source Ok/Err; Err0 is ordinary and inactive padding is physical zero. No standalone outcome/record JSON, record-bearing native outcome, application C struct, temporal-order/call-count, native theorem, timing, size or whole-agent claim.')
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
        for row in refusals:
            if 'source_path' in row: source = HERE / row['source_path']
            else:
                source = out / (row['id'] + '.vive'); source.write_text(row['source'] + '\n')
            if row['id'] == 'signed-outcome-count-mixture':
                require(row['expected_code'] == 'S_UNSUPPORTED', 'historical outcome/count forecast changed')
                result = run('adopt-source-' + row['id'], [ROOT / 'surface/vive', 'check', source])
                require(json.loads(result.stdout)['status'] == 'checked' and not result.stderr, 'outcome/count Source control not checked')
                report['controls'].append(dict(id=row['id'], classification='#422 Source-only adoption',
                    exit=result.returncode, historical_expected_code=row['expected_code'], source=identity(source), runtime=False)); save()
                continue
            for calls in ('inline', 'shared') if 'source_path' in row else ('inline',):
                destination = out / (row['id'] + '-' + calls + '.core.vive')
                if row['id'] == 'record-bearing-outcome-native-exclusion':
                    require(row['expected_code'] == 'S_ENTRY', 'historical record producer forecast changed')
                    result = run('adopt-producer-' + row['id'] + '-' + calls, [ROOT / 'surface/vive',
                        'emit-core-export', source, '--entry', row['entry'], '--calls', calls, '--output', destination])
                    require(destination.is_file() and not result.stderr, 'adopted record producer did not emit')
                    report['controls'].append(dict(id=row['id'], classification='#425 producer export only',
                        calls=calls, exit=result.returncode, historical_expected_code=row['expected_code'],
                        source=identity(source), runtime=False)); save()
                    continue
                result = run('refuse-' + row['id'] + '-' + calls, [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', row.get('entry', 'run'), '--calls', calls, '--output', destination], (2,))
                require(json.loads(result.stderr)['diagnostic']['code'] == row['expected_code'] and not destination.exists() and not result.stdout, 'static refusal cause/output changed')
                report['controls'].append(dict(id=row['id'], calls=calls, exit=result.returncode, diagnostic=row['expected_code'], source=identity(source), signed_resource_fence_exercised=False if row['id'] == 'signed-outcome-resource-mixture' else None)); save()
        canon = lambda kind: 'Bool' if kind == 'Bool' else 'signed_outcomes.' + kind
        domains = {canon(k): v for k, v in dict(S=[-9, 9], Code=[-3, 3], Negative=[-9, -2], Mode=[0, 2]).items()}
        for entry in entries:
            api = json.loads(run('api-' + entry, [ROOT / 'surface/vive', 'api', HERE / 'source.vive', '--entry', entry]).stdout)
            case = next(c for c in cases if c['entry'] == entry); kind = case['result_kind']; independent = packet['layout'][kind]
            parameters = [['value', canon('S')], ['mode', canon('Mode')]] if entry == 'named' else [['value', canon('S')], ['ok', 'Bool']]
            result = {'Result': [canon('S'), canon('Code')]} if kind.startswith('Result[') else canon(kind)
            sums = {canon('Report'): [[tag, [canon(k) for k in independent['payload_types'][tag]]] for tag, _ in sorted(independent['tags'].items(), key=lambda p: p[1])]} if kind == 'Report' else {}
            wanted = {k for _, k in parameters}
            if 'payload_types' in independent: wanted.update(canon(k) for fields in independent['payload_types'].values() for k in fields)
            else: wanted.add(canon(kind))
            require(api['module'] == 'signed_outcomes' and api['functions'] == {entry: dict(parameters=parameters, result=result)} and api.get('sums', {}) == sums and not api.get('records') and 'record_words' not in api, 'logical outcome schema/tag order/nominal contract changed')
            require({k: list(map(int, v)) for k, v in api['domains'].items()} == {k: v for k, v in domains.items() if k in wanted}, 'signed outcome domain endpoints changed')
            report['api'][entry] = api; save()
        input_api = json.loads(run('api-input-accept', [ROOT / 'surface/vive', 'api', HERE / 'inputs/source.vive', '--entry', inbound['entry']]).stdout)
        input_sum = [['Empty', []], ['Item', ['Negative']], ['Failure', ['Code', 'Bool']]]
        require(input_api['module'] == 'signed_outcome_inputs' and input_api['functions'] == {inbound['entry']: dict(parameters=[['value', 'Report']], result='S')} and input_api.get('sums') == {'Report': input_sum} and not input_api.get('records') and 'record_words' not in input_api, 'input outcome nominal/tag/payload schema changed')
        require({k: list(map(int, v)) for k, v in input_api['domains'].items()} == dict(S=[-9, 9], Negative=[-9, -2], Code=[-3, 3]), 'input outcome domains changed')
        report['input_api'] = input_api
        if (HERE / 'ADOPTION.json').is_file(): report['adoption'] = json.loads((HERE / 'ADOPTION.json').read_text())
        save()
        for cohort, source, group_cases, group_physical, group_entries, group_plans, core_prefix, c_prefix in groups:
            for calls in ('inline', 'shared'):
                directory = out / (cohort + '-' + calls); directory.mkdir()
                for entry in group_entries:
                    path = directory / (entry + '.vive')
                    run('emit-' + cohort + '-' + calls + '-' + entry, [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', entry, '--export-name', core_prefix + entry, '--calls', calls, '--output', path])
                    run('core-' + cohort + '-' + calls + '-' + entry, [tools['vive'], 'check', path])
                core = directory / 'all.vive'; core.write_text(''.join('import ' + e + '.vive\n' for e in group_entries))
                run('core-group-' + cohort + '-' + calls, [tools['vive'], 'check', core])
                for case in group_cases:
                    inputs = list(map(word, case['physical_inputs'])); expected = case['expected']
                    wanted = dict(inputs=inputs, ok=expected['status'] == 'ok', words=list(map(word, expected['physical_words'])), fault=None)
                    observed = json.loads(run('reference-' + cohort + '-' + calls + '-' + case['id'], [args.lake, 'env', 'lean', '--run', REFERENCE, directory / (case['entry'] + '.vive'), core_prefix + case['entry'], ','.join(map(str, inputs)) if inputs else '-']).stdout)
                    require(exact(observed) == exact(wanted), 'Reference differs from frozen physical words/trap')
                    report['reference'].append(dict(cohort=cohort, calls=calls, id=case['id'], observed=observed, expected=wanted)); save()
                for form in ('pointer', 'value'):
                    products = directory / form; prefix = c_prefix + ('p_' if form == 'pointer' else 'v_')
                    pairs = [p for e in group_entries for p in (core_prefix + e, prefix + e)]
                    flags = [f for e in group_entries for f in ('--value-root', prefix + e)] if form == 'value' else []
                    run('export-' + cohort + '-' + calls + '-' + form, [tools['nativeC'], 'export-many', core, products, *pairs, *flags])
                    bindings = {e: reuse.value_binding(products / (prefix + e + '.h'), prefix + e, group_plans[e]) for e in group_entries} if form == 'value' else None
                    caller = products / 'consumer.c'; caller.write_text(reuse.consumer(group_physical, group_plans, bindings=bindings).replace('vive_r411_', prefix))
                    header = products / 'pointer-contract.h'
                    if form == 'pointer': header.write_text(reuse.pointer_header(group_plans).replace('vive_r411_', prefix))
                    report['products'].append(dict(cohort=cohort, calls=calls, form=form, bindings=bindings, files={str(p.relative_to(out)): identity(p) for p in directory.rglob('*') if p.is_file()})); save()
                    for opt in ('0', '2'):
                        label = cohort + '-' + calls + '-' + form + '-O' + opt; binary = out / (label + '.bin')
                        compile_args = [cc, '-std=c11', '-O' + opt, '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-I', products]
                        if form == 'pointer': compile_args += ['-include', header]
                        run(label + '-cc', [*compile_args, *(products / (prefix + e + '.c') for e in group_entries), caller, '-o', binary])
                        result = run(label + '-consumer', [binary]); rows = [json.loads(line) for line in result.stdout.splitlines()]
                        require(len(rows) == len(group_cases), 'native consumer omitted a call')
                        for case, row in zip(group_physical, rows):
                            wanted = case['expected'][form + '_root']
                            require(exact(row) == exact(dict(id=case['id'], ok=wanted['ok'], words=list(map(word, wanted['words'])))), 'native differs from frozen physical words/status/nonpublication')
                            report[form].append(dict(cohort=cohort, calls=calls, optimization=opt, observed=row))
                        if readelf: run(label + '-dependencies', [readelf, '-d', binary])
                        report.setdefault('consumers', []).append(dict(label=label, exit=result.returncode, binary=identity(binary), caller=identity(caller))); save()
        # An admitted wrong signed payload route; keep the negative success oracle.
        text = (HERE / 'source.vive').read_text(); selector = 'if ok { return Ok(value); }'; require(text.count(selector) == 1, 'mutation selector changed')
        mutated = out / 'wrong-payload-source.vive'; mutated.write_text(text.replace(selector, 'if ok { return Ok(-value); }', 1))
        api = json.loads(run('mutation-api', [ROOT / 'surface/vive', 'api', mutated, '--entry', 'produce']).stdout)
        require(exact(api) == exact(report['api']['produce']), 'admitted mutation changed public API')
        core = out / 'wrong-payload-core.vive'; products = out / 'wrong-payload-exports'
        run('mutation-emit', [ROOT / 'surface/vive', 'emit-core-export', mutated, '--entry', 'produce', '--export-name', 'outcome419_produce', '--output', core])
        run('mutation-core', [tools['vive'], 'check', core]); run('mutation-export', [tools['nativeC'], 'export-many', core, products, 'outcome419_produce', 'vive_o419p_produce'])
        case = next(c for c in physical if c['id'] == 'result-negative-success'); selected = {'produce': plans['produce']}
        caller = products / 'consumer.c'; caller.write_text(reuse.consumer([case], selected).replace('vive_r411_', 'vive_o419p_'))
        header = products / 'pointer-contract.h'; header.write_text(reuse.pointer_header(selected).replace('vive_r411_', 'vive_o419p_')); binary = out / 'wrong-payload.bin'
        run('mutation-cc', [cc, '-std=c11', '-O2', '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-include', header, products / 'vive_o419p_produce.c', caller, '-o', binary])
        result = run('mutation-consumer', [binary], (1,)); rows = [json.loads(line) for line in result.stdout.splitlines()]
        observed = json.loads(run('mutation-reference', [args.lake, 'env', 'lean', '--run', REFERENCE, core, 'outcome419_produce', ','.join(map(str, case['flat_inputs']))]).stdout)
        wanted = list(map(word, case['expected']['pointer_root']['words']))
        require(len(rows) == 1 and rows[0]['ok'] and rows[0]['words'] != wanted and observed['ok'] and observed['words'] != wanted, 'unchanged oracle failed to expose admitted payload fault')
        report['controls'].append(dict(id='admitted-payload-sign-route', source=identity(mutated), unchanged_api=True, unchanged_oracle=case, native=rows, native_assertion_exit=result.returncode, reference=observed, binary=identity(binary), files={str(p.relative_to(out)): identity(p) for p in products.iterdir()})); save()
        for cohort, refs, natives in [('outputs', 20, 40), ('inputs', 8, 16)]:
            require(sum(r['cohort'] == cohort for r in report['reference']) == refs and all(sum(r['cohort'] == cohort for r in report[form]) == natives for form in ('pointer', 'value')), 'incomplete signed outcome cohort')
        guard(); report.update(status='passed', original_output_histories=10, output_reference=20, output_pointer=40, output_value=40, separate_input_histories=4, input_reference=8, input_pointer=16, input_value=16, separate_static_actors=4, static_refusal_commands=2, source_only_adoptions=1, producer_adoption_commands=2, admitted_payload_fault=1)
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
    print('PASS:10 original signed outcome histories plus four separate input histories, Reference/pointer/value; separate static actors and admitted payload fault')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
