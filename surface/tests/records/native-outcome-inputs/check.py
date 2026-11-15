"""Twelve frozen native compound-input histories; separate static actors/snapshot fault."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
STACK = ROOT / 'surface/tests/resources/stack-four/check.py'
RECORD = ROOT / 'surface/tests/records/native/check.py'


def require(value, message):
    if not value:
        raise ValueError(message)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def exact(value): return json.dumps(value, sort_keys=True, separators=(',', ':'))


def pointer_prototype(path, symbol, plan):
    match = re.search(r'\bbool\s+' + re.escape(symbol) + r'\s*\(([^)]*)\)\s*\{', path.read_text())
    require(match is not None, 'actual generated pointer definition missing')
    args = [arg.strip() for arg in match[1].split(',')]
    require(len(args) == plan['inputs'] + plan['outputs'] and all(re.fullmatch(r'uint64_t\s+\w+', arg) for arg in args[:plan['inputs']]) and all(re.fullmatch(r'uint64_t\s*\*\s*\w+', arg) for arg in args[plan['inputs']:]), 'actual pointer word/pointer arity changed')
    return match[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path); parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True); parser.add_argument('--cc', default='cc')
    parser.add_argument('--compat-evidence', type=Path, default=Path('/tmp/vive-native-compound-input-dev-426'))
    args = parser.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    def git(*argv): return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    cc = shutil.which(args.cc); require(cc is not None and args.lake.is_absolute(), 'require compiler and absolute pinned Lake')
    pins = [('84caea52e', HERE / n) for n in ('source.vive', 'CASES.json', 'CONTRACT.md', 'PLAN.json')]
    pins += [('948344a7d', RECORD), ('3bb5b8990', STACK)]
    for revision, path in pins:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    helper, reuse = load('compound_guard_helpers', STACK), load('compound_value_helpers', RECORD)
    identity, guarded_identity, stat_identity, word = helper.identity, helper.guarded_identity, helper.stat_identity, reuse.word
    # Reviewed scaling merge adds Check.WindowSeparation. The original 161-module
    # qualification remains pinned at 528ba8c2d and in its retained raw receipt.
    roots, modules, sdk = helper.lean_project_closure(); require(len(modules) == 162, 'review actual project import closure change')
    packet = json.loads((HERE / 'CASES.json').read_text()); proposal = json.loads((HERE / 'PLAN.json').read_text()); cases = packet['cases']; entries = list(packet['entry_layouts'])
    require(len(cases) == 12 and len(entries) == 5 and len(proposal['static_controls']) == 3, 'frozen cohort changed')
    plans = {e: dict(inputs=row['input_words'], outputs=row['result_words'], output_formals=proposal['root_formals'][e]['outputs']) for e, row in packet['entry_layouts'].items()}
    physical = [dict(id=c['id'], entry=c['entry'], flat_inputs=c['physical_inputs'], expected={form + '_root': dict(ok=c['expected']['status'] == 'ok', words=c['expected']['physical_words'] if c['expected']['status'] == 'ok' else packet['failure_publication']['pointer_words_by_width' if form == 'pointer' else 'value_root_words_by_width'][str(plans[c['entry']]['outputs'])]) for form in ('pointer', 'value')}) for c in cases]
    for width in (1, 4, 6): require(packet['failure_publication']['pointer_words_by_width'][str(width)] == [987654321 + i for i in range(width)] and packet['failure_publication']['value_root_words_by_width'][str(width)] == [0] * width, 'frozen sentinel/zero publication changed')
    for entry, plan in plans.items(): require(plan['inputs'] in (4, 6, 8) and plan['outputs'] in (1, 4, 6) and plan['output_formals'] == ['v' + str(i) for i in range(plan['outputs'])] and proposal['root_formals'][entry]['inputs'] == ['v' + str(plan['outputs'] + i) for i in range(plan['inputs'])], 'independent word widths/formals changed')
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in pins] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
    guarded += [Path(__file__), helper.REFERENCE, CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    inputs = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}; require(not git('status', '--porcelain', '--', *inputs), 'guarded inputs must be committed and clean')
    artifacts = {n: dict(path=str(v['artifact']), **guarded_identity(v['artifact'])) for n, v in modules.items()}
    tools = {n: CORE / '.lake/build/bin' / n for n in ('vive', 'nativeC')}; tools.update(cc=Path(cc).absolute(), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    tool_ids = {n: dict(path=str(p), **guarded_identity(p)) for n, p in tools.items()}
    evidence = args.compat_evidence.resolve(); require(all((evidence / n).is_file() for n in ('before/report.json', 'after/report.json', 'baseline-admission.json', 'candidate-admission-first.json', 'control-products.py')), 'complete owner compatibility captures required; never rerun implicitly')
    evidence_ids = {p.relative_to(evidence).as_posix(): guarded_identity(p) for p in evidence.rglob('*') if p.is_file() and p.suffix in ('.json', '.vive', '.py', '.log', '.exit')}
    report = dict(status='running', revision=head, commands=[], inputs=inputs, tools=tool_ids, api={}, reference=[], pointer=[], value=[], controls=[], products=[], retired_binaries=[], compatibility=dict(classification='Separate owner-captured before/after historical API/Core controls; not new runtime histories or target commands by this receiver', files=evidence_ids),
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins], core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes; no matching/fresh Core build attestation or automatic build',
        lean_import_closure=dict(roots=roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_import_boundaries=sdk, limits='Actual project source-header closure only; no source/artifact consistency attestation. SDK separate tool/version boundary; no compiled cache bundled.'),
        cohorts='12 original input histories,24Reference/48pointer/48generated-value observations;3separate static actors(4commands) and1admitted unchanged-oracle snapshot fault.',
        limits='Existing flattened uint64 word ABI for pure public scalar/record/record-outcome entries. No standalone compound JSON grant, application C record struct, new runtime, count/owner/provider/host/view authority, temporal order/call count, native theorem, timing/size or whole-agent claim. Source Err0 and inactive padding retain outer success distinction.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(stat_identity(ROOT / n) == v['stat'] for n, v in inputs.items()), 'input stat changed')
        require(all(stat_identity(tools[n]) == v['stat'] for n, v in tool_ids.items()), 'tool stat changed')
        require(all(stat_identity(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'compiled import stat changed')
        require(all(stat_identity(evidence / n) == v['stat'] for n, v in evidence_ids.items()), 'compatibility evidence stat changed')
    environment = dict(os.environ, LC_ALL='C', PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
    def run(label, argv, expected=(0,)):
        guard(); argv = list(map(str, argv))
        try: result = subprocess.run(argv, cwd=CORE, env=environment, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
        report['commands'].append(dict(label=label, argv=argv, cwd=str(CORE), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(result.returncode in expected, f'{label} exited{result.returncode}: {result.stderr}'); guard(); return result
    def recipe(row, name):
        text = (HERE / row['base']).read_text()
        for old, new in row.get('replace_once', []): require(text.count(old) == 1, 'recipe selector changed'); text = text.replace(old, new, 1)
        text += row.get('append', ''); path = out / name; path.write_text(text); return path
    def emit(source, entry, calls, path):
        run(calls + '-' + path.stem + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', entry, '--export-name', 'compound426_' + entry, '--calls', calls, '--output', path]); run(calls + '-' + path.stem + '-core', [tools['vive'], 'check', path])
    save()
    try:
        for name in inputs:
            path = out / 'captured' / name; path.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, path)
        for name in evidence_ids:
            path = out / 'compatibility-evidence' / name; path.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(evidence / name, path)
        before, after = [json.loads((evidence / name / 'report.json').read_text()) for name in ('before', 'after')]
        require(len(before['controls']) == len(after['controls']) == 7, 'owner compatibility control count changed')
        for a, b in zip(before['controls'], after['controls']):
            require((a['source'], a['entry']) == (b['source'], b['entry']) and a['api']['exit'] == b['api']['exit'] == 0 and a['api']['stdout'] == b['api']['stdout'], 'old selected API bytes changed')
            require(len(a['products']) == len(b['products']) == 2 and all(x['mode'] == y['mode'] and x['exit'] == y['exit'] == 0 and x['core'] == y['core'] for x, y in zip(a['products'], b['products'])), 'old inline/shared Core bytes changed')
        report['compatibility']['old_selected_APIs_equal'] = 7; report['compatibility']['old_Core_products_equal'] = 14
        admission = json.loads((evidence / 'candidate-admission-first.json').read_text()); require(len(admission) == 20 and all(row['exit'] == 0 for row in admission), 'saved owner20Source/Core admission commands differ'); report['compatibility']['separate_owner_admission_commands'] = 20
        run('cc-version', [tools['cc'], '--version']); report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip()
        for row in proposal['static_controls']:
            if 'source_recipe' in row:
                source = recipe(row['source_recipe'], row['id'] + '.vive'); result = run('refuse-' + row['id'], [ROOT / 'surface/vive', 'check', source], (2,)); modes = [None]
            else: source = HERE / row['source']; modes = ['inline', 'shared']
            for calls in modes:
                destination = out / (row['id'] + '-' + str(calls) + '.refused')
                if calls is not None: result = run('refuse-' + row['id'] + '-' + calls, [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', row['entry'], '--calls', calls, '--output', destination], (2,))
                code = json.loads(result.stderr)['diagnostic']['code']; require(code == row['expected_code_forecast'] and not result.stdout and not destination.exists(), 'static refusal/publication differs from frozen forecast')
                report['controls'].append(dict(id=row['id'], calls=calls, exit=result.returncode, diagnostic=code, source=identity(source))); save()
        def canon(kind):
            if kind == 'Result[Payload,Code]': return {'Result': ['native_compound_inputs.Payload', 'native_compound_inputs.Code']}
            return kind if kind == 'Bool' else 'native_compound_inputs.' + kind
        for entry, independent in packet['entry_layouts'].items():
            api = json.loads(run('api-' + entry, [ROOT / 'surface/vive', 'api', HERE / 'source.vive', '--entry', entry]).stdout); width = independent['result_words']
            parameters = [[name, canon(kind)] for name, kind in independent['parameters']]; result = canon(independent['result_kind'])
            layout = dict(carrier='word-leaves-v1', parameters=independent['parameter_words'], result_words=width, input_formals=proposal['root_formals'][entry]['inputs'], output_formals=proposal['root_formals'][entry]['outputs'])
            records = {canon('Payload'): [[name, canon(kind)] for name, kind in packet['records']['Payload']]}; offsets = {canon('Payload'): packet['relative_record_words']['Payload']}
            has_report = independent['result_kind'] == 'Report' or any(kind == 'Report' for _, kind in independent['parameters'])
            sums = {canon('Report'): [[tag, [canon(kind) for kind in fields]] for tag, fields in packet['layout']['Report']['logical_payloads'].items()]} if has_report else {}
            domains = {canon(kind): list(map(int, endpoints)) for kind, endpoints in packet['domains'].items() if kind != 'Bool' and (kind != 'S' or entry == 'combine')}
            require(api['module'] == 'native_compound_inputs' and api['profile'] == 'scalar-0' and api['functions'] == {entry: dict(parameters=parameters, result=result, native_words=layout)} and api.get('records') == records and api.get('record_words') == offsets and api.get('sums', {}) == sums and {kind: list(map(int, endpoints)) for kind, endpoints in api['domains'].items()} == domains, 'selected canonical Result/sum/record/domain closure or manual parameter widths/offsets/root formals changed')
            report['api'][entry] = api; save()
        for calls in ('inline', 'shared'):
            directory = out / calls; directory.mkdir()
            for entry in entries: emit(HERE / 'source.vive', entry, calls, directory / (entry + '.vive'))
            core = directory / 'all.vive'; core.write_text(''.join('import ' + entry + '.vive\n' for entry in entries)); run(calls + '-core-group', [tools['vive'], 'check', core])
            for case in cases:
                wanted = dict(inputs=list(map(word, case['physical_inputs'])), ok=case['expected']['status'] == 'ok', words=list(map(word, case['expected']['physical_words'])), fault=None)
                observed = json.loads(run('reference-' + calls + '-' + case['id'], [args.lake, 'env', 'lean', '--run', helper.REFERENCE, directory / (case['entry'] + '.vive'), 'compound426_' + case['entry'], ','.join(map(str, wanted['inputs']))]).stdout)
                require(exact(observed) == exact(wanted), 'Reference differs from literal oracle'); report['reference'].append(dict(calls=calls, id=case['id'], observed=observed)); save()
            for form in ('pointer', 'value'):
                products = directory / form; prefix = 'vive_c426' + ('p_' if form == 'pointer' else 'v_'); pairs = [p for e in entries for p in ('compound426_' + e, prefix + e)]
                flags = [p for e in entries for p in ('--value-root', prefix + e)] if form == 'value' else []
                run('export-' + calls + '-' + form, [tools['nativeC'], 'export-many', core, products, *pairs, *flags])
                bindings = {e: reuse.value_binding(products / (prefix + e + '.h'), prefix + e, plans[e]) for e in entries} if form == 'value' else None
                prototypes = {e: pointer_prototype(products / (prefix + e + '.c'), prefix + e, plans[e]) for e in entries} if form == 'pointer' else None
                caller = products / 'consumer.c'; caller.write_text(reuse.consumer(physical, plans, bindings=bindings).replace('vive_r411_', prefix))
                header = products / 'pointer-contract.h'
                if form == 'pointer': header.write_text(reuse.pointer_header(plans).replace('vive_r411_', prefix))
                report['products'].append(dict(calls=calls, form=form, bindings=bindings, actual_pointer_definitions=prototypes, files={str(p.relative_to(out)): identity(p) for p in directory.rglob('*') if p.is_file()})); save()
                for opt in ('0', '2'):
                    label = calls + '-' + form + '-O' + opt; binary = out / (label + '.bin')
                    run(label + '-cc', [tools['cc'], '-std=c11', '-O' + opt, '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-I', products, *(['-include', header] if form == 'pointer' else []), *(products / (prefix + e + '.c') for e in entries), caller, '-o', binary])
                    rows = [json.loads(line) for line in run(label + '-consumer', [binary]).stdout.splitlines()]; require(len(rows) == 12, 'consumer omitted a call')
                    for case, row in zip(physical, rows):
                        wanted = case['expected'][form + '_root']; require(exact(row) == exact(dict(id=case['id'], ok=wanted['ok'], words=list(map(word, wanted['words'])))), 'native differs from literal words/outer status/full nonpublication')
                        report[form].append(dict(calls=calls, optimization=opt, observed=row))
                    report.setdefault('consumers', []).append(dict(label=label, binary=identity(binary), caller=identity(caller))); save()
        fault = proposal['admitted_fault_plan']; mutated = recipe(fault['source_recipe'], 'wrong-snapshot-source.vive'); entry = fault['entry']
        api = json.loads(run('fault-api', [ROOT / 'surface/vive', 'api', mutated, '--entry', entry]).stdout); require(exact(api) == exact(report['api'][entry]), 'admitted fault changed API')
        core = out / 'wrong-snapshot-core.vive'; emit(mutated, entry, 'inline', core); products = out / 'wrong-snapshot-exports'; prefix = 'vive_c426p_'
        run('fault-export', [tools['nativeC'], 'export-many', core, products, 'compound426_' + entry, prefix + entry])
        case = next(c for c in physical if c['id'] == fault['reuse_case']); selected = {entry: plans[entry]}; require(exact(case['expected']['pointer_root']['words']) == exact(fault['unchanged_expected_words']), 'fault oracle changed')
        pointer_prototype(products / (prefix + entry + '.c'), prefix + entry, plans[entry]); caller = products / 'consumer.c'; caller.write_text(reuse.consumer([case], selected).replace('vive_r411_', prefix)); header = products / 'pointer-contract.h'; header.write_text(reuse.pointer_header(selected).replace('vive_r411_', prefix)); binary = out / 'wrong-snapshot.bin'
        run('fault-cc', [tools['cc'], '-std=c11', '-O2', '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-include', header, products / (prefix + entry + '.c'), caller, '-o', binary])
        result = run('fault-consumer', [binary], (1,)); rows = [json.loads(line) for line in result.stdout.splitlines()]
        observed = json.loads(run('fault-reference', [args.lake, 'env', 'lean', '--run', helper.REFERENCE, core, 'compound426_' + entry, ','.join(map(str, case['flat_inputs']))]).stdout); wrong = list(map(word, fault['manual_wrong_words_if_admitted']))
        require(exact(rows) == exact([dict(id=case['id'], ok=True, words=wrong)]) and exact(observed) == exact(dict(inputs=list(map(word, case['flat_inputs'])), ok=True, words=wrong, fault=None)) and wrong != list(map(word, fault['unchanged_expected_words'])), 'unchanged oracle failed to expose admitted snapshot route')
        report['controls'].append(dict(id=fault['id'], unchanged_api=True, unchanged_oracle=case, manual_wrong_words=fault['manual_wrong_words_if_admitted'], native=rows, native_assertion_exit=1, reference=observed, source=identity(mutated), binary=identity(binary), files={str(p.relative_to(out)): identity(p) for p in products.iterdir()}))
        require(len(report['reference']) == 24 and len(report['pointer']) == len(report['value']) == 48 and len(report['controls']) == 5, 'finite cohort incomplete'); guard(); report.update(status='passed', original_histories=12, reference_observations=24, pointer_observations=48, value_observations=48, static_actors=3, static_commands=4, admitted_fault=1)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        prior_pass, closing_error = report['status'] == 'passed', None
        try:
            final_inputs = {n: guarded_identity(ROOT / n) for n in inputs}; final_tools = {n: guarded_identity(p) for n, p in tools.items()}; final_artifacts = {n: guarded_identity(v['artifact']) for n, v in modules.items()}
            report.update(final_inputs=final_inputs, final_tools=final_tools); report['lean_import_closure']['artifacts_after'] = final_artifacts
            require(final_inputs == inputs and all(v == {k: w for k, w in tool_ids[n].items() if k != 'path'} for n, v in final_tools.items()) and all(v == {k: w for k, w in artifacts[n].items() if k != 'path'} for n, v in final_artifacts.items()), 'closing source/tool/compiled import hash/stat guard')
            require(all(guarded_identity(evidence / n) == v for n, v in evidence_ids.items()), 'compatibility evidence bytes/stat changed'); guard()
        except BaseException as error: closing_error = error; report.update(status='failed', final_guard_error=repr(error))
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
                if elf: report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        report['retired_logical_bytes'] = sum(r['bytes'] for r in report['retired_binaries']); report['retired_allocated_bytes'] = sum(r['allocated_bytes'] for r in report['retired_binaries']); save()
        if prior_pass and closing_error is not None: raise closing_error
    print('PASS:12 native compound-input histories,24 Reference/48pointer/48generated-value observations;3static actors and1separate snapshot fault')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
