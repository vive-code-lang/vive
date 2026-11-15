"""Six frozen field-RHS cleanup-scope histories; separate static actors/pop fault."""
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
    parser.add_argument('--tool-association', type=Path, default=Path('/tmp/vive-scaling-integration-linux-20261115/integrated-tools.json'))
    parser.add_argument('--compat-evidence', type=Path, default=Path('/tmp/vive-field-scopes-429'))
    args = parser.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    def git(*argv): return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core'), 'Core tracked sources must be clean')
    cc = shutil.which(args.cc); require(cc is not None and args.lake.is_absolute(), 'require compiler and absolute pinned Lake')
    pins = [('709c74258', HERE / n) for n in ('source.vive', 'CASES.json', 'CONTRACT.md')]
    pins += [('948344a7d', RECORD), ('3bb5b8990', STACK)]
    for revision, path in pins:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    helper, reuse = load('compound_guard_helpers', STACK), load('compound_value_helpers', RECORD)
    identity, guarded_identity, stat_identity, word = helper.identity, helper.guarded_identity, helper.stat_identity, reuse.word
    # Reviewed scaling merge adds Check.WindowSeparation. The original 161-module
    # qualification remains pinned at 528ba8c2d and in its retained raw receipt.
    roots, modules, sdk = helper.lean_project_closure(); require(len(modules) == 162, 'review actual project import closure change')
    packet = json.loads((HERE / 'CASES.json').read_text()); cases = packet['cases']; entries = list(packet['entry_layouts'])
    require(len(cases) == 6 and len(entries) == 2 and len(packet['static_controls']) == 3, 'frozen cohort changed')
    plans = {e: dict(inputs=row['input_words'], outputs=2, output_formals=['v0', 'v1']) for e, row in packet['entry_layouts'].items()}
    require({e: p['inputs'] for e, p in plans.items()} == {'keep': 3, 'replace': 3} and all(row['result_words'] == 2 for row in packet['entry_layouts'].values()), 'manual scalar widths changed')
    require(packet['failure_publication'] == dict(pointer_words=[987654321, 987654322], value_root_words=[0, 0]), 'frozen sentinel/zero changed')
    require(all(c['expected']['native_ok'] == (c['expected']['status'] == 'returned') for c in cases), 'frozen outer status disagrees with returned/trap distinction')
    physical = [dict(id=c['id'], entry=c['entry'], flat_inputs=c['physical_inputs'], expected={form + '_root': dict(ok=c['expected']['native_ok'], words=c['expected']['pointer_words' if form == 'pointer' else 'value_root_words']) for form in ('pointer', 'value')}) for c in cases]
    provider = ROOT / packet['provider']
    provider_options = ['--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in pins] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
    guarded += [ROOT / p for p in git('ls-files', 'core').splitlines() if (p.startswith('core/std/') and Path(p).suffix == '.vive') or (Path(p).suffix == '.lean' and (p.startswith('core/Vive/') or len(Path(p).parts) == 2))]
    guarded += [Path(__file__), helper.REFERENCE, CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    inputs = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}; require(not git('status', '--porcelain', '--', *inputs), 'guarded inputs must be committed and clean')
    artifacts = {n: dict(path=str(v['artifact']), **guarded_identity(v['artifact'])) for n, v in modules.items()}
    tools = {n: CORE / '.lake/build/bin' / n for n in ('vive', 'nativeC', 'declarations')}; tools.update(cc=Path(cc).absolute(), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    tool_ids = {n: dict(path=str(p), **guarded_identity(p)) for n, p in tools.items()}
    evidence = args.compat_evidence.resolve()
    require((evidence / 'baseline-admission.json').is_file(), 'saved owner baseline admission required; never rerun implicitly')
    evidence_ids = {p.relative_to(evidence).as_posix(): guarded_identity(p) for p in evidence.rglob('*') if p.is_file() and not p.is_symlink() and p.suffix in ('.json', '.vive', '.py', '.log', '.exit', '.c', '.h')}
    association = args.tool_association.resolve()
    association_id, association_record, editorial_core_changes = None, None, []
    if association.is_file():
        association_id = guarded_identity(association); association_record = json.loads(association.read_text())
        built_revision = association_record['revision']
        require(association_record['core_tree'] == git('rev-parse', built_revision + ':core'), 'recorded build tree differs from its Git revision')
        editorial_core_changes = git('diff', '--name-only', built_revision, head, '--', 'core').splitlines()
        require(set(editorial_core_changes) <= {'core/spec/SPEC.md', 'core/spec/SPEC.html'}, 'Core implementation changed since local build association')
        for name in ('vive', 'nativeC', 'declarations'):
            row = association_record['tools'][name]
            require(all(tool_ids[name][key] == row[key] for key in ('path', 'bytes', 'sha256')), 'local build association tool differs')
    report = dict(status='running', revision=head, commands=[], inputs=inputs, tools=tool_ids, api={}, reference=[], pointer=[], value=[], controls=[], products=[], retired_binaries=[], editorial_Core_changes_since_build=editorial_core_changes, compatibility=dict(classification='Separately saved owner Source admission/regression evidence; not new runtime histories or commands executed by this receiver', files=evidence_ids),
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins], packet_classification=packet['classification'], core_source_tree=git('rev-parse', 'HEAD:core'), core_tool_build_provenance=dict(classification='Captured local incremental-build association, not independent reconstruction/clean-build/native-correctness attestation' if association_record else 'UNKNOWN: exact executable hashes only; no automatic build', receipt_identity=association_id, receipt=association_record, accepted_source_delta=editorial_core_changes),
        lean_import_closure=dict(roots=roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_import_boundaries=sdk, limits='Actual project source-header closure only; no source/artifact consistency attestation. SDK separate tool/version boundary; no compiled cache bundled.'),
        cohorts='Six original composition histories,12 Reference/24 pointer/24 value observations; three separate static actors and one duplicate-pop actor across both call strategies. Ordinary vector provider and #428 field behavior are reused prerequisites, not new provider semantics.',
        limits='Complete field-RHS propagation under existing normal keep/replace scopes with an ordinary checked vector provider; scalar-input/scalar-outcome public ABI only. Err0 is outer native success, distinct from trap. Reference elements-held0 checked independently; allocation attempts/native free counts and finalizer-error precedence are unclaimed (vector finalizer success only). No owning fields, field loans, pending/operation/host/view or standalone compound JSON grant, native theorem, performance/cost or whole-agent claim.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    reference, reference_id = None, None
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core'), 'Core tracked sources changed')
        require(all(stat_identity(ROOT / n) == v['stat'] for n, v in inputs.items()), 'input stat changed')
        require(all(stat_identity(tools[n]) == v['stat'] for n, v in tool_ids.items()), 'tool stat changed')
        require(all(stat_identity(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'compiled import stat changed')
        require(all(stat_identity(evidence / n) == v['stat'] for n, v in evidence_ids.items()), 'saved Source evidence stat changed')
        if association_id: require(stat_identity(association) == association_id['stat'], 'local tool association changed')
        if reference_id: require(stat_identity(reference) == reference_id['stat'], 'generated Reference reader changed')
    environment = dict(os.environ, LC_ALL='C', PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
    def run(label, argv, expected=(0,)):
        guard(); argv = list(map(str, argv))
        try: result = subprocess.run(argv, cwd=CORE, env=environment, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
        report['commands'].append(dict(label=label, argv=argv, cwd=str(CORE), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(result.returncode in expected, f'{label} exited{result.returncode}: {result.stderr}'); guard(); return result
    def emit(source, entry, calls, path):
        run(calls + '-' + path.stem + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', entry, '--export-name', 'scopes429_' + entry, '--calls', calls, *provider_options, '--output', path]); run(calls + '-' + path.stem + '-core', [tools['vive'], 'check', path])
    save()
    try:
        for name in inputs:
            path = out / 'captured' / name; path.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, path)
        for name in evidence_ids:
            path = out / 'compatibility-evidence' / name; path.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(evidence / name, path)
        if association_record: shutil.copy2(association, out / 'local-tool-association.json')
        baseline = json.loads((evidence / 'baseline-admission.json').read_text())
        report['compatibility']['baseline'] = baseline
        run('cc-version', [tools['cc'], '--version']); report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip()
        captured = helper.decode(provider, json.loads(run('vector-provider-snapshot', [tools['declarations'], '--snapshot', provider]).stdout))
        for name, text in captured.sources:
            relative = str(Path(name).relative_to(ROOT))
            require(relative in inputs and (ROOT / relative).read_bytes() == text.encode(), 'actual provider dependency not in committed input guard')
        report['provider'] = dict(entry=captured.entry, revision=captured.revision, sources=[name for name, _ in captured.sources], interface=captured.interface, source_ids={str(Path(name).relative_to(ROOT)): inputs[str(Path(name).relative_to(ROOT))] for name, _ in captured.sources})
        original = helper.REFERENCE.read_text(); selector = '("fault", toJson result.fault)'
        require(original.count(selector) == 1, 'Reference reader JSON selector changed')
        reference = out / 'Reference.lean'; reference.write_text(original.replace(selector, selector + ', ("reference_elements_held", toJson result.elementsHeld)', 1)); reference_id = guarded_identity(reference)
        report['reference_reader'] = dict(base=str(helper.REFERENCE.relative_to(ROOT)), generated=reference.name, identity=reference_id, change='Append actual result.elementsHeld to JSON; no allocation/free assertions; original import roots unchanged')
        save()
        require(all(c['expected']['reference_elements_held'] == 0 for c in cases), 'frozen heap forecasts changed')
        run('source-check', [ROOT / 'surface/vive', 'check', HERE / 'source.vive', *provider_options])
        for row in packet['static_controls']:
            text = (HERE / 'source.vive').read_text()
            require(row['construction'] == 'replace-exactly-once' and text.count(row['old']) == 1, 'static source recipe changed')
            source = out / (row['id'] + '.vive'); source.write_text(text.replace(row['old'], row['new'], 1))
            result = run('refuse-' + row['id'], [ROOT / 'surface/vive', 'check', source, *provider_options], (2,))
            code = json.loads(result.stderr)['diagnostic']['code']; require(code == row['expected_code'] and not result.stdout, 'static forecast diagnostic changed')
            report['controls'].append(dict(id=row['id'], exit=result.returncode, diagnostic=code, source=identity(source))); save()
        for entry, independent in packet['entry_layouts'].items():
            api = json.loads(run('api-' + entry, [ROOT / 'surface/vive', 'api', HERE / 'source.vive', '--entry', entry, *provider_options]).stdout)
            parameters = independent['logical_parameters']
            require(independent['logical_result'] == 'Result[Wide,Code]' and independent['parameters'] == [[name, index, 1] for index, (name, _) in enumerate(parameters)], 'frozen scalar input offsets/result changed')
            require(api['module'] == 'scoped_field_replace' and api['profile'] == 'scalar-0' and api['functions'] == {entry: dict(parameters=parameters, result={'Result':['Wide','Code']})} and api['domains'] == {'Code':[0,0], 'Flow':[0,1], 'Wide':[0,63]} and not any(api.get(key) for key in ('records', 'record_words', 'sums')), 'selected scalar API closure changed; no native_words is expected')
            report['api'][entry] = api; save()
        for calls in ('inline', 'shared'):
            directory = out / calls; directory.mkdir()
            for entry in entries: emit(HERE / 'source.vive', entry, calls, directory / (entry + '.vive'))
            core = directory / 'all.vive'; core.write_text(''.join('import ' + entry + '.vive\n' for entry in entries)); run(calls + '-core-group', [tools['vive'], 'check', core])
            for case in cases:
                wanted = dict(inputs=list(map(word, case['physical_inputs'])), ok=case['expected']['native_ok'], words=list(map(word, case['expected']['physical_words'])), fault=None, reference_elements_held=case['expected']['reference_elements_held'])
                observed = json.loads(run('reference-' + calls + '-' + case['id'], [args.lake, 'env', 'lean', '--run', reference, directory / (case['entry'] + '.vive'), 'scopes429_' + case['entry'], ','.join(map(str, wanted['inputs']))]).stdout)
                require(exact(observed) == exact(wanted), 'Reference differs from literal oracle'); report['reference'].append(dict(calls=calls, id=case['id'], observed=observed)); save()
            for form in ('pointer', 'value'):
                products = directory / form; prefix = 'vive_f429' + ('p_' if form == 'pointer' else 'v_'); pairs = [p for e in entries for p in ('scopes429_' + e, prefix + e)]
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
                    rows = [json.loads(line) for line in run(label + '-consumer', [binary]).stdout.splitlines()]; require(len(rows) == 6, 'consumer omitted a call')
                    for case, row in zip(physical, rows):
                        wanted = case['expected'][form + '_root']; require(exact(row) == exact(dict(id=case['id'], ok=wanted['ok'], words=list(map(word, wanted['words'])))), 'native differs from literal words/outer status/full nonpublication')
                        report[form].append(dict(calls=calls, optimization=opt, observed=row))
                    report.setdefault('consumers', []).append(dict(label=label, binary=identity(binary), caller=identity(caller))); save()
        fault = packet['admitted_fault']; case = next(c for c in physical if c['id'] == fault['case_id']); entry = case['entry']
        text = (HERE / 'source.vive').read_text(); require(text.count(fault['old']) == 1, 'fault selector changed')
        require(exact(case['expected']['pointer_root']['words']) == exact(fault['unchanged_expected_words']), 'fault original oracle changed')
        mutated = out / 'duplicate-pop-source.vive'; mutated.write_text(text.replace(fault['old'], fault['new'], 1))
        run('fault-source-check', [ROOT / 'surface/vive', 'check', mutated, *provider_options])
        api = json.loads(run('fault-api', [ROOT / 'surface/vive', 'api', mutated, '--entry', entry, *provider_options]).stdout)
        require(exact(api) == exact(report['api'][entry]), 'admitted fault changed API')
        actor = dict(id=fault['id'], unchanged_api=True, unchanged_oracle=case, manual_wrong_words=fault['manual_mutant_words'], source=identity(mutated), observations=[])
        report['controls'].append(actor); save()
        for calls in ('inline', 'shared'):
            directory = out / ('duplicate-pop-' + calls); directory.mkdir(); core = directory / 'core.vive'
            emit(mutated, entry, calls, core); products = directory / 'exports'; prefix = 'vive_f429p_'
            run('fault-' + calls + '-export', [tools['nativeC'], 'export-many', core, products, 'scopes429_' + entry, prefix + entry])
            selected = {entry: plans[entry]}; pointer_prototype(products / (prefix + entry + '.c'), prefix + entry, plans[entry])
            caller = products / 'consumer.c'; caller.write_text(reuse.consumer([case], selected).replace('vive_r411_', prefix))
            header = products / 'pointer-contract.h'; header.write_text(reuse.pointer_header(selected).replace('vive_r411_', prefix)); binary = out / ('duplicate-pop-' + calls + '.bin')
            run('fault-' + calls + '-cc', [tools['cc'], '-std=c11', '-O2', '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-include', header, products / (prefix + entry + '.c'), caller, '-o', binary])
            result = run('fault-' + calls + '-consumer', [binary], (1,)); rows = [json.loads(line) for line in result.stdout.splitlines()]
            observed = json.loads(run('fault-' + calls + '-reference', [args.lake, 'env', 'lean', '--run', reference, core, 'scopes429_' + entry, ','.join(map(str, case['flat_inputs']))]).stdout)
            wrong = list(map(word, fault['manual_mutant_words']))
            require(exact(rows) == exact([dict(id=case['id'], ok=True, words=wrong)]) and exact(observed) == exact(dict(inputs=list(map(word, case['flat_inputs'])), ok=True, words=wrong, fault=None, reference_elements_held=0)) and wrong != list(map(word, fault['unchanged_expected_words'])), 'unchanged oracle failed to expose admitted duplicate-pop effect')
            actor['observations'].append(dict(calls=calls, native=rows, native_assertion_exit=result.returncode, reference=observed, binary=identity(binary), files={str(p.relative_to(out)): identity(p) for p in directory.rglob('*') if p.is_file()})); save()
        require(len(report['reference']) == 12 and len(report['pointer']) == len(report['value']) == 24 and len(report['controls']) == 4 and len(actor['observations']) == 2, 'finite cohort incomplete')
        guard(); report.update(status='passed', original_histories=6, reference_observations=12, pointer_observations=24, value_observations=24, static_actors=3, static_commands=3, admitted_fault=1, fault_products=2)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        prior_pass, closing_error = report['status'] == 'passed', None
        try:
            final_inputs = {n: guarded_identity(ROOT / n) for n in inputs}; final_tools = {n: guarded_identity(p) for n, p in tools.items()}; final_artifacts = {n: guarded_identity(v['artifact']) for n, v in modules.items()}
            report.update(final_inputs=final_inputs, final_tools=final_tools); report['lean_import_closure']['artifacts_after'] = final_artifacts
            require(final_inputs == inputs and all(v == {k: w for k, w in tool_ids[n].items() if k != 'path'} for n, v in final_tools.items()) and all(v == {k: w for k, w in artifacts[n].items() if k != 'path'} for n, v in final_artifacts.items()), 'closing source/tool/compiled import hash/stat guard')
            require(all(guarded_identity(evidence / n) == v for n, v in evidence_ids.items()), 'saved Source evidence bytes/stat changed')
            if association_id: require(guarded_identity(association) == association_id, 'local association bytes/stat changed')
            if reference_id: require(guarded_identity(reference) == reference_id, 'generated Reference reader bytes/stat changed')
            guard()
        except BaseException as error: closing_error = error; report.update(status='failed', final_guard_error=repr(error))
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
                if elf: report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        report['retired_logical_bytes'] = sum(r['bytes'] for r in report['retired_binaries']); report['retired_allocated_bytes'] = sum(r['allocated_bytes'] for r in report['retired_binaries']); save()
        if prior_pass and closing_error is not None: raise closing_error
    print('PASS: six field-scope histories, 12 Reference/24 pointer/24 value observations; three static actors and one duplicate-pop actor across both call strategies')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
