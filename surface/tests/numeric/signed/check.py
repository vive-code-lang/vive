"""Frozen mathematical signed scalars over the existing uint64 Core/C transport."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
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
    cc = str(Path(cc).absolute()); old = ROOT / 'surface/tests/build/library'; unsigned = HERE.parent / 'full-word'
    pins = [('4fb35371d', HERE / n) for n in ('source.vive', 'CASES.json', 'CONTRACT.md')]
    later_adoptions = [(rev, HERE / slice_name / 'ADOPTION.json') for rev, slice_name in (
        ('9c4eb4617', 'product'), ('95fc70c4c', 'divmod'),
        ('479132254', 'shifts'), ('ddb831b7a', 'records'))]
    pins += [('daa8bcbf7', HERE / 'NEGATIVES.json'), *later_adoptions]
    pins += [('557d232630', OBSERVER), ('ea5b0d87a', STACK), ('624058c81', REFERENCE)]
    pins += [('482d812ae', unsigned / 'candidate.vive'), ('1428cc0a3', unsigned / 'CASES.json')]
    pins += [('61835b376', old / (n + ext)) for n in ('scalar', 'boolean') for ext in ('.vive', '.c')]
    for revision, path in pins:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    helper, reuse = load('signed_guard_helpers', STACK), load('signed_c_helpers', OBSERVER)
    identity, guarded_identity, stat_identity, word = helper.identity, helper.guarded_identity, helper.stat_identity, reuse.word
    packet = json.loads((HERE / 'CASES.json').read_text()); cases = packet['cases']
    refusals = json.loads((HERE / 'NEGATIVES.json').read_text()); adoption = json.loads((HERE / 'ADOPTION.json').read_text())
    require(len(refusals['static_refusals']) == 6 and len(refusals['cli_wire_refusals']) == 4, 'refusal packet counts changed')
    adopted = {}
    for _, path in later_adoptions:
        receipt = json.loads(path.read_text())
        row = receipt['original_row']
        require(receipt['original_freeze'] == 'daa8bcbf7' and
                [r for r in refusals['static_refusals'] if r['id'] == row['id']] == [row] and row['id'] not in adopted,
                'later adoption differs from the frozen scalar refusal')
        adopted[row['id']] = str(path.relative_to(ROOT))
    require(len(cases) == 20, 'frozen cohort count changed')
    roots, modules, sdk = helper.lean_project_closure(reader=REFERENCE, core=CORE)
    native_dependencies = helper.lean_native_dependencies(modules, core=CORE)
    native_artifacts = {str(p.relative_to(ROOT)): guarded_identity(p)
                        for p in native_dependencies if '.lake' in p.relative_to(CORE).parts}
    # Mechanical transport normalization only: every input/output below is a frozen literal.
    physical = [dict(id=c['id'], entry=c['entry'], flat_inputs=c['physical_inputs'], expected=c['expected']) for c in cases]
    entries = list(dict.fromkeys(c['entry'] for c in cases))
    plans = {e: dict(inputs=len(next(c for c in cases if c['entry'] == e)['physical_inputs']), outputs=1, output_formals=['v0']) for e in entries}
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in pins] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
    guarded += [p for p in native_dependencies if str(p.relative_to(ROOT)) not in native_artifacts]
    guarded += [Path(__file__), HERE / 'ADOPTION.json', CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    identities = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}
    require(not git('status', '--porcelain', '--', *identities), 'guarded sources must be committed and clean')
    artifacts = {n: dict(path=str(v['artifact']), **guarded_identity(v['artifact'])) for n, v in modules.items()}
    tools = {n: CORE / '.lake/build/bin' / n for n in ('surfaceCompiler', 'vive', 'nativeC')}
    tools.update(cc=Path(cc), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    if readelf: tools['readelf'] = Path(readelf)
    tool_ids = {n: dict(path=str(p), **guarded_identity(p)) for n, p in tools.items()}
    report = dict(status='running', revision=head, commands=[], inputs=identities, tools=tool_ids, api={}, reference=[], pointer=[], value=[], cli=[], controls=[], products=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins],
        core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes; no matching/fresh Core build attestation',
        lean_import_closure=dict(roots=roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, native_artifacts_before=native_artifacts, sdk_import_boundaries=sdk,
            limits='Selected reader source-header imports and local native inputs; no artifact/source consistency attestation. SDK separately version/tool-hash bounded. No automatic builds or cache bundling.'),
        cohorts='20 independent mathematical/physical histories; two call modes and two C optimization settings repeat those histories. Later Source-only adoptions remain separate from static and wire refusals. Historical unsigned API and six scalar/Bool assertions are explicit reuse.',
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
        run('cc-version', [cc, '--version']); report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip()
        expected_api = json.loads((unsigned / 'CASES.json').read_text())['api_identity_literal']
        old_api = run('reused-unsigned-api', [ROOT / 'surface/vive', 'api', unsigned / 'candidate.vive', '--entry', 'identity']).stdout
        require(old_api == json.dumps(expected_api, sort_keys=True) + '\n', 'unsigned API bytes/fingerprint changed')
        report['controls'].append(dict(id='unsigned-selected-api', classification='historical exact bytes/fingerprint reuse', stdout=old_api)); save()
        for row in refusals['static_refusals']:
            source = out / (row['id'] + '.vive'); source.write_text(row['source'] + '\n'); destination = out / (row['id'] + '.core.vive')
            adopted_by = adopted.get(row['id'])
            command = [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'run', '--output', destination]
            if adopted_by is not None:
                result = run('admit-source-' + row['id'], command)
                require(destination.is_file() and not result.stderr, 'adopted Source control did not publish Core cleanly')
                control = dict(classification='later Source-only adoption', adopted_by=adopted_by, published=identity(destination))
            else:
                result = run('refuse-source-' + row['id'], command, (2,))
                require(json.loads(result.stderr)['diagnostic']['code'] == row['expected_code'] and not destination.exists() and not result.stdout, 'static refusal cause/output changed')
                control = dict(classification='separate frozen Source refusal')
            report['controls'].append(dict(id=row['id'], exit=result.returncode, original_forecast=row, source=identity(source), **control)); save()
        for row in refusals['cli_wire_refusals']:
            result = run('refuse-wire-' + row['id'], [ROOT / 'surface/vive', 'run', HERE / 'source.vive', '--entry', row['entry'], '--inputs', row['input_json_text']], (row['expected']['exit'],))
            require(json.loads(result.stderr)['diagnostic']['code'] == row['expected']['code'] and not result.stdout, 'wire refusal cause/output changed')
            report['controls'].append(dict(id=row['id'], classification='CLI-only mathematical input refusal; no equivalent native word history', exit=result.returncode, expected=row)); save()
        report['controls'].append(dict(id='informed-historical-diagnostic-adoption', record=adoption, classification='fixed-HEAD guarded migration metadata, not an independently frozen oracle or separate target observation')); save()
        domains = dict(I=[-9223372036854775808, 9223372036854775807], U=[0, 18446744073709551615], S=[-10, 10], Small=[-3, 3], Negative=[-9, -2])
        signatures = dict(identity=([['x', 'I']], 'I'), minimum=([], 'I'), negate=([['x', 'I']], 'I'),
            add=([['a', 'I'], ['b', 'I']], 'I'), subtract=([['a', 'I'], ['b', 'I']], 'I'), less=([['a', 'I'], ['b', 'I']], 'Bool'), equal=([['a', 'I'], ['b', 'I']], 'Bool'),
            intermediate=([['x', 'Small']], 'Small'), negative_only=([['x', 'Negative']], 'Negative'), literal_left=([['x', 'Negative']], 'Negative'), narrow=([['x', 'I']], 'Negative'),
            to_signed=([['x', 'U']], 'I'), to_unsigned=([['x', 'I']], 'U'), helper=([['x', 'S']], 'S'), unsigned_identity=([['x', 'U']], 'U'))
        for entry in entries:
            api = json.loads(run('api-' + entry, [ROOT / 'surface/vive', 'api', HERE / 'source.vive', '--entry', entry]).stdout)
            fn = api['functions'][entry]; parameters, result_type = signatures[entry]
            require(api['module'] == 'signed_packet' and api['profile'] == 'scalar-0' and fn == dict(parameters=parameters, result=result_type), 'logical signed scalar signature changed')
            kinds = {kind for _, kind in parameters} | {result_type}; wanted_domains = {k: v for k, v in domains.items() if k in kinds}
            require({k: list(map(int, bounds)) for k, bounds in api['domains'].items()} == wanted_domains, 'mathematical selected domain endpoints changed')
            require(set(api['functions']) == {entry} and len(fn['parameters']) == plans[entry]['inputs'] and 'surface_only' not in fn and 'native_words' not in fn, 'scalar selected contract changed')
            report['api'][entry] = api; save()
        for case in cases:
            wanted = case['expected']['cli']
            result = run('cli-' + case['id'], [ROOT / 'surface/vive', 'run', HERE / 'source.vive', '--entry', case['entry'], '--inputs', json.dumps(case['semantic_inputs'])], (wanted['exit'],))
            observed = json.loads(result.stdout); require(exact(observed) == exact(wanted['json']), 'CLI differs from frozen mathematical JSON/type/status')
            report['cli'].append(dict(id=case['id'], exit=result.returncode, observed=observed, expected=wanted)); save()
        for calls in ('inline', 'shared'):
            directory = out / calls; directory.mkdir()
            for entry in entries:
                path = directory / (entry + '.vive')
                run('emit-' + calls + '-' + entry, [ROOT / 'surface/vive', 'emit-core-export', HERE / 'source.vive', '--entry', entry, '--export-name', 'signed412_' + entry, '--calls', calls, '--output', path])
                run('core-' + calls + '-' + entry, [tools['vive'], 'check', path])
            core = directory / 'all.vive'; core.write_text(''.join('import ' + e + '.vive\n' for e in entries))
            run('core-group-' + calls, [tools['vive'], 'check', core])
            for case in cases:
                inputs = list(map(word, case['physical_inputs'])); expected = case['expected']
                wanted = dict(inputs=inputs, ok=expected['semantic_status'] == 'ok', words=list(map(word, expected['physical_words'])), fault=None)
                observed = json.loads(run('reference-' + calls + '-' + case['id'], [args.lake, 'env', 'lean', '--run', REFERENCE, directory / (case['entry'] + '.vive'), 'signed412_' + case['entry'], ','.join(map(str, inputs)) if inputs else '-']).stdout)
                require(exact(observed) == exact(wanted), 'Reference differs from frozen physical words/trap')
                report['reference'].append(dict(calls=calls, id=case['id'], observed=observed, expected=wanted)); save()
            for form in ('pointer', 'value'):
                products = directory / form; prefix = 'vive_s412' + ('p_' if form == 'pointer' else 'v_')
                pairs = [p for e in entries for p in ('signed412_' + e, prefix + e)]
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
                    for case, row in zip(cases, rows):
                        wanted = case['expected'][form + '_root']
                        require(exact(row) == exact(dict(id=case['id'], ok=wanted['ok'], words=list(map(word, wanted['words'])))), 'native differs from frozen physical words/status/nonpublication')
                        report[form].append(dict(calls=calls, optimization=opt, observed=row))
                    if readelf: run(label + '-dependencies', [readelf, '-d', binary])
                    report.setdefault('consumers', []).append(dict(label=label, exit=result.returncode, binary=identity(binary), caller=identity(caller))); save()
        for name in ('scalar', 'boolean'):
            destination = out / ('reused-' + name); binary = out / ('reused-' + name + '.bin')
            run('reused-build-' + name, [ROOT / 'surface/vive', 'build-lib', old / (name + '.vive'), '--entry', 'run', '--output', destination])
            manifest = json.loads((destination / 'manifest.json').read_text())
            require(manifest['status'] == 'built-native-library', 'reused single-entry bundle incomplete')
            for filename, info in manifest['files'].items(): require(all(identity(destination / filename)[k] == info[k] for k in ('bytes', 'sha256')), 'reused bundle hash mismatch')
            run('reused-cc-' + name, [cc, '-std=c11', '-O2', '-I', destination, old / (name + '.c'), '-L', destination, '-lvive', '-Wl,-rpath,' + str(destination), '-o', binary])
            result = run('reused-consumer-' + name, [binary])
            report['controls'].append(dict(id='historical-' + name, classification='explicit #403 numerical reuse', asserted_calls=3, exit=result.returncode, manifest=manifest, files={p.name: identity(p) for p in destination.iterdir()})); save()
        require(len(report['cli']) == 20 and len(report['reference']) == 40 and len(report['pointer']) == len(report['value']) == 80, 'incomplete signed gate')
        guard(); report.update(status='passed', original_histories=20, mathematical_cli=20, reference_observations=40, pointer_native=80, value_native=80, source_only_adoptions=len(adopted), separate_source_refusals=len(refusals['static_refusals']) - len(adopted), separate_wire_refusals=len(refusals['cli_wire_refusals']), reused_scalar_bool_assertions=6)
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
    print('PASS:20 frozen signed histories; exact CLI/Reference/pointer/value; separate Source adoptions and refusals; explicit historical reuse')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
