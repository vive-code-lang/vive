"""Frozen opt-in automatic planning for already-admitted pure copyable Source graphs."""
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
RECORD = ROOT / 'surface/tests/records/native/check.py'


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
    pins = [('99b04e109', HERE / n) for n in ('records.vive', 'CASES.json', 'SOURCES.json', 'CONTRACT.md')]
    def frozen(revision, path): require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    for revision, path in pins: frozen(revision, path)
    packet = json.loads((HERE / 'CASES.json').read_text()); cases = packet['cases']; require(len(cases) == 6, 'frozen cohort count changed')
    def source_of(case): return HERE / case['source'] if case['source'] == 'records.vive' else ROOT / case['source']
    for case in cases:
        oracle_path, oracle_id = case['reused_from'].split('#'); pins.append((case['oracle_revision'], ROOT / oracle_path))
        if 'source_revision' in case: pins.append((case['source_revision'], source_of(case)))
    pins += [('948344a7d', RECORD), ('3bb5b8990', STACK)]
    for revision, path in pins: frozen(revision, path)
    for case in cases:
        oracle_path, oracle_id = case['reused_from'].split('#'); original = next(c for c in json.loads((ROOT / oracle_path).read_text())['cases'] if c['id'] == oracle_id)
        require(exact(case['expected']) == exact(original['expected']) and exact(case['physical_inputs']) == exact(original['physical_inputs']) and all(exact(case[k]) == exact(original[k]) for k in ('semantic_inputs', 'logical_input') if k in case), 'copied numerical oracle changed')
    helper, reuse = load('planning_guard_helpers', STACK), load('planning_c_helpers', RECORD)
    identity, guarded_identity, stat_identity, word = helper.identity, helper.guarded_identity, helper.stat_identity, reuse.word
    roots, modules, sdk = helper.lean_project_closure()
    entries = [c['entry'] for c in cases]; selection = {c['entry']: c['call_selection'] for c in cases}
    physical = [dict(id=c['id'], entry=c['entry'], flat_inputs=c['physical_inputs'], expected=dict(value_root=dict(ok=True, words=c['expected']['physical_words']))) for c in cases]
    require(all(c['expected']['status'] == 'ok' for c in cases), 'compact all-success reuse packet changed')
    plans = {c['entry']: dict(inputs=len(c['physical_inputs']), outputs=len(c['expected']['physical_words']), output_formals=['v' + str(i) for i in range(len(c['expected']['physical_words']))]) for c in cases}
    groups = {}
    for case in cases: groups.setdefault(str(source_of(case)), []).append(case)
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in pins] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
    guarded += [Path(__file__), helper.REFERENCE, CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    identities = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}
    require(not git('status', '--porcelain', '--', *identities), 'guarded sources must be committed and clean')
    artifacts = {n: dict(path=str(v['artifact']), **guarded_identity(v['artifact'])) for n, v in modules.items()}
    tools = {n: CORE / '.lake/build/bin' / n for n in ('vive', 'nativeC')}
    tools.update(cc=Path(cc), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    if readelf: tools['readelf'] = Path(readelf)
    tool_ids = {n: dict(path=str(p), **guarded_identity(p)) for n, p in tools.items()}
    report = dict(status='running', revision=head, commands=[], inputs=identities, tools=tool_ids, api={}, reference=[], native=[], controls=[], emissions=[], bundles=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins],
        core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes; no matching/fresh Core build attestation',
        lean_import_closure=dict(roots=roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_import_boundaries=sdk,
            limits='Actual project source-header closure, not source/artifact consistency attestation. SDK separately version/tool-hash bounded; no automatic builds or cache bundling.'),
        cohorts='Six selected rows, zero new numerical oracles: two new record Source variants reuse418; unchanged419 output/input and420 helper/continue rows are explicit reuse. Auto/shared O2 repeats those six rows.',
        limits='Existing pure-copyable Source admission remains authoritative; no owner/provider/host/view or record-bearing native-outcome grant. No standalone compound JSON, default/ABI change, temporal-call-count, native theorem, compiler-performance/default-optimality or whole-agent claim. Prior414 matched native bytes plus789 metadata-byte loss remains historical. New Core lines/library bytes are observations only.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(stat_identity(ROOT / n) == v['stat'] for n, v in identities.items()), 'input stat changed')
        require(all(stat_identity(tools[n]) == v['stat'] for n, v in tool_ids.items()), 'tool stat changed')
        require(all(stat_identity(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'Lean artifact stat changed')
    recorder = out / 'cc-recorder'; logs = out / 'cc-commands'; logs.mkdir()
    recorder.write_text('#!' + str(tools['python']) + '\n' + "import json,os,pathlib,subprocess,sys\nargv=[os.environ['VIVE_PLAN_CC'],*sys.argv[1:]]\nr=subprocess.run(argv,capture_output=True)\npathlib.Path(os.environ['VIVE_PLAN_CC_LOG'],str(os.getpid())+'.json').write_text(json.dumps(dict(argv=argv,exit=r.returncode,cwd=os.getcwd(),stdout=r.stdout.decode(errors='replace'),stderr=r.stderr.decode(errors='replace'),stdout_hex=r.stdout.hex(),stderr_hex=r.stderr.hex()))+'\\n')\nsys.stdout.buffer.write(r.stdout);sys.stderr.buffer.write(r.stderr);sys.exit(r.returncode)\n")
    recorder.chmod(0o755); report['cc_recorder'] = identity(recorder)
    environment = dict(os.environ, PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''), CC=str(recorder), VIVE_PLAN_CC=cc, VIVE_PLAN_CC_LOG=str(logs))
    def run(label, argv, expected=(0,)):
        guard(); argv = list(map(str, argv))
        try: result = subprocess.run(argv, cwd=CORE, env=environment, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
        report['commands'].append(dict(label=label, argv=argv, cwd=str(CORE), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(result.returncode in expected, f'{label} exited {result.returncode}: {result.stderr}'); guard(); return result
    def emit(source, entry, mode, label):
        core, mapping = out / (label + '.vive'), out / (label + '.map.json')
        run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', entry, '--export-name', 'auto_copy_' + entry, *(['--calls', mode] if mode is not None else []), '--output', core, '--map', mapping])
        run(label + '-core', [tools['vive'], 'check', core]); require('call_selection' not in core.read_text(), 'planning metadata leaked into Core text'); metadata = json.loads(mapping.read_text())
        require(metadata.get('call_selection') == selection[entry] if mode == 'auto' else 'call_selection' not in metadata, 'emission selection metadata changed')
        report['emissions'].append(dict(label=label, calls=mode, entry=entry, core_lines=len(core.read_text().splitlines()), core=identity(core), source_map=metadata)); save(); return core, metadata
    def observe_reference(core, case, label):
        result = json.loads(run(label, [args.lake, 'env', 'lean', '--run', helper.REFERENCE, core, 'auto_copy_' + case['entry'], ','.join(map(str, case['physical_inputs']))]).stdout)
        return result
    def bundle(source, selected, mode, opt, label):
        destination = out / label; grouped = len(selected) > 1
        run(label + '-build', [ROOT / 'surface/vive', 'build-lib', source, *(['--entries', *selected] if grouped else ['--entry', selected[0]]), '--calls', mode, '--opt', opt, '--output', destination])
        manifest = json.loads((destination / 'manifest.json').read_text())
        require(manifest['schema_version'] == 1 and manifest['status'] == 'built-native-library' + ('-group' if grouped else '') and manifest['calls'] == mode and manifest['optimization'] == opt, 'bundle status/mode mismatch')
        require(set(manifest['files']) == {p.name for p in destination.iterdir()} - {'manifest.json'}, 'bundle inventory mismatch')
        items = manifest['entries'] if grouped else [manifest]
        require([r['entry'] for r in items] == selected and (not grouped or 'call_selection' not in manifest), 'bundle entry order/selection location mismatch')
        for item in items:
            entry = item['entry']; symbol = 'vive_' + entry if grouped else 'vive_entry'
            require(item['symbol'] == symbol and item['header'] == symbol + '.h' and item['fingerprint'] == report['api'][entry]['fingerprint'], 'entry/header/fingerprint mapping changed')
            require(exact(json.loads((destination / item['api']).read_text())) == exact(report['api'][entry]), 'bundle public API changed')
            require(item.get('call_selection') == selection[entry] if mode == 'auto' else 'call_selection' not in item, 'bundle selection metadata changed')
        for name, info in manifest['files'].items(): require(all(identity(destination / name)[k] == info[k] for k in ('bytes', 'sha256')), 'bundle hash mismatch')
        bindings = {r['entry']: reuse.value_binding(destination / r['header'], r['symbol'], plans[r['entry']]) for r in items}
        report['bundles'].append(dict(label=label, manifest=manifest, files={p.name: identity(p) for p in destination.iterdir()}, actual_library_bytes=(destination / 'libvive.so').stat().st_size)); save(); return destination, bindings
    def consumer(destination, bindings, selected_cases, label, expected=(0,)):
        caller, binary = out / (label + '.c'), out / (label + '.bin')
        caller.write_text(reuse.consumer(selected_cases, plans, bindings=bindings))
        run(label + '-cc', [cc, '-std=c11', '-O2', '-I', destination, caller, '-L', destination, '-lvive', '-Wl,-rpath,' + str(destination), '-o', binary])
        result = run(label + '-consumer', [binary], expected); rows = [json.loads(line) for line in result.stdout.splitlines()]
        require(len(rows) == len(selected_cases), 'consumer omitted a call')
        if expected == (0,):
            for case, row in zip(selected_cases, rows):
                wanted = case['expected']['value_root']; require(exact(row) == exact(dict(id=case['id'], ok=wanted['ok'], words=list(map(word, wanted['words'])))), 'native differs from frozen word/status oracle')
        if readelf:
            run(label + '-dependencies', [readelf, '-d', binary]); run(label + '-library-dependencies', [readelf, '-d', destination / 'libvive.so'])
        report.setdefault('consumers', []).append(dict(label=label, exit=result.returncode, binary=identity(binary), caller=identity(caller))); save(); return rows
    save()
    try:
        for name in identities:
            path = out / 'captured' / name; path.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, path)
        run('cc-version', [cc, '--version']); report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip()
        for case in cases:
            entry = case['entry']; api = json.loads(run('api-' + entry, [ROOT / 'surface/vive', 'api', source_of(case), '--entry', entry]).stdout); fn = api['functions'][entry]
            require(api['module'] == ('auto_copy_records' if case['source'] == 'records.vive' else 'signed_outcomes' if entry == 'snapshot' else 'signed_outcome_inputs' if entry == 'accept' else 'signed_count_packet') and set(api['functions']) == {entry} and 'call_selection' not in api, 'selected API/metadata changed')
            if case['source'] == 'records.vive':
                prefix = 'auto_copy_records.'; name = prefix + 'Mixed'; width = plans[entry]['outputs']
                logical = dict(parameters=[['value', name]], result=name, native_words=dict(carrier='word-leaves-v1', parameters=[['value', 0, 3]], result_words=3, input_formals=['v3', 'v4', 'v5'], output_formals=['v0', 'v1', 'v2']))
                require(width == 3 and fn == logical and api['records'] == {name: [['value', prefix+'S'], ['counter', prefix+'U'], ['ready', 'Bool']]} and api['record_words'] == {name: [['value', 0, 1], ['counter', 1, 1], ['ready', 2, 1]]}, 'independent record fields/formals changed')
                domains = {prefix+'S': [-9, 9], prefix+'U': [0, 18446744073709551615]}
            elif entry == 'snapshot':
                prefix = 'signed_outcomes.'; require(fn == dict(parameters=[['value', prefix+'S'], ['ok', 'Bool']], result={'Result': [prefix+'S', prefix+'Code']}) and not api.get('records') and not api.get('sums'), 'reused Result contract changed')
                domains = {prefix+'S': [-9, 9], prefix+'Code': [-3, 3]}
            elif entry == 'accept':
                require(fn == dict(parameters=[['value', 'Report']], result='S') and api['sums'] == {'Report': [['Empty', []], ['Item', ['Negative']], ['Failure', ['Code', 'Bool']]]}, 'reused input nominal/tag contract changed')
                domains = dict(S=[-9, 9], Negative=[-9, -2], Code=[-3, 3])
            else:
                parameters = [['n', 'Count'], ['start', 'S']] + ([['mode', 'Mode']] if entry == 'control' else [])
                require(fn == dict(parameters=parameters, result='S'), 'reused scalar count contract changed'); domains = dict(Count=[0, 4], S=[-20, 20], **({'Mode': [0, 2]} if entry == 'control' else {}))
            require({k: list(map(int, v)) for k, v in api['domains'].items()} == domains, 'selected signed/unsigned domains changed')
            report['api'][entry] = api; save()
        for mode in (None, 'inline'):
            destination, mapping = out / ('deep-' + str(mode) + '.refused'), out / ('deep-' + str(mode) + '.map.refused')
            result = run('refuse-deep-' + str(mode), [ROOT / 'surface/vive', 'emit-core-export', HERE / 'records.vive', '--entry', 'deep', '--output', destination, '--map', mapping, *(['--calls', mode] if mode else [])], (2,))
            require(json.loads(result.stderr)['diagnostic']['code'] == 'S_LIMIT' and not destination.exists() and not mapping.exists(), 'deep inline refusal/publication changed')
            report['controls'].append(dict(entry='deep', calls=mode or 'default', exit=result.returncode, diagnostic='S_LIMIT')); save()
        for case in cases:
            entry = case['entry']; emitted = {}
            for mode in ('auto', 'shared'):
                core, metadata = emit(source_of(case), entry, mode, entry + '-' + mode); emitted[mode] = (core, metadata)
                observed = observe_reference(core, case, 'reference-' + mode + '-' + case['id']); wanted = dict(inputs=list(map(word, case['physical_inputs'])), ok=True, words=list(map(word, case['expected']['physical_words'])), fault=None)
                require(exact(observed) == exact(wanted), 'Reference differs from unchanged reused oracle'); report['reference'].append(dict(calls=mode, id=case['id'], observed=observed)); save()
            selected = case['call_selection']['selected']
            if selected == 'inline': emitted['inline'] = emit(source_of(case), entry, 'inline', entry + '-inline')
            chosen_core, chosen_map = emitted[selected]; auto_core, auto_map = emitted['auto']; stripped = dict(auto_map); stripped.pop('call_selection')
            require(auto_core.read_bytes() == chosen_core.read_bytes() and exact(stripped) == exact(chosen_map), 'auto Core/map differs from exact chosen emitter')
            if selected == 'inline':
                default_core, default_map = emit(source_of(case), entry, None, entry + '-default')
                require(default_core.read_bytes() == chosen_core.read_bytes() and exact(default_map) == exact(chosen_map), 'default/inline bytes/maps changed')
        for index, (source, rows) in enumerate(groups.items()):
            products = {}
            for mode in ('auto', 'shared'):
                label = 'group' + str(index) + '-' + mode; destination, bindings = bundle(Path(source), [c['entry'] for c in rows], mode, '2', label); products[mode] = destination
                selected_cases = [next(p for p in physical if p['id'] == c['id']) for c in rows]; observed = consumer(destination, bindings, selected_cases, label)
                report['native'] += [dict(calls=mode, observed=r) for r in observed]; save()
            auto_manifest = json.loads((products['auto'] / 'manifest.json').read_text()); items = auto_manifest.get('entries', [auto_manifest])
            for item in items:
                for key in ('header', 'api'): require((products['auto'] / item[key]).read_bytes() == (products['shared'] / item[key]).read_bytes(), 'generated header/API bytes changed between strategies')
        require(len(report['reference']) == len(report['native']) == 12 and len(report['bundles']) == 8, 'incomplete compact auto-copyable gate')
        cc_logs = [json.loads(p.read_text()) for p in sorted(logs.glob('*.json'))]; require(len(cc_logs) == 8 and all(r['exit'] == 0 and r['argv'][0] == cc for r in cc_logs), 'missing/failing internal compiler command')
        report['internal_cc_commands'] = cc_logs; guard(); report.update(status='passed', selected_rows=6, new_numerical_oracles=0, reference_observations=12, native_value_observations=12, O2_bundles=8, deep_inline_refusals=2)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        prior_pass, closing_error = report['status'] == 'passed', None
        try:
            report['internal_cc_commands'] = [json.loads(p.read_text()) for p in sorted(logs.glob('*.json'))]
            final_inputs = {n: guarded_identity(ROOT / n) for n in identities}; final_tools = {n: guarded_identity(p) for n, p in tools.items()}; final_lean = {n: guarded_identity(v['artifact']) for n, v in modules.items()}
            report['final_inputs'] = final_inputs; report['final_tools'] = final_tools; report['lean_import_closure']['artifacts_after'] = final_lean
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
    print('PASS:six independent call-planning histories; Reference/auto-shared groups, single entry and unchanged-oracle mutation')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
