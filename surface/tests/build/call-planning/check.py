"""Frozen opt-in scalar call planning, generated bundles and unchanged word behavior."""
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
    pins = [('e9914b08b', HERE / n) for n in ('source.vive', 'CASES.json', 'CONTRACT.md', 'EXCLUDED.json')]
    pins += [('948344a7d', RECORD), ('3bb5b8990', STACK)]
    for revision, path in pins:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    helper, reuse = load('planning_guard_helpers', STACK), load('planning_c_helpers', RECORD)
    identity, guarded_identity, stat_identity, word = helper.identity, helper.guarded_identity, helper.stat_identity, reuse.word
    roots, modules, sdk = helper.lean_project_closure()
    packet = json.loads((HERE / 'CASES.json').read_text()); cases = packet['cases']
    require(len(cases) == 6, 'frozen cohort count changed')
    entries = [c['entry'] for c in cases]
    selection = {e: dict(selected='inline', reason='within-budget', expansions_capped=3 if e == 'boolean' else 4) for e in entries}
    selection.update(deep6=dict(selected='shared', reason='inline-limit', expansions_capped=128), deep8=dict(selected='shared', reason='expansion-limit', expansions_capped=129))
    physical = [dict(id=c['id'], entry=c['entry'], flat_inputs=c['physical_inputs'], expected=dict(value_root=dict(ok=c['expected']['status'] == 'ok', words=c['expected']['physical_words'] if c['expected']['status'] == 'ok' else packet['trap_publication']['value_root_words']))) for c in cases]
    plans = {e: dict(inputs=1, outputs=1, output_formals=['v0']) for e in entries}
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
    report = dict(status='running', revision=head, commands=[], inputs=identities, tools=tool_ids, api={}, reference=[], native=[], single=[], controls=[], emissions=[], bundles=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins],
        core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes; no matching/fresh Core build attestation',
        lean_import_closure=dict(roots=roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_import_boundaries=sdk,
            limits='Actual project source-header closure, not source/artifact consistency attestation. SDK separately version/tool-hash bounded; no automatic builds or cache bundling.'),
        cohorts='Six independent histories reused under auto/shared and O2/Os. Single deep8 and wrong-argument control reuse unchanged original oracles.',
        limits='No standalone run-auto, new ABI, temporal order/call-count observation, packaging framework requalification, native theorem, timing/compiler-performance/default-optimality or whole-agent claim. Core lines and actual library bytes are descriptive observations.')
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
        run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', entry, '--export-name', 'plan414_' + entry, '--calls', mode, '--output', core, '--map', mapping])
        run(label + '-core', [tools['vive'], 'check', core]); require('call_selection' not in core.read_text(), 'planning metadata leaked into Core text'); metadata = json.loads(mapping.read_text())
        require(metadata.get('call_selection') == selection[entry] if mode == 'auto' else 'call_selection' not in metadata, 'emission selection metadata changed')
        report['emissions'].append(dict(label=label, calls=mode, entry=entry, core_lines=len(core.read_text().splitlines()), core=identity(core), source_map=metadata)); save(); return core
    def observe_reference(core, case, label):
        result = json.loads(run(label, [args.lake, 'env', 'lean', '--run', helper.REFERENCE, core, 'plan414_' + case['entry'], ','.join(map(str, case['physical_inputs']))]).stdout)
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
        for entry in entries:
            api = json.loads(run('api-' + entry, [ROOT / 'surface/vive', 'api', HERE / 'source.vive', '--entry', entry]).stdout)
            fn = api['functions'][entry]; kind = 'Bool' if entry == 'boolean' else 'N'; result = 'Out' if entry == 'ordered' else kind
            require(api['module'] == 'call_dag' and set(api['functions']) == {entry} and fn == dict(parameters=[['flag' if kind == 'Bool' else 'x', kind]], result=result) and 'call_selection' not in api, 'selected API changed')
            require({k: list(map(int, v)) for k, v in api['domains'].items()} == {k: [0, 65535] for k in {kind, result} if k != 'Bool'}, 'public domains changed')
            report['api'][entry] = api; save()
        for entry in ('deep6', 'deep8'):
            for mode in ('default', 'inline'):
                destination, mapping = out / (entry + '-' + mode + '.refused'), out / (entry + '-' + mode + '.map.refused')
                result = run('refuse-' + entry + '-' + mode, [ROOT / 'surface/vive', 'emit-core-export', HERE / 'source.vive', '--entry', entry, '--output', destination, '--map', mapping, *(['--calls', 'inline'] if mode == 'inline' else [])], (2,))
                require(json.loads(result.stderr)['diagnostic']['code'] == 'S_LIMIT' and not destination.exists() and not mapping.exists(), 'inline refusal cause/publication changed')
                report['controls'].append(dict(entry=entry, mode=mode, exit=result.returncode, diagnostic='S_LIMIT')); save()
        for mode in ('auto', 'shared'):
            for case in cases:
                core = emit(HERE / 'source.vive', case['entry'], mode, mode + '-' + case['entry']); observed = observe_reference(core, case, 'reference-' + mode + '-' + case['id'])
                wanted = dict(inputs=case['physical_inputs'], ok=case['expected']['status'] == 'ok', words=case['expected']['physical_words'], fault=None)
                require(exact(observed) == exact(wanted), 'Reference differs from frozen words/trap')
                report['reference'].append(dict(calls=mode, id=case['id'], observed=observed)); save()
            for opt in ('2', 's'):
                label = mode + '-O' + opt; destination, bindings = bundle(HERE / 'source.vive', entries, mode, opt, label)
                rows = consumer(destination, bindings, physical, label); report['native'] += [dict(calls=mode, optimization=opt, observed=r) for r in rows]; save()
        for entry in ('deep6', 'deep8'): require((out / ('auto-' + entry + '.vive')).read_bytes() == (out / ('shared-' + entry + '.vive')).read_bytes(), 'auto-shared Core bytes differ from explicit selection')
        destination, bindings = bundle(HERE / 'source.vive', ['deep8'], 'auto', '2', 'auto-single-deep8')
        rows = consumer(destination, bindings, [next(c for c in physical if c['entry'] == 'deep8')], 'auto-single-deep8'); report['single'] = rows; save()
        text = (HERE / 'source.vive').read_text(); require(text.count('combine(left(x),right(x))') == 1, 'mutation selector changed')
        source = out / 'wrong-actuals-source.vive'; source.write_text(text.replace('combine(left(x),right(x))', 'combine(right(x),left(x))', 1))
        api = json.loads(run('mutation-api', [ROOT / 'surface/vive', 'api', source, '--entry', 'ordered']).stdout)
        require(exact(api) == exact(report['api']['ordered']), 'wrong-actuals mutation changed public API')
        core = emit(source, 'ordered', 'auto', 'wrong-actuals'); original = next(c for c in cases if c['entry'] == 'ordered'); case = next(c for c in physical if c['entry'] == 'ordered')
        observed = observe_reference(core, original, 'mutation-reference'); destination, bindings = bundle(source, ['ordered'], 'auto', '2', 'wrong-actuals-bundle'); rows = consumer(destination, bindings, [case], 'wrong-actuals', (1,))
        require(observed['ok'] and observed['words'] != original['expected']['physical_words'] and rows[0]['ok'] and rows[0]['words'] != original['expected']['physical_words'], 'unchanged oracle missed admitted argument-swap fault')
        report['controls'].append(dict(id='admitted-argument-swap', source=identity(source), unchanged_api=True, unchanged_oracle=original, reference=observed, native=rows, native_assertion_exit=1)); save()
        require(len(report['reference']) == 12 and len(report['native']) == 24 and len(report['single']) == 1, 'incomplete call-planning gate')
        cc_logs = [json.loads(p.read_text()) for p in sorted(logs.glob('*.json'))]; require(len(cc_logs) == 6 and all(r['exit'] == 0 and r['argv'][0] == cc for r in cc_logs), 'missing/failing internal compiler command')
        report['internal_cc_commands'] = cc_logs; guard(); report.update(status='passed', original_histories=6, reference_observations=12, grouped_native=24, single_deep8_reused=1, separate_inline_refusals=4, admitted_wrong_actuals=1)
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
