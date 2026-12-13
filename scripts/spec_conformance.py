"""Execute the fresh Core fixtures and CPU clients in the compatibility manifest."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CORE = ROOT / 'core'
BIN = CORE / '.lake/build/bin'
RUST_HOST = CORE / 'tools/rust_host.py'


def version(env, *args):
    return subprocess.check_output([*args, '--version'], cwd=CORE, env=env, text=True).splitlines()[0]


def revision(manifest):
    git = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True, capture_output=True)
    return {
        'edition': manifest['edition'],
        'contract_revision': manifest['contract_revision'],
        'git_base': git.stdout.strip() if git.returncode == 0 else None,
        'reviewed_core_revision': manifest['core_reviewed_commit'],
    }


def probe_commands(lake, cursor_output):
    python = sys.executable
    return {
        'borrowed_rust_reference': [python, CORE / 'bench/optimizer/byte-equality/rust_check.py'],
        'storage_boundary_cases': [python, CORE / 'spec/storage/replay.py', ROOT],
        'named_host_results': [python, CORE / 'bench/host-results/check.py'],
        'local_export_packaging': [python, CORE / 'bench/foreign/local_exports.py'],
        'native_assembly': [python, CORE / 'tests/integration/native_assembly/check.py'],
        'slice_positions': [python, CORE / 'bench/scoped-records/slice-anchor/check.py'],
        'packed_byte_reads': [python, CORE / 'bench/byte-views/packed.py'],
        'packed_byte_writes': [python, CORE / 'bench/byte-views/packed-write.py'],
        'signed_word_operations': [python, CORE / 'bench/signed-words/check.py'],
        'ordinary_refusal_propagation': [python, CORE / 'tests/integration/source_forms/propagate.py'],
        'storage_growth': [python, CORE / 'bench/storage-growth/check.py'],
        'compaction': [python, CORE / 'bench/vector-compact/check.py', '--sanitize'],
        'cursor_vacancies': [python, CORE / 'bench/cursor-vacancy/check.py', '--sanitize', '--out', cursor_output],
        'byte_windows_reference': [lake, 'env', 'lean', '--run',
                                   'bench/byte-windows/Reference.lean', CORE / 'tests/fixtures/media/png.vive'],
        'byte_windows_native': [python, CORE / 'bench/byte-windows/native.py', '--sanitize'],
        'resident_key_reads': [python, CORE / 'bench/ordered/check_resident_key.py', '--sanitize'],
        'call_bounds': [python, CORE / 'bench/optimizer/call-bounds/check.py', '--compiler', BIN / 'nativeC'],
        'reverse_byte_maps': [python, CORE / 'bench/byte-map/reverse.py'],
        'immutable_word_fallback': [python, CORE / 'bench/optimizer/value-ranges/check_interleave.py',
                                    '--compiler', BIN / 'nativeC'],
    }


def expect(fixture, field, observed, expected):
    assert observed == expected, f"{fixture['id']} observed {observed!r} for {field} (expected {expected!r})"


class CoreChecks:
    """Share the compiler environment and runtime object across fixture runs."""

    def __init__(self, env, temporary):
        # Direct Lean probes run from the toolchain. Resolve std from the checkout under test.
        self.env = {**env, 'VIVE_LIBRARY_ROOT': str(ROOT)}
        self.temporary = temporary
        self.cc = [env.get('CC', 'cc'), '-std=c11', '-O2', '-pthread', '-Iruntime']
        self.runtime = temporary / 'runtime.o'

    def run(self, args, expected=0, diagnostic=None):
        command_env = self.env
        if args[0] == sys.executable:
            # Each declared Python fixture may import helpers beside its runner.
            paths = [str(Path(args[1]).parent), *filter(None, self.env.get('PYTHONPATH', '').split(os.pathsep))]
            command_env = {**self.env, 'PYTHONPATH': os.pathsep.join(paths)}
        command = [str(arg) for arg in args]
        p = subprocess.run(command, cwd=CORE, env=command_env, capture_output=True, text=True, timeout=90)
        assert p.returncode == expected, (
            f'{shlex.join(command)} exited {p.returncode}, expected {expected}\n{p.stdout[-1000:]}\n{p.stderr[-2000:]}'
        )
        if diagnostic:
            assert diagnostic in p.stderr, f'{shlex.join(command)} did not report {diagnostic!r}\n{p.stderr}'
        return p.stdout

    def check_owning_fixture(self, fixture, status):
        with tempfile.TemporaryDirectory(prefix='vive-owning-spec-') as temporary:
            temporary = Path(temporary)
            metadata = temporary / 'host-metadata.txt'
            metadata.write_text('')
            output = temporary / 'generated'
            self.run([BIN / 'nativeOwn', ROOT / fixture['path'], ROOT / fixture['api'], metadata, output],
                     status, fixture.get('diagnostic'))
            if status:
                assert not output.exists(), f"{fixture['id']} published artifacts after refusal"

    def check_fixture(self, fixture):
        path = os.path.relpath(ROOT / fixture['path'], CORE)
        status = 1 if fixture['kind'] == 'negative' else 0
        if fixture['profile'] == 'rust-host':
            out = self.run([RUST_HOST, 'export', path, fixture['procedure']], status, fixture.get('diagnostic'))
            if status:
                assert not out, f"{fixture['id']} emitted Rust after refusal"
        elif fixture['profile'] == 'c-host':
            out = self.run([BIN / 'nativeC', 'export', path, fixture['procedure'], fixture['symbol'],
                            *fixture.get('options', [])], status, fixture.get('diagnostic'))
            if status:
                assert not out, f"{fixture['id']} emitted C after refusal"
        elif fixture['profile'] == 'owning-rust-host':
            self.check_owning_fixture(fixture, status)
        else:
            self.run([BIN / 'vive', fixture['check'], path], status, fixture.get('diagnostic'))
            if fixture.get('run'):
                data = json.loads(self.run([BIN / 'vive', 'run', path]))
                expect(fixture, 'Reference status', data['status'], 'ok')
                if 'expected_word' in fixture:
                    words = [row['word'] for row in data['rows'] if row['word'] is not None]
                    expect(fixture, 'Reference words', words, [fixture['expected_word']])
                if 'expected_result' in fixture:
                    expect(fixture, 'Reference result', data['result'], fixture['expected_result'])
                if 'expected_saved' in fixture:
                    saved = [n for row in data['rows'] for n in row['saved']]
                    expect(fixture, 'Reference saved values', saved, fixture['expected_saved'])
        return {'id': fixture['id'], 'profile': fixture['profile'], 'outcome': 'passed', 'expected': fixture['kind']}

    def check_storage(self, fixture):
        with tempfile.TemporaryDirectory(dir=self.temporary) as work:
            c = Path(work) / 'example.c'
            c.write_text(self.run([BIN / 'nativeC', ROOT / fixture['path']]))
            exe = Path(work) / 'example'
            self.run([*self.cc, c, self.runtime, '-lm', '-o', exe])
            expect(fixture, 'native output', self.run([exe]).strip(), str(fixture['expected_result']))
            return Path(fixture['path']).stem

    def submit_fixtures(self, pool, storage, fixtures):
        if storage:
            self.run([*self.cc, '-c', 'runtime/runtime.c', '-o', self.runtime])
        return pool.map(self.check_storage, storage), pool.map(self.check_fixture, fixtures)

    def check_sum(self):
        source = self.temporary / 'sum.vive'
        template = (CORE / 'spec/examples/sum.vive').read_text()
        inputs = [*range(22), 2**64-1]
        for n in inputs:
            source.write_text(template.replace('set n 20', f'set n {n}'))
            data = json.loads(self.run([BIN / 'vive', 'run', source]))
            assert data['status'] == ('ok' if n <= 20 else 'err'), n
            if n <= 20:
                words = [row['word'] for row in data['rows'] if row['word'] is not None]
                assert words == [n*(n+1)//2], (n, words)
        return inputs

    def check_rust_hosts(self):
        point = '''
struct Point { value: u64 }
struct Binding;
impl Host for Binding {
    type Point = Point;
    fn point_value<'call>(p: &'call Point) -> u64 { p.value }
}
fn main() {
    for n in [0, 1, 42, u64::MAX] {
        let p = Point { value: n };
        assert_eq!(evaluate::<Binding>(&p), (true, n));
    }
}
'''
        fields = '''
fn main() {
    let bytes = [0xaa, 1, 2, 0x80, 0xfe, 0xff, 0x7f];
    assert_eq!(evaluate(&bytes, 1), Some((0x010280feff7f, 0x7ffffe800201)));
    assert_eq!(evaluate(&bytes[..6], 1), None);
    assert_eq!(evaluate(&bytes, u64::MAX), None);
}
'''
        rust = self.temporary / 'host.rs'
        exe = self.temporary / 'host'
        for path, entry, client in [('host.vive', 'read_point', point), ('borrowed-fields.vive', 'field_pair', fields)]:
            module = self.run([RUST_HOST, 'export', f'spec/examples/{path}', entry])
            rust.write_text(module + client)
            self.run([RUST_HOST, 'rustc', '--edition=2021', '-O', rust, '-o', exe])
            self.run([exe])

    def check_foreign(self):
        temporary = self.temporary
        compiler = self.env['CC']
        foreign_client = CORE / 'examples/resource/read-cursors.vive'
        foreign_provider = CORE / 'examples/resource/cursor.vive'
        foreign_export = [BIN / 'nativeC', 'export', foreign_client, 'walk_pair', 'vive_walk_pair']
        for flags in ([], ['--trust-foreign-module', foreign_client]):
            assert not self.run(foreign_export + flags, 1, 'requires host trust for declaring module')
        foreign_c = temporary / 'foreign.c'
        foreign_c.write_text(self.run(foreign_export + ['--trust-foreign-module', foreign_provider]))
        self.run([compiler, '-std=c11', '-O2', '-Iruntime', '-c', foreign_c, '-o', temporary / 'foreign.o'])
        mixed_source = CORE / 'bench/foreign/writebacks.vive'
        output_roots = ['ordinary_outputs', 'recorded_outputs']
        entries = [name for root in output_roots for name in (root, 'vive_' + root)]
        self.run([BIN / 'nativeC', 'export-many', mixed_source, temporary, *entries,
                  '--trust-foreign-module', mixed_source])
        units = [temporary / ('vive_' + root + '.c') for root in output_roots]
        mixed_exe = temporary / 'mixed-outputs'
        self.run([compiler, '-std=c11', '-O2', '-Iruntime', '-I', temporary, *units,
                  CORE / 'bench/foreign/writebacks.c', '-o', mixed_exe])
        self.run([mixed_exe])
        self.run([BIN / 'nativeC', 'reference', foreign_client, 'walk_pair', 0, 2, 1, 2], 1,
                 'reference execution does not support trusted foreign leaf')


def native_storage(fixtures):
    return [f for f in fixtures if f['profile'] == 'storage' and f['check'] == 'check-exe' and f.get('run')]


def build_core(lake, env, targets):
    lean = version(env, lake, 'env', 'lean')
    expected = (CORE / 'lean-toolchain').read_text().strip().split(':v')[-1]
    assert f'version {expected},' in lean, 'Core conformance must use its pinned Lean toolchain'
    build = subprocess.run([lake, 'build', *targets], cwd=CORE, env=env, timeout=1200,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if build.returncode:
        print(build.stdout, file=sys.stderr, end='')
        build.check_returncode()
    compiler = env.get('CC') or shutil.which('cc') or shutil.which('clang')
    if compiler:
        env['CC'] = compiler
    return lean


def named_cases(manifest, section, names):
    by_id = {case['id']: case for case in manifest[section]}
    try:
        return [by_id[name] for name in names]
    except KeyError as error:
        kind = 'fixture' if section == 'fixtures' else 'CPU client'
        raise ValueError(f'Unknown {kind} {error}. See {section} in docs/spec/compatibility.json.') from error


def replay_fixtures(manifest, names, lake, env):
    """Replay just the named fixtures, without publishing a conformance report."""
    fixtures = named_cases(manifest, 'fixtures', names)
    storage = native_storage(fixtures)
    exports = {'rust-host': 'nativeC', 'c-host': 'nativeC', 'owning-rust-host': 'nativeOwn'}
    targets = {exports.get(f['profile'], 'vive') for f in fixtures}
    if storage:
        targets.add('nativeC')
    build_core(lake, env, sorted(targets))
    with tempfile.TemporaryDirectory(prefix='vive-fixtures-') as work, ThreadPoolExecutor() as pool:
        clients = CoreChecks(env, Path(work))
        native, checked = clients.submit_fixtures(pool, storage, fixtures)
        executed = {fixture['id'] for fixture, _ in zip(storage, native)}
        for case in checked:
            extra = ', native storage' if case['id'] in executed else ''
            print(f"{case['id']} passed ({case['expected']}{extra})")


def conformance(manifest, lake, env):
    lean_version = build_core(lake, env, ['vive', 'nativeC', 'nativeOwn', 'declarations'])
    compiler = env.get('CC')
    rustc = shutil.which('rustc')
    assert compiler and rustc, 'native conformance needs a C compiler and rustc; no skipped pass'
    storage = native_storage(manifest['fixtures'])
    with tempfile.TemporaryDirectory(prefix='vive-spec-') as temporary, ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
        temporary = Path(temporary)
        cursor_output = (temporary / 'cursor-vacancy').resolve()
        clients = CoreChecks(env, temporary)
        probes = probe_commands(lake, cursor_output)
        probe_outputs = pool.map(clients.run, probes.values())
        storage_results, fixture_results = clients.submit_fixtures(pool, storage, manifest['fixtures'])
        oracle_cases = clients.check_sum()
        clients.check_rust_hosts()
        clients.check_foreign()
        versions = {'lean': lean_version, 'c': version(env, compiler), 'rust': version(env, rustc)}
        results = list(fixture_results)
        examples = list(storage_results)
        outputs = {key: value.strip() for key, value in zip(probes, probe_outputs)}
        word_inputs = outputs.pop('immutable_word_fallback')
        outputs['cursor_vacancies'] = outputs['cursor_vacancies'].removesuffix(f'; artifacts: {cursor_output}')
    report = {'schema_version': 1, **revision(manifest), 'passed': True,
              'fixture_paths': [fixture['path'] for fixture in manifest['fixtures']],
              'fixtures': results, 'bounded_sum_oracle_inputs': oracle_cases,
              'native_storage_examples': examples,
              'native_rust_host_inputs': ['0', '1', '42', 'u64::MAX'], 'toolchains': versions,
              'borrowed_rust_fields': 'both six-byte orders, declaration-order tuple, short slice and maximal offset',
              **outputs,
              'storage_boundary_cases': {'scalar': 1, 'maps': 15, 'reborrows': 2, 'native_host_admission': 4},
              'named_host_results': 'reference and native: result order, refusal/fault publication, result/view aliases and empty ranges',
              'signed_word_operations': 'native and forced unsigned comparisons, 240 reference cases and invalid-width rejection',
              'ordinary_refusal_propagation': 'four reference/native outcomes, allocation/disposal counts and four source-located rejection controls',
              'foreign_admission': 'default and importing-entry grants rejected; declaring-module grant and C object compilation passed; reference execution rejected',
              'foreign_output_selection': 'native mixed true/false provider outcomes preserve original formal positions and publish the selected outputs',
              'immutable_word_fallback': word_inputs,
              'limitations': ['Hand-authored Core counterpart in this harness; automatic scalar Surface conformance has a separate report.', 'Selected fixture/native outcomes; no new proof audit or general native correctness result.', 'Unique explicit frame layouts do not establish nominal custody or terminal-action enforcement.', 'Traversal Plan API is not exercised by this harness; general foreign provider behavior is not established.']}
    output = Path(os.environ.get("VIVE_SPEC_RESULTS", ROOT / "docs/spec/results")) / "conformance.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + '\n')
    print(f'Core checks pass: {len(results)} positive/rejection fixtures, {len(oracle_cases)} bounded oracle inputs, {len(storage)} native storage programs and four native Rust-host inputs. Surface scalar integration has a separate report.')
    return report


def build_clients(cases, lake, env):
    sys.path.insert(0, str(ROOT))
    from core.tests.run import SUITES, use_built_reader

    paths = {ROOT / case['path'] for case in cases}
    targets = set()
    if any(case.get('unittest') for case in cases):
        targets.update(('surfaceCompiler', 'declarations', 'vive', 'nativeC', 'packageCore'))
    for suite in SUITES.values():
        for client in suite:
            if paths.intersection(client.files):
                targets.update(client.targets)
    if targets:
        subprocess.run([lake, 'build', *sorted(targets)], cwd=CORE, env=env, check=True)
        use_built_reader(targets, env)


def run_clients(cases, env):
    def run_client(case):
        path = case['path']
        command = [sys.executable, path]
        if case.get('unittest'):
            command = [sys.executable, '-m', 'unittest', path[:-3].replace('/', '.')]
        proc = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True)
        print(f"{case['id']} exited {proc.returncode}", flush=True)
        return dict(id=case['id'], command=command, status=proc.returncode,
                    stdout=proc.stdout, stderr=proc.stderr)

    with ThreadPoolExecutor() as workers:
        return list(workers.map(run_client, cases))


def replay_clients(manifest, names, lake, env):
    """Replay named CPU clients without writing a partial release report."""
    cases = named_cases(manifest, 'cpu_conformance', names)
    build_clients(cases, lake, env)
    failed = [row for row in run_clients(cases, env) if row['status']]
    if failed:
        for row in failed:
            print(f"{row['id']} output\n{row['stdout']}{row['stderr']}", file=sys.stderr)
        raise ValueError("CPU clients failed: " + ", ".join(row['id'] for row in failed))


def cpu_conformance(manifest, destination, lake, env):
    """Run all maintained CPU clients and retain their actual exit codes."""
    cases = manifest['cpu_conformance']
    build_clients(cases, lake, env)
    report = {**revision(manifest), 'platform': platform.platform()}
    report['toolchains'] = {
        'lean': version(env, lake, 'env', 'lean'),
        'cc': version(env, env.get('CC', 'cc')),
        'rust': version(env, 'rustc'),
    }

    if (ROOT/'revision').is_file():
        report['archive_revision'] = (ROOT/'revision').read_text().strip()
    report['cases'] = run_clients(cases, env)
    failed = [case['id'] for case in report['cases'] if case['status']]
    report['passed'] = not failed
    destination.write_text(json.dumps(report, indent=2)+'\n')
    if failed:
        raise ValueError(f"CPU conformance failed for {', '.join(failed)}. See {destination}")
