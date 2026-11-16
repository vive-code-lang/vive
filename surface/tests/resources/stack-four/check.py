"""Four-owner callable Source/Core/reference/native gate over frozen histories."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
REFERENCE = ROOT / 'surface/tests/results/Reference.lean'
sys.path.insert(0, str(ROOT))
from surface.tools.provider_snapshot import decode


def require(value, message):
    if not value:
        raise ValueError(message)


def identity(path):
    info = path.stat()
    return dict(bytes=info.st_size, allocated_bytes=info.st_blocks * 512,
                mode=stat.S_IMODE(info.st_mode), sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def stat_identity(path):
    info = path.stat()
    return dict(bytes=info.st_size, mtime_ns=info.st_mtime_ns, inode=info.st_ino, device=info.st_dev)


def guarded_identity(path):
    before = stat_identity(path)
    result = dict(identity(path), stat=before)
    require(stat_identity(path) == before, f'input changed while hashing: {path}')
    return result


def lean_imports(text):
    """Read header imports, ignoring line and nested block comments."""
    depth = 0
    for line in text.splitlines():
        code, i = '', 0
        while i < len(line):
            if line.startswith('/-', i): depth += 1; i += 2
            elif depth and line.startswith('-/', i): depth -= 1; i += 2
            elif not depth and line.startswith('--', i): break
            elif depth: i += 1
            else: code += line[i]; i += 1
        code = code.strip()
        if not code: continue
        if code == 'prelude': continue
        if not code.startswith('import '): break
        names = code.split()[1:]
        require(all(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*', n) for n in names),
                'unsupported Lean import header')
        yield from names


def source_io_package(core):
    """Resolve the one explicitly supported local native Lake dependency."""
    config = core / 'lakefile.toml'
    dependencies = tomllib.loads(config.read_text()).get('require', [])
    matches = [d for d in dependencies if d.get('name') == 'viveSourceIO']
    require(len(matches) == 1 and matches[0].get('path') == 'runtime/source_io',
            'unsupported or missing local viveSourceIO package declaration')
    return core / 'runtime/source_io'


def lean_native_dependencies(modules, core=CORE):
    """Additional native inputs to hash/guard; these are not Lean artifacts.

    Callers must explicitly include these paths in their before/after identities
    and per-command stat guards. The closure inventory alone does not do so.
    """
    if 'ViveSourceIO' not in modules:
        return []
    package = source_io_package(core)
    require(modules['ViveSourceIO']['source'] == package / 'ViveSourceIO.lean',
            'unexpected ViveSourceIO module source')
    library = 'libViveSourceIO.dylib' if sys.platform == 'darwin' else 'libViveSourceIO.so'
    paths = [core / 'lakefile.toml', package / 'lakefile.lean', package / 'regular.c',
             package / '.lake/build/lib' / library]
    for path in paths:
        require(path.is_file(), f'missing required Lean native dependency: {path}; refresh tools separately')
    return paths


def lean_project_closure(reader=REFERENCE, core=CORE):
    """Inventory source-declared imports, not an attestation of compiled freshness."""
    roots = list(lean_imports(reader.read_text()))
    pending, modules, sdk = list(roots), {}, set()
    while pending:
        name = pending.pop()
        if name in modules or name in sdk: continue
        relative = Path(*name.split('.'))
        package = source_io_package(core) if name == 'ViveSourceIO' else core
        source = (package / relative).with_suffix('.lean')
        if not source.is_file():
            require(any(name == prefix or name.startswith(prefix + '.') for prefix in ('Init', 'Lean', 'Std')),
                    f'missing project Lean import source or unsupported SDK boundary: {name}')
            sdk.add(name); continue
        artifact = (package / '.lake/build/lib/lean' / relative).with_suffix('.olean')
        require(artifact.is_file(), f'missing project Lean import artifact: {artifact}; refresh tools separately')
        imports = list(lean_imports(source.read_text()))
        modules[name] = dict(source=source, artifact=artifact, imports=imports)
        pending.extend(imports)
    require({'Vive.Core.Run', 'Vive.Compiler.Load'} <= modules.keys(), 'reader project roots changed')
    return roots, dict(sorted(modules.items())), sorted(sdk)


def public_shape(interface):
    """Compare ordinary provider declarations, without inventing effect facts."""
    keys = ('name', 'params', 'keyParams', 'orderParams', 'formals')
    return dict(procedures=sorted(({k: p[k] for k in keys} for p in interface['procedures']), key=lambda p: p['name']),
                nominals=interface['nominals'])


def expected_reference(case):
    return dict(inputs=case['inputs'], ok=case['expected']['status'] == 'returned',
                words=case['expected']['words'], fault=None)


def native_projection(observed, case, sentinels):
    expected = case['expected']
    require(set(observed) == set(expected) | {'raw_words'}, 'unexpected native observer fields')
    require(observed['raw_words'] == (expected['words'] if expected['status'] == 'returned' else sentinels),
            'raw output words/sentinels changed')
    return {key: observed[key] for key in expected}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD')
    require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    cc, readelf = shutil.which(args.cc), shutil.which('readelf')
    require(cc is not None and args.lake.is_absolute(), 'require C compiler and absolute pinned Lake')
    cc = str(Path(cc).absolute())
    freezes = [('145c1ed6a', HERE / name) for name in ('program.vive', 'CASES.json', 'ENTRY-GUARDS.json', 'library.vive', 'PROVIDER.json')]
    freezes += [('77ee6d3a2', HERE / name) for name in ('CONTRACT.md', 'ADOPTION.json', 'NEIGHBORS.json', 'MUTATIONS.json')]
    freezes += [('188b50db0', p) for folder in ('negative', 'controls') for p in sorted((HERE / folder).glob('*.vive'))]
    freezes += [('e0c564168', HERE / 'two-owner-call-provider.vive')]
    for revision, path in freezes:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    implementation = [HERE / name for name in ('model.py', 'observer.c', 'CALLER.h', 'PROVIDERS.h')]
    neighbors = json.loads((HERE / 'NEIGHBORS.json').read_text())
    providers = {HERE / row['provider'] for row in neighbors['negative'] + neighbors['positive_controls']}
    old = HERE.parent / 'nested'
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in freezes] + implementation + list(providers) + list((CORE / 'runtime').glob('*.h'))
    guarded += [Path(__file__), REFERENCE, ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE', old / 'library.vive', old / 'rejections.json']
    lean_roots, lean_modules, sdk_imports = lean_project_closure()
    guarded += [row['source'] for row in lean_modules.values()] + [CORE / 'lean-toolchain']
    identities = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}
    lean_artifacts = {name: dict(path=str(row['artifact']), resolved_path=str(row['artifact'].resolve()),
        **guarded_identity(row['artifact'])) for name, row in lean_modules.items()}
    require(not git('status', '--porcelain', '--', *identities), 'guarded inputs must be committed and clean')
    tools = {n: CORE / '.lake/build/bin' / n for n in ('vive', 'nativeC', 'declarations')}
    tools.update(cc=Path(cc), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    if readelf: tools['readelf'] = Path(readelf)
    tool_ids = {name: dict(path=str(path), **guarded_identity(path)) for name, path in tools.items()}
    frozen = json.loads((HERE / 'CASES.json').read_text()); normal = frozen['cases']
    entry_guards = json.loads((HERE / 'ENTRY-GUARDS.json').read_text())['cases']
    require(len(normal) == 29 and len(entry_guards) == 2 and len(neighbors['negative']) == 8 and len(neighbors['positive_controls']) == 2, 'require frozen cohort counts')
    selected = [*normal, *entry_guards]; sentinels = frozen['output_contract']['trap_output_sentinels']
    spec = importlib.util.spec_from_file_location('stack_four_provider_model', HERE / 'model.py')
    model = importlib.util.module_from_spec(spec); spec.loader.exec_module(model)
    report = dict(status='running', revision=head, inputs=identities, tools=tool_ids, commands=[], provider_models=[], reference=[], native=[], admission=[], controls=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in freezes],
        implementation=[dict(path=str(p.relative_to(ROOT)), git_revision=head, blob=git('rev-parse', f'{head}:{p.relative_to(ROOT)}')) for p in implementation],
        core_tool_build_provenance='UNKNOWN: exact prebuilt tool bytes; no matching/fresh Core build claim',
        lean_import_closure=dict(roots=lean_roots, modules={name: dict(source=str(row['source'].relative_to(ROOT)), imports=row['imports']) for name, row in lean_modules.items()},
            artifacts_before=lean_artifacts, sdk_import_boundaries=sdk_imports,
            scope='Recursive project source header imports resolved under core/.lake/build/lib/lean. Hashes before/after; stat identity guards per command. Metadata only; no .lake cache bundled or automatically rebuilt.',
            limits='Source-declared import inventory assumes the ordinary project search path; it does not certify artifact/source consistency or dynamic/plugin imports. Standard Lean SDK modules are a separate pinned toolchain/version boundary, not hashed transitively.'),
        cohorts='29 original manual histories; two additive raw entry-domain guards. Repeated inline/shared and O0/O2 runs are not new histories. Source admission controls and admitted read-order mutation are separate.',
        baseline='Original Core12-procedure check0 and cap2 third-owner S_RESOURCE2 retained at /tmp/vive-owner-stack-baseline-408.json.',
        reference_boundary='Existing multiword runHostObserved reader receives raw uint64 inputs, including4/64, without Source --inputs specialization. Pure provider depends only on case.provider; no file/event/count claims.',
        native_boundary='Actual four temporary files/callbacks. Force-included CALLER.h and PROVIDERS.h are authored reviewed ABI test contracts, not Core-generated callback headers. Explicit trust names only frozen library.vive.',
        limits='Bounded explicit using keep and modeled Surface guards; no pending-duty/count/public-owner/borrowing grant, arbitrary foreign fault/cancellation theorem, performance or whole-agent claim.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(stat_identity(ROOT / name) == value['stat'] for name, value in identities.items()), 'guarded input stat changed')
        require(all(stat_identity(tools[n]) == value['stat'] for n, value in tool_ids.items()), 'tool stat changed')
        require(all(stat_identity(lean_modules[n]['artifact']) == value['stat'] for n, value in lean_artifacts.items()), 'project Lean artifact stat changed')
    environment = dict(os.environ, PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
    def run(label, argv, expected=(0,), cwd=CORE):
        guard(); argv = list(map(str, argv))
        try: result = subprocess.run(argv, cwd=cwd, env=environment, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
        report['commands'].append(dict(label=label, argv=argv, cwd=str(cwd), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(result.returncode in expected, f'{label} exited {result.returncode}: {result.stderr}')
        guard(); return result
    def snapshot(label, provider):
        captured = decode(provider, json.loads(run(label, [tools['declarations'], '--snapshot', provider]).stdout))
        return captured
    def source_check(label, source, provider, expected=(0,), diagnostic=None):
        result = run(label, [ROOT / 'surface/vive', 'check', source, '--core-library', provider, '--core-query', 'compiled', '--lake', args.lake], expected)
        if diagnostic:
            require(json.loads(result.stderr)['diagnostic']['code'] == diagnostic, f'{label}: wrong rejection cause')
        else:
            require(json.loads(result.stdout)['status'] == 'checked', f'{label}: missing checked Source summary')
        report['admission'].append(dict(id=label, exit=result.returncode, diagnostic=diagnostic, runtime=False)); save()
    def emit(label, source, provider, entry, calls, destination):
        run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', entry,
            '--export-name', 'stack408_' + entry, '--calls', calls, '--core-library', provider,
            '--core-query', 'compiled', '--lake', args.lake, '--output', destination])
        run(label + '-core', [tools['vive'], 'check', destination])
        return destination
    def native_exports(label, source, calls):
        directory = out / label; directory.mkdir()
        for entry in ('run3', 'run4'):
            emit(label + '-' + entry, source, HERE / 'library.vive', entry, calls, directory / (entry + '.vive'))
        combined = directory / 'all.vive'; combined.write_text('import run3.vive\nimport run4.vive\n')
        run(label + '-combined-core', [tools['vive'], 'check', combined])
        exports = directory / 'exports'
        run(label + '-native-export', [tools['nativeC'], 'export-many', combined, exports,
            'stack408_run3', 'vive_stack408_run3', 'stack408_run4', 'vive_stack408_run4',
            '--trust-foreign-module', HERE / 'library.vive'])
        report.setdefault('native_exports', []).append(dict(label=label,
            authored_abi_headers=['CALLER.h', 'PROVIDERS.h'], generated_provider_headers=[p.name for p in exports.glob('*.providers.h')],
            files={str(p.relative_to(out)): identity(p) for p in directory.rglob('*') if p.is_file()})); save()
        return exports
    def compile_observer(label, exports, opt):
        binary = out / (label + '.bin')
        run(label + '-cc', [cc, '-std=c11', '-O' + opt, '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration',
            '-I', CORE / 'runtime', '-include', HERE / 'PROVIDERS.h', '-include', HERE / 'CALLER.h',
            exports / 'vive_stack408_run3.c', exports / 'vive_stack408_run4.c', HERE / 'observer.c', '-o', binary])
        report.setdefault('native_binaries', []).append(dict(label=label, **identity(binary)))
        if readelf: run(label + '-dependencies', [readelf, '-d', binary])
        save(); return binary
    def observe(label, binary, case):
        controls = model.native_args(case['provider'])
        require(len(controls) == 28, 'require28 provider-only decimal controls')
        return json.loads(run(label, [binary, case['entry'][-1], *case['inputs'], *controls]).stdout)
    model_cache, client_cache = {}, {}
    native_interface = None
    def reference_case(case, calls, *, source=HERE / 'program.vive', treatment='normal'):
        raw = json.dumps(case['provider'], sort_keys=True, separators=(',', ':')).encode()
        key = hashlib.sha256(raw).hexdigest()
        if key not in model_cache:
            directory = out / 'models' / key; directory.mkdir(parents=True)
            provider = directory / 'library.vive'; provider.write_text(model.core(case['provider']))
            run('model-' + key[:12] + '-core', [tools['vive'], 'check', provider])
            captured = snapshot('model-' + key[:12] + '-declarations', provider)
            require(public_shape(captured.interface) == public_shape(native_interface), 'pure model changed public provider call shapes')
            model_cache[key] = provider
            report['provider_models'].append(dict(provider_input_sha256=key, inputs=case['provider'], path=str(provider.relative_to(out)),
                file=identity(provider), public_interface=captured.interface, revision=captured.revision, scope='values/custody only; no physical events')); save()
        cache_key = (key, case['entry'], calls, str(source))
        if cache_key not in client_cache:
            directory = model_cache[key].parent
            client = directory / (treatment + '-' + calls + '-' + case['entry'] + '.vive')
            emit('model-' + treatment + '-' + calls + '-' + case['id'], source, model_cache[key], case['entry'], calls, client)
            client_cache[cache_key] = client
        client = client_cache[cache_key]
        observed = json.loads(run('reference-' + treatment + '-' + calls + '-' + case['id'],
            [args.lake, 'env', 'lean', '--run', REFERENCE, client, 'stack408_' + case['entry'], ','.join(map(str, case['inputs']))]).stdout)
        require(observed == expected_reference(case), f'{case["id"]}: reference disagrees with frozen words/trap')
        return dict(id=case['id'], calls=calls, cohort=case['cohort'], observed=observed, expected=expected_reference(case),
                    client=str(client.relative_to(out)), client_file=identity(client))
    save()
    try:
        for name in identities:
            target = out / 'captured' / name; target.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, target)
        run('cc-version', [cc, '--version'])
        report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip(); save()
        run('native-library-core', [tools['vive'], 'check', HERE / 'library.vive'])
        native_authority = snapshot('native-library-declarations', HERE / 'library.vive'); native_interface = native_authority.interface
        require({p['name'] for p in native_interface['procedures']} == {'open_a', 'open_b', 'open_c', 'open_d', 'read', 'finish'}, 'unexpected public native provider procedures')
        report['native_provider'] = dict(revision=native_authority.revision, interface=native_interface, sources=[n for n, _ in native_authority.sources]); save()
        for row in neighbors['negative']:
            run(row['id'] + '-provider-core', [tools['vive'], 'check', HERE / row['provider']])
            source_check(row['id'], HERE / row['source'], HERE / row['provider'], (2,), row['expected_diagnostic'])
        for row in neighbors['positive_controls']:
            source_check(row['id'], HERE / row['source'], HERE / row['provider'])
        adoption = json.loads((HERE / 'ADOPTION.json').read_text())['adoptions']
        require(len(adoption) == 1, 'require exact historical third-owner adoption')
        historical = json.loads((old / 'rejections.json').read_text())['cases']
        adopted = adoption[0]['original_case']
        require(len(historical) == 12 and adopted == next(c for c in historical if c['id'] == adopted['id']), 'historical refusal actor changed')
        directory = out / 'admission'; directory.mkdir()
        path = directory / 'adopted-third.vive'; path.write_text(adopted['source'])
        source_check('adopted-historical-third', path, old / 'library.vive')
        report['adoption'] = dict(record=adoption[0], accepted_source_only=True, old_observer_executed=False); save()
        for row in historical:
            if row['id'] == adopted['id']: continue
            path = directory / (row['id'] + '.vive'); path.write_text(row['source'])
            source_check('retained-old-' + row['id'], path, old / 'library.vive', (2,), row['diagnostic'])
        for calls in ('inline', 'shared'):
            exports = native_exports('native-' + calls, HERE / 'program.vive', calls)
            for case in selected:
                report['reference'].append(reference_case(case, calls)); save()
            for opt in ('0', '2'):
                label = calls + '-O' + opt; binary = compile_observer(label, exports, opt)
                for case in selected:
                    observed = observe(label + '-' + case['id'], binary, case)
                    require(native_projection(observed, case, sentinels) == case['expected'], f'{case["id"]}: actual native values/events/custody differ')
                    report['native'].append(dict(id=case['id'], calls=calls, optimization=opt, cohort=case['cohort'], observed=observed)); save()
        mutations = json.loads((HERE / 'MUTATIONS.json').read_text())['cases']
        require(len(mutations) == 1, 'require separate frozen read-order mutation')
        mutation = mutations[0]; case = next(c for c in normal if c['id'] == mutation['case'])
        original = (HERE / mutation['source']).read_text(); marker = mutation['replace']
        require(mutation['count'] == 1 and original.index('pub run4') < original.index(marker) < original.index('pub run3'), 'mutation must select first run4 read pair')
        mutant = out / 'swap-first-two-reads.vive'; mutant.write_text(original.replace(marker, mutation['with_source'], mutation['count']))
        source_check('mutation-source-admission', mutant, HERE / 'library.vive')
        exports = native_exports('mutation-native', mutant, 'inline'); binary = compile_observer('mutation-O2', exports, '2')
        observed = observe('mutation-observe', binary, case); projection = native_projection(observed, case, sentinels)
        differences = [key for key in case['expected'] if projection[key] != case['expected'][key]]
        require(differences == ['events'] and observed['words'] == mutation['expected_words_unchanged'] and
                observed['events'][4].startswith('read:B:') and observed['events'][5].startswith('read:A:'), 'admitted read-order mutation was not independently detected')
        reference = reference_case(case, 'inline', source=mutant, treatment='mutation')
        report['controls'].append(dict(id=mutation['id'], admitted=True, native=observed, mismatching_original_fields=differences,
            original_expected=case['expected'], reference=reference, public_words_unchanged=True, original_oracle_unchanged=True,
            reference_limit='Pure value/custody reference still matches; native ordered-event oracle detects wrong policy')); save()
        guard(); report.update(status='passed', original_manual_histories=29, additive_entry_guard_histories=2,
            original_reference_observations=58, additive_reference_observations=4,
            original_native_observations=116, additive_native_observations=8,
            mutation_native_observations=1, mutation_reference_observations=1,
            source_negative_controls=8, source_positive_controls=2, adopted_source_actor=1, retained_historical_refusals=11)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        # Hash exactly this project closure again, including on a failed run.
        prior_pass = report['status'] == 'passed'
        closing_error = None
        try:
            final_inputs = {name: guarded_identity(ROOT / name) for name in identities}
            final_tools = {name: guarded_identity(path) for name, path in tools.items()}
            final_lean = {name: guarded_identity(row['artifact']) for name, row in lean_modules.items()}
            report['final_input_identities'] = final_inputs
            report['final_tool_identities'] = final_tools
            report['lean_import_closure']['artifacts_after'] = final_lean
            require(final_inputs == identities, 'guarded input bytes/stat changed')
            require(all(value == {k: v for k, v in tool_ids[name].items() if k != 'path'} for name, value in final_tools.items()), 'tool bytes/stat changed')
            require(all(value == {k: v for k, v in lean_artifacts[name].items() if k not in ('path', 'resolved_path')} for name, value in final_lean.items()), 'project Lean artifact bytes/stat changed')
        except BaseException as error:
            closing_error = error
            report.update(status='failed', final_guard_error=repr(error))
        # Each compiler and consumer subprocess has exited before owned ELF retirement.
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
                if elf: report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        report['retired_logical_bytes'] = sum(row['bytes'] for row in report['retired_binaries'])
        report['retired_allocated_bytes'] = sum(row['allocated_bytes'] for row in report['retired_binaries']); save()
        if prior_pass and closing_error is not None: raise closing_error
    print('PASS:29 original+2 additive histories;62 reference/124 native observations; separate admitted event-order fault detected')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
