"""Paired optional compact ELF layout:16 bundles,24 reused success/4 false calls."""
import argparse
import importlib.util
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'


def require(value, message):
    if not value:
        raise ValueError(message)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def exact(value): return json.dumps(value, sort_keys=True, separators=(',', ':'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path); parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True); parser.add_argument('--cc', default='cc')
    parser.add_argument('--component-evidence', type=Path, default=Path('/tmp/vive-compact-layout-dev-424'))
    args = parser.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    def git(*argv): return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    config, packet, plan = [json.loads((HERE / n).read_text()) for n in ('SOURCES.json', 'CASES.json', 'PLAN.json')]
    prior = ROOT / 'surface/tests/build/auto-copyable/check.py'; stack = ROOT / 'surface/tests/resources/stack-four/check.py'; record = ROOT / 'surface/tests/records/native/check.py'
    pins = [('82015fcd6', HERE / n) for n in ('SOURCES.json', 'CASES.json', 'PLAN.json', 'CONTRACT.md')]
    pins += [(r['revision'], ROOT / r['path']) for r in config['pins']] + [('948344a7d', record), ('3bb5b8990', stack)]
    for revision, path in pins:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen bytes differ: {path}')
    helper, reuse, elf = load('compact_guard', stack), load('compact_value', record), load('compact_elf', HERE / 'elf_observation.py')
    identity, guarded_identity, stat_identity, word = helper.identity, helper.guarded_identity, helper.stat_identity, reuse.word
    cases, failure = packet['success_rows'], packet['separate_failure_reuse']; require(len(cases) == 6 and len(config['groups']) == 4, 'frozen cohort changed')
    for case in [*cases, failure]:
        path, name = case['reused_from'].split('#'); original = next(r for r in json.loads((ROOT / path).read_text())['cases'] if r['id'] == name)
        require(exact(case['physical_inputs']) == exact(original['physical_inputs']) and exact(case['expected']) == exact(original['expected']), 'literal oracle changed')
    roots, modules, sdk = helper.lean_project_closure(); require(len(modules) == 161, 'review changed actual import closure')
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in pins] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
    guarded += [Path(__file__), HERE / 'elf_observation.py', prior, helper.REFERENCE, CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    inputs = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}; require(not git('status', '--porcelain', '--', *inputs), 'guarded inputs must be committed and clean')
    artifacts = {n: dict(path=str(v['artifact']), **guarded_identity(v['artifact'])) for n, v in modules.items()}
    tools = {n: CORE / '.lake/build/bin' / n for n in ('vive', 'nativeC')}
    for name, command in [('cc', args.cc), ('readelf', 'readelf'), ('pacman', '/usr/sbin/pacman')]:
        found = shutil.which(command); require(found is not None, 'required qualification tool missing: ' + command); tools[name] = Path(found).absolute()
    require(args.lake.is_absolute(), 'require absolute pinned Lake'); tools.update(lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    tool_ids = {n: dict(path=str(p), **guarded_identity(p)) for n, p in tools.items()}; platform_inputs = {}
    component = {n: args.component_evidence / n for n in ('normal.json', 'normal.log', 'optimized.json', 'optimized.log')}; component_ids = {n: guarded_identity(p) for n, p in component.items()}
    report = dict(status='running', revision=head, commands=[], inputs=inputs, tools=tool_ids, bundles=[], pairs=[], native=[], separate_false=[], retired_binaries=[], platform_files=platform_inputs, package_backend='pacman', bounded_native_layout='running', platform_license_text_complete=True, platform_license_text='pending-observation',
        component_evidence=dict(classification='Separate earlier20normal/-O component methods, not rerun or new native histories', files=component_ids),
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins], core_tool_build_provenance='UNKNOWN: exact prebuilt bytes, no source/build attestation or automatic Core build',
        lean_import_closure=dict(roots=roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_import_boundaries=sdk),
        limits='Zero new numerical histories;24success+4separate Boolfalse calls across16O2bundles. File/bundle observations only; runtime/load-time/RSS/PSS/page-fault/application/deployment/default-optimality/whole-agent gates remain open. Read-only data may be executable in compact RX segments. Platform dependencies are inventoried separately, not delivered or relicensed; missing installed license text leaves platform license/deployment completeness OPEN, even if bounded native/layout checks pass.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(stat_identity(ROOT / n) == v['stat'] for n, v in inputs.items()), 'input stat changed')
        require(all(stat_identity(tools[n]) == v['stat'] for n, v in tool_ids.items()), 'tool stat changed')
        require(all(stat_identity(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'compiled import stat changed')
        require(all(stat_identity(Path(n)) == v['stat'] for n, v in platform_inputs.items()), 'platform file stat changed')
        require(all(stat_identity(component[n]) == v['stat'] for n, v in component_ids.items()), 'component evidence stat changed')
        require(all(stat_identity(wrappers / n) == v['stat'] for n, v in recorder_ids.items()), 'recorder stat changed')
    environment = dict(os.environ, LC_ALL='C', PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
    def run(label, argv, expected=(0,)):
        guard(); argv = list(map(str, argv))
        try: result = subprocess.run(argv, cwd=CORE, env=environment, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
        report['commands'].append(dict(label=label, argv=argv, cwd=str(CORE), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(result.returncode in expected, f'{label} exited{result.returncode}: {result.stderr}'); guard(); return result
    def platform_file(path):
        path = path.resolve(); platform_inputs.setdefault(str(path), guarded_identity(path)); return str(path)
    logs, captures, wrappers = [out / n for n in ('tool-commands', 'compile-inputs', 'tool-wrappers')]
    for path in (logs, captures, wrappers): path.mkdir()
    # -B changes tool lookup only; both arms use this same explicit instrumentation.
    recorder_text = '''import json,os,pathlib,shutil,subprocess,sys
kind=pathlib.Path(sys.argv[0]).name
real=os.environ['VIVE_LAYOUT_REAL_LD' if kind=='ld' else 'VIVE_LAYOUT_REAL_CC']
argv=[real,*sys.argv[1:]]
record=dict(kind=kind,argv=argv,cwd=os.getcwd(),inputs={})
if kind!='ld':
    argv.insert(1,'-B'+os.environ['VIVE_LAYOUT_WRAPPERS']);record['executed_argv']=argv
    if '-shared' in argv:
        stage=pathlib.Path(argv[argv.index('-o')+1]).parent
        capture=pathlib.Path(os.environ['VIVE_LAYOUT_CAPTURES'])/str(os.getpid());capture.mkdir()
        for source in sorted(stage.rglob('*')):
            if source.is_file() and source.suffix in ('.c','.h','.vive','.json'):
                relative=source.relative_to(stage);destination=capture/relative;destination.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(source,destination)
                record['inputs'][str(relative)]=str(destination)
        record['stage']=str(stage)
r=subprocess.run(argv,capture_output=True)
record.update(exit=r.returncode,stdout=r.stdout.decode(errors='replace'),stderr=r.stderr.decode(errors='replace'),stdout_hex=r.stdout.hex(),stderr_hex=r.stderr.hex())
pathlib.Path(os.environ['VIVE_LAYOUT_LOGS'],kind+'-'+str(os.getpid())+'.json').write_text(json.dumps(record)+'\\n')
sys.stdout.buffer.write(r.stdout);sys.stderr.buffer.write(r.stderr);sys.exit(r.returncode)
'''
    for name in ('cc-recorder', 'ld'):
        path = wrappers / name; path.write_text('#!' + str(tools['python']) + '\n' + recorder_text); path.chmod(0o755)
    recorder_ids = {p.name: guarded_identity(p) for p in wrappers.iterdir()}
    physical = {c['id']: dict(id=c['id'], entry=c['entry'], flat_inputs=c['physical_inputs'], expected=dict(value_root=c['native_value'])) for c in [*cases, failure]}
    plans = {c['entry']: dict(inputs=len(c['physical_inputs']), outputs=len(c['native_value']['words']), output_formals=['v' + str(i) for i in range(len(c['native_value']['words']))]) for c in cases}
    extras = plan['diagnostic_enforcement']['proposed_flags'] + plan['transformation_flags']; recipe = dict(name='compact', transform_flags=plan['transformation_flags'], diagnostic_flags=plan['diagnostic_enforcement']['proposed_flags'])
    def compile_logs(): return {p.name: json.loads(p.read_text()) for p in logs.glob('*.json')}
    def normalized_driver(row): return [a.replace(row['stage'], '$STAGE') for a in row['argv'] if a not in extras]
    dependency_cache = {}
    def dependencies(observation, binary, library, label, library_metadata):
        paths = {binary.resolve(), library.resolve()}; pseudo = []
        for name in observation['loaded_images']:
            path = Path(name)
            if path.is_file(): paths.add(path.resolve())
            else: pseudo.append(name)
        records = []
        for index, path in enumerate(sorted(paths)):
            if path in (binary.resolve(), library.resolve()):
                dynamic = run(label + '-consumer-dynamic', [tools['readelf'], '-W', '-d', binary]).stdout if path == binary.resolve() else library_metadata['raw']['dynamic']
                records.append(dict(path=str(path), classification='test-consumer' if path == binary.resolve() else 'delivered-library', identity=identity(path), needed=re.findall(r'\(NEEDED\).*\[(.*?)\]', dynamic))); continue
            if str(path) not in dependency_cache:
                platform_file(path); dynamic = run(label + '-dep' + str(index) + '-dynamic', [tools['readelf'], '-W', '-d', path]).stdout
                licenses = elf.package_licenses(path, label + '-dep' + str(index), run, tools['pacman'])
                for item in licenses:
                    item['licenses'] = [dict(path=platform_file(p), **identity(p)) for p in item.pop('license_paths')]
                require(licenses and all(item.get('declared_licenses') and item['declared_licenses'] != 'None' for item in licenses), 'platform owner/version/license declarations unresolved: ' + str(path))
                if not all(item['licenses'] for item in licenses):
                    report.setdefault('license_inventory_gaps', []).append(dict(path=str(path), backend='pacman', packages=licenses, status='missing-installed-license-text')); report.update(platform_license_text_complete=False, platform_license_text='open-missing-installed-text'); save()
                dependency_cache[str(path)] = dict(path=str(path), classification='platform-provided-not-delivered', identity=identity(path), needed=re.findall(r'\(NEEDED\).*\[(.*?)\]', dynamic), soname=(re.findall(r'\(SONAME\).*\[(.*?)\]', dynamic) or [path.name])[0], packages=licenses)
            records.append(dependency_cache[str(path)])
        sonames = {r.get('soname', Path(r['path']).name): r['path'] for r in records}
        for row in records:
            for needed in row.get('needed', []): require(needed in sonames, 'loaded dependency closure unresolved: ' + needed)
        return dict(files=records, pseudo_images=pseudo, platform_logical_bytes=sum(r['identity']['bytes'] for r in records if r['classification'].startswith('platform')), delivered_library=str(library))
    save()
    try:
        for name in inputs:
            destination = out / 'captured' / name; destination.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, destination)
        for name, path in component.items():
            destination = out / 'component-evidence' / name; destination.parent.mkdir(exist_ok=True); shutil.copy2(path, destination)
        require(all(json.loads(component[n].read_text())['exit'] == 0 for n in ('normal.json', 'optimized.json')), 'earlier component evidence was unsuccessful')
        run('cc-version', [tools['cc'], '--version']); report['cc_target'] = run('cc-target', [tools['cc'], '-dumpmachine']).stdout.strip()
        selected_ld = run('cc-selected-linker', [tools['cc'], '-print-prog-name=ld']).stdout.strip(); linker = shutil.which(selected_ld)
        require(linker is not None, 'cannot resolve compiler-selected linker'); tools['ld'] = Path(linker).resolve(); tool_ids['ld'] = dict(path=str(tools['ld']), **guarded_identity(tools['ld']))
        run('linker-version', [tools['ld'], '--version']); run('readelf-version', [tools['readelf'], '--version']); report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip()
        environment.update(CC=str(wrappers / 'cc-recorder'), VIVE_LAYOUT_REAL_CC=str(tools['cc']), VIVE_LAYOUT_REAL_LD=str(tools['ld']), VIVE_LAYOUT_WRAPPERS=str(wrappers), VIVE_LAYOUT_LOGS=str(logs), VIVE_LAYOUT_CAPTURES=str(captures))
        report['instrumentation'] = dict(description='Actual CC and ld wrapper execution; identical -B tool lookup injected in both arms. Raw argv/output/exits retained; not a reconstructed linker template.', files=recorder_ids)
        for group in config['groups']:
            selected = [next(c for c in cases if c['id'] == name) for name in group['success_case_ids']]
            for mode in config['call_modes']:
                paired = {}
                for arm in ('default', 'compact'):
                    label = group['id'] + '-' + mode + '-' + arm; destination = out / label; before = compile_logs()
                    run(label + '-build', [ROOT / 'surface/vive', 'build-lib', ROOT / group['source'], *(['--entries', *group['entries']] if len(group['entries']) > 1 else ['--entry', group['entries'][0]]), '--calls', mode, '--opt', '2', '--output', destination, *(['--link-layout', 'compact'] if arm == 'compact' else [])])
                    executed = [v for k, v in compile_logs().items() if k not in before]; driver = [r for r in executed if r['kind'] == 'cc-recorder']; linking = [r for r in executed if r['kind'] == 'ld']
                    require(len(driver) == len(linking) == 1 and all(r['exit'] == 0 for r in executed), 'missing/failing actual compiler/linker execution')
                    require(all(f in driver[0]['argv'] for f in extras) if arm == 'compact' else all(f not in driver[0]['argv'] for f in extras), 'actual selected flags differ')
                    if arm == 'compact': require(all(f in linking[0]['argv'] for f in ('--fatal-warnings', '--strip-all', 'noseparate-code')), 'linker did not receive compact recipe')
                    manifest = json.loads((destination / 'manifest.json').read_text()); items = manifest.get('entries', [manifest])
                    require(manifest.get('link_layout') == recipe if arm == 'compact' else 'link_layout' not in manifest, 'layout manifest recipe/default schema changed')
                    require(manifest['calls'] == mode and manifest['optimization'] == '2' and [r['entry'] for r in items] == group['entries'], 'bundle selection changed')
                    require(set(manifest['files']) == {p.name for p in destination.iterdir()} - {'manifest.json'}, 'complete bundle membership changed')
                    for item in items:
                        row = next(c for c in selected if c['entry'] == item['entry']); require(item.get('call_selection') == row['call_selection'] if mode == 'auto' else 'call_selection' not in item, 'call selection changed')
                    for name, value in manifest['files'].items(): require(all(identity(destination / name)[k] == value[k] for k in ('bytes', 'sha256')), 'manifest file identity mismatch')
                    require((destination / 'VIVE-LICENSE.txt').read_bytes() == (ROOT / 'LICENSE').read_bytes() and (destination / 'VIVE-NOTICE.txt').read_bytes() == (ROOT / 'NOTICE').read_bytes(), 'delivered license/notice changed')
                    files = {p.name: identity(p) for p in destination.iterdir()}; library = destination / 'libvive.so'; metadata = elf.inspect(library, label, run, tools['readelf'])
                    bindings = {r['entry']: reuse.value_binding(destination / r['header'], r['symbol'], plans[r['entry']]) for r in items}
                    require(all(any(s['name'] == b['symbol'] and s['defined'] and s['type'] == 'FUNC' for s in metadata['dynamic_symbols']) for b in bindings.values()), 'public function dynamic export absent')
                    calls = [physical[c['id']] for c in selected] + ([physical[failure['id']]] if group['id'] == 'records' else [])
                    caller, binary = out / (label + '-consumer.c'), out / (label + '-consumer.bin'); caller.write_text(elf.consumer_appendix(reuse.consumer(calls, plans, bindings=bindings), bindings))
                    run(label + '-consumer-cc', [tools['cc'], '-std=c11', '-O2', '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', destination, caller, '-L', destination, '-lvive', '-Wl,-rpath,' + str(destination), '-ldl', '-o', binary])
                    rows, observation = elf.runtime(run(label + '-consumer', [binary]).stdout, library, bindings, metadata)
                    require(exact(rows) == exact([dict(id=c['id'], **dict(ok=c['expected']['value_root']['ok'], words=list(map(word, c['expected']['value_root']['words'])))) for c in calls]), 'native literal/status oracle differs')
                    report['native'] += [dict(label=label, observed=r) for r in rows if r['id'] != failure['id']]; report['separate_false'] += [dict(label=label, observed=r) for r in rows if r['id'] == failure['id']]
                    closure = dependencies(observation, binary, library, label, metadata); row = dict(label=label, group=group['id'], calls=mode, arm=arm, manifest=manifest, files=files, logical_bytes=sum(v['bytes'] for v in files.values()), allocated_bytes=sum(v['allocated_bytes'] for v in files.values()), library=identity(library), elf=metadata, runtime=observation, dependency_closure=closure, compiler=driver[0], linker=linking[0], consumer=identity(caller), consumer_binary=identity(binary))
                    report['bundles'].append(row); paired[arm] = row; save()
                a, b = paired['default'], paired['compact']; require(normalized_driver(a['compiler']) == normalized_driver(b['compiler']), 'ordinary compiler recipe changed')
                captured = [{k: Path(v).read_bytes() for k, v in row['compiler']['inputs'].items()} for row in (a, b)]; require(captured[0] == captured[1], 'actual emitted Core/C/header/map inputs differ')
                require({n: v['sha256'] for n, v in a['files'].items() if n not in ('manifest.json', 'libvive.so')} == {n: v['sha256'] for n, v in b['files'].items() if n not in ('manifest.json', 'libvive.so')}, 'delivered headers/API/licenses differ')
                am, bm = [dict(row['manifest']) for row in (a, b)]; bm.pop('link_layout'); am.pop('files'); bm.pop('files'); require(exact(am) == exact(bm), 'manifest contract changed beyond files/recipe')
                elf.compare(a['elf'], b['elf']); require(a['runtime']['equality_partition'] == b['runtime']['equality_partition'], 'function identity partition changed')
                require(a['runtime']['protected_dynamic_sections'] == b['runtime']['protected_dynamic_sections'], 'actual readonly dynamic-section coverage changed')
                report['pairs'].append(dict(group=group['id'], calls=mode, library_byte_delta=b['library']['bytes'] - a['library']['bytes'], bundle_byte_delta=b['logical_bytes'] - a['logical_bytes'], bundle_allocated_delta=b['allocated_bytes'] - a['allocated_bytes'])); save()
        require(len(report['bundles']) == 16 and len(report['native']) == 24 and len(report['separate_false']) == 4 and len(report['pairs']) == 8, 'bounded cohort incomplete'); guard(); report.update(status='passed', bounded_native_layout='passed')
        if report['platform_license_text_complete']: report['platform_license_text'] = 'installed-text-inventoried'
    except BaseException as error:
        report.update(status='failed', bounded_native_layout='failed', error=repr(error)); raise
    finally:
        prior_pass, closing_error = report['status'] == 'passed', None
        try:
            report['actual_tool_commands'] = list(compile_logs().values()); final_inputs = {n: guarded_identity(ROOT / n) for n in inputs}; final_tools = {n: guarded_identity(p) for n, p in tools.items()}; final_artifacts = {n: guarded_identity(v['artifact']) for n, v in modules.items()}
            report.update(final_inputs=final_inputs, final_tools=final_tools); report['lean_import_closure']['artifacts_after'] = final_artifacts
            require(final_inputs == inputs and all(v == {k: w for k, w in tool_ids[n].items() if k != 'path'} for n, v in final_tools.items()) and all(v == {k: w for k, w in artifacts[n].items() if k != 'path'} for n, v in final_artifacts.items()), 'closing input/tool/import guard failed')
            require(all(guarded_identity(Path(n)) == v for n, v in platform_inputs.items()), 'closing platform bytes/stat changed'); require(all(guarded_identity(component[n]) == v for n, v in component_ids.items()), 'component evidence bytes/stat changed'); require(all(guarded_identity(wrappers / n) == v for n, v in recorder_ids.items()), 'recorder bytes/stat changed'); guard()
        except BaseException as error: closing_error = error; report.update(status='failed', bounded_native_layout='failed', final_guard_error=repr(error))
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: is_elf = stream.read(4) == b'\x7fELF'
                if is_elf: report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        report['retired_logical_bytes'] = sum(r['bytes'] for r in report['retired_binaries']); report['retired_allocated_bytes'] = sum(r['allocated_bytes'] for r in report['retired_binaries']); save()
        if prior_pass and closing_error is not None: raise closing_error
    print('PASS:16 paired O2 bundles,24 reused success and4 separate Boolfalse generated-header native calls; platform license text: ' + report['platform_license_text'])
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
