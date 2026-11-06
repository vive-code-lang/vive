#!/usr/bin/env python3
"""Qualify frozen host translation controls against a complete functional receipt.

ABI drift, admitted semantic mistakes and nominal refusals are separate gates.
Only semantic mutants execute. Expected answers never come from compiler output.
"""
import argparse
import gzip
from importlib import import_module
import json
import os
from pathlib import Path
import re
import shutil
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

evidence = import_module('surface.tests.host-ordering.source_mutation_evidence')
runtime = evidence.runtime
require, same, decode = evidence.require, evidence.same, evidence.decode
CORE, HERE = evidence.CORE, evidence.HERE


from surface.tests.cross_layer.native_commands import interface_command

def read_functional(path):
    raw = path.read_bytes()
    text = gzip.decompress(raw).decode('utf-8') if path.suffix == '.gz' else raw.decode('utf-8')
    return raw, decode(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--functional-report', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from) is not None, 'use the full actual Core build revision')
    out = args.artifacts.resolve()
    require(out.is_relative_to(ROOT / '.local') and out != ROOT / '.local', 'use an isolated ignored .local directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(native_backend="c", status='running', commands=[], git_commands=[], cases=[], providers=[], originals=[], mutants=[],
                  observations=[], cleanup=[], recovered_allocated_bytes=0,
                  artifacts_verified=False,
                  artifacts_relative=out.relative_to(ROOT).as_posix(),
                  coverage={key: 0 for key in evidence.COUNTS},
                  limits='Frozen finite wrong-translation controls. Four ABI controls stop before execution; two nominal '
                         'refusals are not behavioral detections. Only ten semantic mutants execute in Reference/O3 Rust. '
                         'Trusted input/allocator observers are reused. Historical VIVE_LOOP_PROFILE is unknown. '
                         'No universal purity/lifetime/no-copy, independent compiler, token-cost or performance claim.')
    owned = []
    child_environment = {**os.environ, 'RUSTUP_AUTO_INSTALL': '0'}

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def normalized(value):
        return decode(norm(json.dumps(value)))

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(norm(json.dumps(report, indent=2)) + '\n')
        temporary.replace(out / 'report.json')

    def command(label, argv, *, code=0, cwd=ROOT, git=False):
        argv = interface_command(argv, native=True, root=ROOT)
        collection = report['git_commands' if git else 'commands']
        row = dict(label=label, argv=list(map(norm, argv)), cwd=norm(cwd))
        try:
            result = run_process(argv, cwd=cwd, timeout=30 if git else 180, env=child_environment)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''),
                       stderr=norm(getattr(error, 'stderr', '') or ''))
            collection.append(row); save()
            raise
        row.update(returncode=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr))
        collection.append(row); save()
        require(result.returncode == code and (not result.stderr if code == 0 else not result.stdout),
                label + ': unexpected status/streams: ' + str(result.returncode) + ' ' + result.stderr[-2000:])
        return result.stdout if code == 0 else result.stderr

    def git(*argv):
        return command('git-' + str(len(report['git_commands'])), ['git', *argv], git=True)

    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed during mutation qualification')
        same(git('status', '--porcelain', '--', *evidence.dependencies(contracts),
                 *[r['path'] for r in contracts['review']['package_initializers']]), '', 'guarded mutation dependency is dirty')
        same(evidence.initializer_state(contracts), report['initializers_before'], 'package initializer appeared')
        require('VIVE_LOOP_PROFILE' not in os.environ and 'VIVE_LOOP_PROFILE' not in child_environment,
                'loop profile must remain unset')

    def cleanup():
        completed = {row['path'] for row in report['cleanup']}
        for binary in owned:
            if norm(binary) in completed:
                continue
            consumers = []
            for process in Path('/proc').iterdir():
                if process.name.isdigit():
                    try:
                        if (process / 'exe').resolve() == binary:
                            consumers.append(int(process.name))
                    except (OSError, RuntimeError):
                        continue
            row = dict(path=norm(binary), active_consumers=consumers, removed=False, recovered_allocated_bytes=0)
            if not consumers and binary.exists() and not binary.is_symlink() and binary.is_file():
                require(binary.parent.resolve().is_relative_to(out), 'cleanup path escaped owned directory')
                row['recovered_allocated_bytes'] = binary.stat().st_blocks * 512
                binary.unlink(); row['removed'] = True
            elif not consumers and not os.path.lexists(binary):
                row['removed'] = True
            report['cleanup'].append(row)
        report['recovered_allocated_bytes'] = sum(r['recovered_allocated_bytes'] for r in report['cleanup'])
        save()

    def snapshot(label, source):
        return normalized(decode(command(label, [CORE / '.lake/build/bin/declarations', '--snapshot', source])))

    def preserve_sources(unit):
        for name, text in unit['files'].items():
            path = out / unit['case'] / name
            require(not path.is_symlink() and path.read_text() == text, 'Source input changed during qualification')
        require(args.functional_report.read_bytes() == functional_bytes, 'functional prerequisite file changed')

    def verify_artifacts():
        def text(path, expected):
            require(not path.is_symlink() and norm(path.read_text()) == expected,
                    'retained artifact changed: ' + norm(path))
        for original in report['originals']:
            directory = out / original['id']
            text(directory / 'generated.vive', original['core'])
            same(normalized(decode((directory / 'source-map.json').read_text())), original['source_map'], 'retained map changed')
            if 'rust' in original:
                text(directory / 'original.rs', original['rust'])
        specs_by_id = {s['id']: s for s in specs}
        for artifact in report['mutants']:
            spec = specs_by_id[artifact['id']]
            directory = out / spec['unit']; identity = spec['control']['id']
            text(directory / (identity + '.vive'), artifact['core'])
            if artifact['category'] == 'semantic':
                text(directory / identity / 'generated.rs', artifact['rust'])
                text(directory / identity / 'observer.rs', artifact['observer'])
                same(decode((directory / identity / 'reference-inputs.json').read_text()), artifact['reference_inputs'],
                     'retained Reference input tape changed')
        for unit in units:
            preserve_sources(unit)
        report['artifacts_verified'] = True

    save()
    try:
        # These immutable reads do not execute a compiler or a reference oracle.
        contracts = evidence.load_contracts(); report['contracts'] = contracts
        report['environment'] = dict(evidence.ENVIRONMENT, VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'))
        require('VIVE_LOOP_PROFILE' not in os.environ, 'new mutation run requires VIVE_LOOP_PROFILE unset')
        report['initializers_before'] = evidence.initializer_state(contracts)
        same(report['initializers_before'], [dict(path=r['path'], present=False)
             for r in contracts['review']['package_initializers']], 'unreviewed package initializer present')
        functional_bytes, functional = read_functional(args.functional_report)
        report['functional'] = functional
        report['functional_validation'] = evidence.validate_functional(functional, contracts)
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'Core build pin did not resolve exactly')
        unchanged()
        same(git('diff', report['core_tools_built_from'], report['source_revision'], '--', 'core'), '', 'actual Core build differs')
        same(git('check-ignore', report['artifacts_relative']).strip(), report['artifacts_relative'], 'artifacts must be ignored')
        report['source_objects'] = {path: git('rev-parse', report['source_revision'] + ':' + path).strip()
                                    for path in evidence.dependencies(contracts)}
        for path, freeze in evidence.FREEZES.items():
            same(git('show', freeze + ':' + path), (ROOT / path).read_text(), 'frozen mutation source changed: ' + path)
        report['freezes'] = [dict(path=p, revision=r) for p, r in evidence.FREEZES.items()]
        for argv, stdout in evidence.review_obligations(report, contracts):
            same(git(*argv), stdout, 'reviewed dependency exception no longer applies')
        units = evidence.build_units(contracts); specs = evidence.build_mutants(contracts)
        unit_map = {u['id']: u for u in units}
        semantic_units = {s['unit'] for s in specs if s['category'] == 'semantic'}
        old_subjects = {s['id']: s for s in functional['subjects']}
        paths = [shutil.which(str(value)) for value in (sys.executable, args.lake, args.rustc)]
        require(all(paths), 'required Python/Lake/Rust executable unavailable')
        python, lake, rustc = [Path(value).absolute() for value in paths]
        target = functional['tools']['target']
        require(type(target) is str and re.fullmatch('[A-Za-z0-9_.-]+', target) is not None, 'invalid actual target')
        report['tools'] = dict(python=norm(python), lake=norm(lake), rustc=norm(rustc), target=target)
        old_commands = {c['label']: c for c in functional['commands']}
        same(command('lean-version', [lake, 'env', 'lean', '--version'], cwd=CORE), old_commands['lean-version']['stdout'], 'Lean identity changed')
        same(command('rustc-version', [rustc, '-vV']), functional['tools']['rustc_verbose'], 'Rust identity changed')
        same(command('rustc-target-cfg', [rustc, '--print', 'cfg', '--target', target]).splitlines(), functional['tools']['rustc_cfg'], 'Rust target configuration changed')
        source_plan = contracts['source_plan']
        for identity in ('ordering', 'controls'):
            source = ROOT / source_plan['providers'][identity]['source']
            require(command(identity + '-admit', [CORE / '.lake/build/bin/vive', 'check', source]).startswith('checked '), 'provider Core refusal')
            before = snapshot(identity + '-snapshot-before', source)
            runtime.check_snapshot(before, norm(source), runtime.provider_sources(identity, source_plan), None, source_plan)
            report['providers'].append(dict(id=identity, before=before))
            report['coverage']['provider_admissions'] += 1; report['coverage']['provider_snapshots'] += 1
        seen = set()
        for unit in units:
            unchanged()
            base = out / unit['case']
            options = ['--core-library', ROOT / source_plan['providers'][unit['provider']]['source'], '--core-query', 'compiled', '--lake', lake]
            if unit['case'] not in seen:
                seen.add(unit['case']); base.mkdir()
                for name, text in unit['files'].items():
                    path = base / name
                    require(path.resolve().is_relative_to(base), 'Source path escaped isolated case')
                    path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)
                checked = decode(command(unit['case'] + '-check', [python, ROOT / 'surface/vive', 'check', base / 'source.vive', *options]))
                api = decode(command(unit['case'] + '-api', [python, ROOT / 'surface/vive', 'api', base / 'source.vive', '--entry', 'run', *options]))
                same(api, runtime.expected_api(unit, source_plan), 'Source API differs from frozen shape')
                report['cases'].append(dict(id=unit['case'], files=unit['files'], check=checked, api=api))
                for key in ('source_programs', 'source_checks', 'source_apis'): report['coverage'][key] += 1
            directory = out / unit['id']; directory.mkdir()
            source = directory / 'generated.vive'
            command(unit['id'] + '-emit', [python, ROOT / 'surface/vive', 'emit-core-export', base / 'source.vive', '--entry', 'run',
                '--calls', unit['style'], '--export-name', runtime.SYMBOL, '--output', source, '--map', directory / 'source-map.json', *options])
            text = source.read_text()
            require(command(unit['id'] + '-admit', [CORE / '.lake/build/bin/vive', 'check', source]).startswith('checked '), 'original Core refused')
            captured = snapshot(unit['id'] + '-snapshot', source)
            runtime.check_snapshot(captured, norm(source), [[norm(source), norm(text)], *runtime.provider_sources(unit['provider'], source_plan)], unit, source_plan)
            original = dict(id=unit['id'], core=norm(text), source_map=normalized(decode((directory / 'source-map.json').read_text())),
                            snapshot=captured, imports=evidence.imports(norm(text), norm(source), report['artifacts_relative']))
            # Same-directory mutants preserve these exact imports. Check actual resolution too.
            for row in original['imports']:
                imported = row['text'].removeprefix('import ')
                same(norm((source.parent / imported).resolve(strict=True)), row['target'], 'provider import target changed')
            report['originals'].append(original)
            report['coverage']['original_core_admissions'] += 1; report['coverage']['total_core_admissions'] += 1
            if unit['id'] in semantic_units:
                rust = command(unit['id'] + '-original-export', [CORE / 'tools/rust_host.py', 'export', source, runtime.SYMBOL], cwd=CORE)
                original['rust'] = rust; (directory / 'original.rs').write_text(rust)
                same(rust, old_subjects[unit['id']]['generated_rust'], 'fresh original Rust changed; qualify a new functional replay')
                report['coverage']['original_rust_exports'] += 1
            require(norm(source.read_text()) == original['core'] and not source.is_symlink(), 'original Core changed during qualification')
            preserve_sources(unit); unchanged(); save()
        originals = {r['id']: r for r in report['originals']}
        for spec in specs:
            unchanged()
            unit = unit_map[spec['unit']]; original = originals[unit['id']]
            directory = out / unit['id']; source = directory / (spec['control']['id'] + '.vive')
            changed, edit = evidence.mutate(original['core'], original['snapshot']['interface'], spec, unit)
            source.write_text(changed.replace('$VIVE_ROOT', str(ROOT)).replace('$RUN_ROOT', str(out)))
            artifact = dict(id=spec['id'], category=spec['category'], core=changed, edit=edit,
                            imports=evidence.imports(changed, norm(source), report['artifacts_relative']))
            same(artifact['imports'], original['imports'], 'same-directory mutant changed import resolution')
            report['mutants'].append(artifact)
            if spec['category'] == 'nominal':
                diagnostic = command(spec['id'] + '-refuse', [CORE / '.lake/build/bin/vive', 'check', source], code=1)
                artifact['diagnostic'] = norm(diagnostic)
                require('expected Order, found Index' in diagnostic, 'wrong nominal refusal')
                report['coverage']['nominal_refusals'] += 1
            else:
                require(command(spec['id'] + '-admit', [CORE / '.lake/build/bin/vive', 'check', source]).startswith('checked '), 'mutant was not admitted')
                captured = snapshot(spec['id'] + '-snapshot', source); artifact['snapshot'] = captured
                same(captured['interface'], evidence.changed_interface(original['snapshot']['interface'], spec), 'mutant ABI/metadata changed unexpectedly')
                same(captured['sources'], [[norm(source), changed], *runtime.provider_sources(unit['provider'], source_plan)], 'mutant source closure changed')
                report['coverage']['total_core_admissions'] += 1
                if spec['category'] == 'abi':
                    report['coverage']['admitted_abi_controls'] += 1
                else:
                    report['coverage']['admitted_semantic_mutants'] += 1
                    rows = evidence.selected_rows(contracts, spec, unit)
                    execution = directory / spec['control']['id']; execution.mkdir()
                    tape = evidence.reference_inputs(rows); tape_path = execution / 'reference-inputs.json'
                    tape_path.write_text(json.dumps(tape) + '\n'); artifact['reference_inputs'] = tape
                    actual = decode(command(spec['id'] + '-reference', [lake, 'env', 'lean', '--run', HERE / 'HostReference.lean', source, tape_path], cwd=CORE))
                    artifact['reference'] = actual
                    same(actual, evidence.expected_reference(rows), 'changed/sibling Reference prediction failed')
                    report['coverage']['reference_observations'] += len(rows)
                    rust = command(spec['id'] + '-export', [CORE / 'tools/rust_host.py', 'export', source, runtime.SYMBOL], cwd=CORE)
                    artifact['rust'] = rust; (execution / 'generated.rs').write_text(rust)
                    observer = evidence.observer(unit, rows); artifact['observer'] = observer
                    (execution / 'observer.rs').write_text(observer)
                    report['coverage']['mutant_rust_exports'] += 1
                    binary = execution / 'O3.bin'; owned.append(binary)
                    command(spec['id'] + '-build', [rustc, '--edition=2021', '--target', target, '-C', 'opt-level=3', '-Dwarnings', execution / 'observer.rs', '-o', binary])
                    report['coverage']['rust_builds'] += 1
                    for index, row in enumerate(rows):
                        actual = decode(command(spec['id'] + '-' + row['id'], [binary, index]))
                        expected = evidence.expected_native(row)
                        report['observations'].append(dict(mutant=spec['id'], id=row['id'], role=row['role'],
                            inputs={k: row[k] for k in ('order', 'index') if k in row}, original=row['original'], expected=expected, actual=actual))
                        same(actual, expected, 'changed/sibling native prediction failed')
                        report['coverage']['native_observations'] += 1
                        report['coverage']['changed_witnesses_per_backend' if row['role'] == 'changed-witness' else 'unchanged_siblings_per_backend'] += 1
                    cleanup()
            require(norm(source.read_text()) == changed and not source.is_symlink(), 'mutant source changed during execution')
            preserve_sources(unit); unchanged(); save()
        for provider in report['providers']:
            source = ROOT / source_plan['providers'][provider['id']]['source']
            after = snapshot(provider['id'] + '-snapshot-after', source)
            provider['after'] = after; same(after, provider['before'], 'provider changed during qualification')
            report['coverage']['provider_snapshots'] += 1
        unchanged()
        report['initializers_after'] = evidence.initializer_state(contracts)
        require(args.functional_report.read_bytes() == functional_bytes, 'functional prerequisite file changed')
        verify_artifacts()
        cleanup(); report['coverage']['commands'] = len(report['commands'])
        report['status'] = evidence.PASSED
        report['validated'] = evidence.validate_report(normalized(report))
        save()
        print('PASS:4 admitted ABI controls/10 semantic mutants/2 nominal refusals;14 Reference/14 O3 native observations;'
              '10 original export comparisons; recovered ' + str(report['recovered_allocated_bytes']) + ' allocated bytes')
        return 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error)); save()
        if isinstance(error, (KeyboardInterrupt, SystemExit)):
            raise
        print('FAIL:', error, file=sys.stderr)
        return 1
    finally:
        cleanup()


if __name__ == '__main__':
    raise SystemExit(main())
