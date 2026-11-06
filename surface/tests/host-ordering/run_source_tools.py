#!/usr/bin/env python3
"""Execute the frozen host edit/freshness program with bounded real tools.

The direct-observation mode only inspects one explicitly supplied Source and
Core provider. It accepts no executable source, expected answer or shell code.
All behavioral answers belong to the earlier immutable tools packet.
"""
import argparse
from copy import deepcopy
from importlib import import_module
import json
import os
from pathlib import Path
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

evidence = import_module('surface.tests.host-ordering.source_tools_evidence')
runtime, targets = evidence.runtime, evidence.targets
require, same, decode = evidence.require, evidence.same, evidence.decode


def verify_artifacts(out, artifacts, normalize):
    """Recheck retained generated inputs after their last compiler consumer."""
    for artifact in artifacts:
        directory = out / 'units' / artifact['id']
        for name, key in (('generated.vive', 'core'), ('generated.rs', 'rust'), ('observer.rs', 'observer')):
            path = directory / name
            require(not path.is_symlink() and normalize(path.read_text()) == artifact[key],
                    'retained generated input changed: ' + name)
        for name, key in (('source-map.json', 'map'), ('reference-inputs.json', 'inputs')):
            path = directory / name
            require(not path.is_symlink(), 'retained generated JSON became a symlink')
            same(decode(normalize(path.read_text())), artifact[key], 'retained generated JSON changed: ' + name)


def direct_inspect(request_path):
    """Input-only adapter, run in its parent's owned subprocess group."""
    path = Path(request_path)
    require(path.is_file() and not path.is_symlink(), 'invalid direct inspection request file')
    with path.open('rb') as stream:
        raw = stream.read(65537)
    require(len(raw) <= 65536, 'direct inspection request exceeds its bounded input size')
    request = decode(raw.decode('utf-8'))
    require(type(request) is dict and set(request) == {'source', 'entry', 'provider', 'lake'} and
            all(type(value) is str and value for value in request.values()), 'unsupported direct inspection arguments')
    require(re.fullmatch('[A-Za-z_][A-Za-z_0-9]*', request['entry']) is not None, 'invalid direct entry')
    require(all(Path(request[key]).is_absolute() for key in ('source', 'provider', 'lake')), 'direct paths must be explicit and absolute')
    require(Path(request['lake']).name == 'lake', 'direct inspection requires the explicit pinned Lake tool')
    from surface.tools import resource_edit
    answer = resource_edit.inspect(request['source'], request['entry'], request['provider'], lake=request['lake'],
                                   core_query='compiled', include_context=True)
    print(json.dumps(answer, separators=(',', ':'), ensure_ascii=False))
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from) is not None, 'supply the full actual Core build revision')
    out = args.artifacts.resolve()
    require(out.is_relative_to(ROOT / '.local') and out != ROOT / '.local', 'use an isolated ignored .local directory')
    out.mkdir(parents=True, exist_ok=False)
    for directory in ('fixtures', 'requests', 'units'):
        (out / directory).mkdir(); (out / directory).chmod(0o750)
    report = dict(native_backend="c", status='running', commands=[], git_commands=[], artifacts=[], cleanup=[], recovered_allocated_bytes=0,
                  artifacts_verified=False, environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'), child_RUSTUP_AUTO_INSTALL='0'),
                  coverage={key: 0 for key in evidence.COUNTS}, source_execution=False, reference_execution=False, native_execution=False,
                  artifacts_relative=out.relative_to(ROOT).as_posix(),
                  revision_path_basis=dict(repository=list(ROOT.parts), artifacts=list(out.parts)),
                  limits='Finite informed host body edits, revision/refusal and ordered-schema controls only. '
                         'Existing input/allocator observers are trusted. Canonical path-component bases retain non-secret origin '
                         'metadata for existing Git-blob revision rules; label normalization is not anonymization. No credential, '
                         'private configuration or board history is included. No arbitrary-provider authentication, general host '
                         'lifetime/coherence/purity proof, Source-authored ordering algorithm or cost result.')
    basis = dict(repository=str(ROOT), artifacts=str(out))
    artifacts, owned = {}, []
    child_environment = {**os.environ, 'RUSTUP_AUTO_INSTALL': '0'}

    def norm(text):
        return str(text).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def normalized(value):
        return decode(norm(json.dumps(value)))

    def save():
        # Path-component arrays deliberately preserve only the two authorized
        # original canonical bases; ordinary strings are label-normalized.
        temporary = out / 'report.tmp'
        temporary.write_text(norm(json.dumps(report, indent=2)) + '\n')
        temporary.replace(out / 'report.json')

    def git(*argv):
        row = dict(label='git-' + str(len(report['git_commands'])), argv=list(map(norm, ['git', *argv])), cwd='$VIVE_ROOT')
        try:
            result = run_process(['git', *argv], cwd=ROOT, timeout=30, env=child_environment)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            report['git_commands'].append(row); save(); raise
        row.update(returncode=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr))
        report['git_commands'].append(row); save()
        require(result.returncode == 0 and not result.stderr, 'tools source guard failed: ' + result.stderr)
        return result.stdout

    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed during tools qualification')
        same(git('status', '--porcelain', '--', *evidence.DEPENDENCIES), '', 'guarded tools dependency is dirty')

    def protection():
        return normalized(dict(fixtures=targets.capture_tree(out / 'fixtures'),
                               base={path: targets.capture_tree(ROOT / path) for path in (evidence.HOST, evidence.PROVIDER)}))

    def materialize(event):
        path = out / 'fixtures' / event['path']
        require(path.resolve(strict=False).is_relative_to(out / 'fixtures'), 'fixture path escaped the owned run')
        parent = path.parent
        missing = []
        while parent != out / 'fixtures' and not parent.exists(): missing.append(parent); parent = parent.parent
        for directory in reversed(missing): directory.mkdir(); directory.chmod(0o750)
        entry = event['entry']
        if entry['kind'] == 'symlink':
            require(not path.exists() or path.is_symlink(), 'symlink retarget would remove a regular original')
            path.unlink(missing_ok=True); path.symlink_to(entry['target'])
        else:
            require(not path.is_symlink(), 'regular fixture write would follow a symlink')
            path.write_text(evidence.expand(entry['text'], basis)); path.chmod(int(entry['mode'], 8))

    def advance(spec, text):
        coverage = report['coverage']; coverage['commands'] += 1
        kind = spec['kind']
        keys = {'core-admit': 'core_admissions', 'snapshot': 'snapshots', 'unit-snapshot': 'snapshots',
                'check': 'source_checks', 'api': 'source_apis', 'context': 'contexts', 'inspect': 'inspections',
                'direct-inspect': 'direct_inspections', 'apply-success': 'successful_edits', 'apply-stale': 'stale_refusals',
                'apply-invalid': 'invalid_edit_refusals', 'emit': 'core_units', 'rust-export': 'rust_exports', 'rust-build': 'rust_builds'}
        if kind in keys: coverage[keys[kind]] += 1
        if spec['label'].startswith('provider-free-'):
            coverage['provider_free_controls'] += 1
            if spec['label'] == 'provider-free-inspect': coverage['inspections'] += 1
            if spec['label'] == 'provider-free-context': coverage['contexts'] += 1
        if spec['label'] == 'nested-public-field-order-after-context': coverage['schema_identity_controls'] += 1
        if kind == 'reference': coverage['reference_observations'] += len(decode(text))
        if kind == 'native': coverage['native_observations'] += 1

    def actor(spec):
        unchanged()
        argv = [evidence.expand(arg, basis) for arg in spec['argv']]
        cwd = evidence.expand(spec['cwd'], basis)
        request = spec['request']
        request_path = None
        if request is not None:
            request_path = Path(argv[-1]) if spec['kind'] == 'direct-inspect' else Path(argv[argv.index('--body-file') + 1])
            payload = json.dumps({key: evidence.expand(value, basis) for key, value in request.items()}) if type(request) is dict else request
            request_path.write_text(payload)
        item = spec.get('unit'); artifact = None
        if item:
            directory = out / 'units' / item['id']
            if spec['kind'] == 'emit':
                directory.mkdir(parents=True, exist_ok=False)
                artifact = dict(id=item['id']); artifacts[item['id']] = artifact; report['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if spec['kind'] == 'reference':
                inputs = runtime.reference_inputs(item); (directory / 'reference-inputs.json').write_text(json.dumps(inputs) + '\n')
                artifact['inputs'] = inputs; report['source_execution'] = report['reference_execution'] = True
            if spec['kind'] == 'rust-build': owned.append(Path(argv[-1]))
            if spec['kind'] == 'native': report['native_execution'] = True
        captured_request = None
        if request_path is not None:
            raw = request_path.read_text()
            captured_request = normalized(decode(raw)) if type(request) is dict else raw
            same(captured_request, request, 'wrong materialized input-only request/body')
        record = dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], request=captured_request, protected_before=protection())
        same(record['protected_before'], dict(fixtures=evidence.tree(spec['before'], basis), base=report['base_protection']), 'wrong modeled fixture before actor')
        try:
            result = run_process(argv, cwd=cwd, timeout=180, env=child_environment)
        except BaseException as error:
            record.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            report['commands'].append(record); save()
            try: record['protected_after'] = protection()
            except BaseException as capture_error: record['protected_after_error'] = str(capture_error)
            save(); raise
        record.update(returncode=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr))
        report['commands'].append(record); save()
        record['protected_after'] = protection(); save()
        same(record['protected_after'], dict(fixtures=evidence.tree(spec['after'], basis), base=report['base_protection']), 'actor changed protected bytes/modes/kinds/links or leaked residue')
        if request_path is not None:
            actual = request_path.read_text()
            same(normalized(decode(actual)) if type(request) is dict else actual, request, 'actor altered its input-only request/body')
        require(result.returncode == spec['code'], spec['label'] + ': unexpected exit ' + str(result.returncode) + ' ' + result.stderr[-2000:])
        require(not result.stderr if spec['code'] == 0 else not result.stdout, spec['label'] + ': wrong actor output stream')
        text = record['stdout'] if spec['code'] == 0 else record['stderr']
        kind = spec['kind']
        if item:
            if kind == 'emit':
                artifact.update(core=norm((directory / 'generated.vive').read_text()), map=normalized(decode((directory / 'source-map.json').read_text())))
            elif kind == 'unit-snapshot':
                artifact['snapshot'] = decode(text); evidence.check_snapshot(artifact['snapshot'], spec, source_plan, artifact)
            elif kind == 'reference':
                artifact['reference'] = decode(text); same(artifact['reference'], evidence.reference_expected(item), 'wrong original/edited Reference result')
            elif kind == 'rust-export':
                artifact['rust'] = text; (directory / 'generated.rs').write_text(result.stdout)
                artifact['observer'] = runtime.render_observer(item); (directory / 'observer.rs').write_text(artifact['observer'])
            elif kind == 'native': same(decode(text), evidence.native_expected(spec['row']), 'wrong original/edited native result')
        advance(spec, text); unchanged(); save()
        return text

    def cleanup():
        recorded = {row['path'] for row in report['cleanup']}
        for path in owned:
            if norm(path) in recorded: continue
            consumers = []
            for process in Path('/proc').iterdir():
                if process.name.isdigit():
                    try:
                        if (process / 'exe').resolve() == path: consumers.append(int(process.name))
                    except (OSError, RuntimeError): pass
            row = dict(path=norm(path), active_consumers=consumers, removed=False, recovered_allocated_bytes=0)
            if not consumers and path.is_file() and not path.is_symlink():
                require(path.parent.resolve().is_relative_to(out / 'units'), 'cleanup escaped owned runtime outputs')
                row['recovered_allocated_bytes'] = path.stat().st_blocks * 512; path.unlink(); row['removed'] = True
            elif not consumers and not path.exists(): row['removed'] = True
            report['cleanup'].append(row)
        report['recovered_allocated_bytes'] = sum(row['recovered_allocated_bytes'] for row in report['cleanup']); save()

    save()
    try:
        require('VIVE_LOOP_PROFILE' not in os.environ, 'tools run requires VIVE_LOOP_PROFILE unset')
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'actual Core build pin resolved elsewhere')
        unchanged(); same(git('diff', args.core_tools_built_from, report['source_revision'], '--', 'core'), '', 'Core differs from actual build')
        same(git('check-ignore', report['artifacts_relative']).strip(), report['artifacts_relative'], 'tools artifacts are not ignored')
        same(git('rev-parse', '--show-object-format').strip(), 'sha1', 'existing revision protocol requires Git SHA-1 objects')
        report['source_objects'] = {path: git('rev-parse', report['source_revision'] + ':' + path).strip() for path in evidence.DEPENDENCIES}
        for path, revision in evidence.FREEZES.items(): same(git('show', revision + ':' + path), (ROOT / path).read_text(), 'changed tools freeze')
        report['freezes'] = [dict(path=path, revision=revision) for path, revision in evidence.FREEZES.items()]
        plan, source_plan, behavior, providers = evidence.contracts()
        report['contracts'] = dict(plan=plan, source_plan=source_plan, behavior=behavior, providers=providers)
        report['fixture_corrections'] = decode(evidence.frozen(evidence.CORRECTIONS))
        report['base_protection'] = normalized({path: targets.capture_tree(ROOT / path) for path in (evidence.HOST, evidence.PROVIDER)})
        paths = [shutil.which(str(value)) for value in (sys.executable, args.lake, args.rustc)]
        require(all(paths), 'Python/Lake/Rust tool is unavailable')
        python, lake, rustc = [Path(path).absolute() for path in paths]
        tools = dict(python=norm(python), lake=norm(lake), rustc=norm(rustc), target='pending')
        preliminary = evidence.actor_program(plan, source_plan, behavior, providers, tools, basis, native=True)
        first = [event for event in preliminary if event['action'] == 'command'][:2]
        actor(first[0]); verbose = actor(first[1])
        hosts = [line.removeprefix('host: ') for line in verbose.splitlines() if line.startswith('host: ')]
        require(len(hosts) == 1 and re.fullmatch('[A-Za-z0-9_.-]+', hosts[0]) is not None, 'missing unique actual Rust target')
        tools['target'] = hosts[0]; report['tools'] = tools
        events = evidence.actor_program(plan, source_plan, behavior, providers, tools, basis, native=True)
        for event in events:
            if event['action'] == 'write': materialize(event)
            elif event['label'] not in ('lean-version', 'rustc-version'): actor(event)
        unchanged(); cleanup(); same(report['coverage'], evidence.COUNTS, 'incomplete host tools campaign')
        verify_artifacts(out, report['artifacts'], norm)
        report['artifacts_verified'] = True
        report['status'] = evidence.PASSED
        report['validated'] = evidence.validate_report(normalized(report), plan, source_plan, behavior, providers); save()
        print('PASS:204 tools actors/8 Core units/24 Reference/48 native;6 stale/2 invalid/1 schema/3 provider-free controls; '
              'recovered ' + str(report['recovered_allocated_bytes']) + ' allocated bytes')
        return 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error)); save()
        if isinstance(error, (KeyboardInterrupt, SystemExit)): raise
        print('FAIL:', error, file=sys.stderr); return 1
    finally:
        cleanup()


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--observe-direct':
        try: raise SystemExit(direct_inspect(sys.argv[2]))
        except (OSError, ValueError, RuntimeError) as error:
            print(json.dumps(dict(status='tool-error', message=str(error))), file=sys.stderr); raise SystemExit(3)
    raise SystemExit(main())
