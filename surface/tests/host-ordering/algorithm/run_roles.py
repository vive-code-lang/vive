#!/usr/bin/env python3
"""Qualify the frozen correct role cohort, then separately admitted mutants."""
import argparse
from copy import deepcopy
from importlib import import_module
import json
import os
from pathlib import Path
import re
import shutil
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

e = import_module('surface.tests.host-ordering.algorithm.role_evidence')
support = import_module('surface.tests.host-ordering.algorithm.run_accessors')
require, same, decode = e.require, e.same, e.decode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from) is not None, 'supply the full actual Core build revision')
    out = args.artifacts.resolve()
    require(out.is_relative_to(ROOT / '.local') and out != ROOT / '.local', 'use an isolated ignored directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(native_backend="c", status='running', commands=[], git_commands=[], artifacts=[], cleanup=[], recovered_allocated_bytes=0,
        artifacts_verified=False, artifacts_relative=out.relative_to(ROOT).as_posix(), coverage={k: 0 for k in e.COUNTS},
        source_execution=False, reference_execution=False, native_execution=False,
        environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'), RUSTUP_AUTO_INSTALL='0'),
        limits='Six correct asymmetric rows and five separately admitted scalar-routing mutants per style. '
               'Two emission styles share one Source wrapper; observers and compiler transport are trusted. '
               'Mutants change generated Core, not frozen Source, and retain the original relative provider import. '
               'No exhaustive miscompilation, purity/no-copy, performance or token-efficiency claim.')
    env = {**os.environ, 'RUSTUP_AUTO_INSTALL': '0'}
    owned, artifacts = [], {}

    def norm(text): return str(text).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')
    def normalized(value): return decode(norm(json.dumps(value)))
    def save():
        path = out / 'report.tmp'; path.write_text(norm(json.dumps(report, indent=2)) + '\n'); path.replace(out / 'report.json')
    def protection(): return normalized(support.implementation_state())
    def git(*argv):
        row = dict(label='git-' + str(len(report['git_commands'])), argv=list(map(norm, ['git', *argv])), cwd='$VIVE_ROOT')
        try: p = run_process(['git', *argv], cwd=ROOT, timeout=30)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            report['git_commands'].append(row); save(); raise
        row.update(returncode=p.returncode, stdout=norm(p.stdout), stderr=norm(p.stderr)); report['git_commands'].append(row); save()
        require(p.returncode == 0 and not p.stderr, 'role source guard failed: ' + p.stderr)
        return p.stdout
    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed during role campaign')
        same(git('status', '--porcelain', '--', *e.DEPENDENCIES, *e.INITIALIZERS), '', 'guarded role dependency is dirty')
        require(not any((ROOT / p).exists() or (ROOT / p).is_symlink() for p in e.INITIALIZERS), 'unreviewed initializer appeared')
    def actor(spec):
        unchanged()
        argv = [s.replace('$RUN_ROOT', str(out)).replace('$VIVE_ROOT', str(ROOT)) for s in spec['argv']]
        cwd = spec['cwd'].replace('$VIVE_ROOT', str(ROOT)); item = spec.get('unit'); artifact = None
        if item:
            directory = out / item['id']; core_path = out / item['core_relative']
            if spec['kind'] == 'emit':
                directory.mkdir(); artifact = dict(id=item['id']); artifacts[item['id']] = artifact; report['artifacts'].append(artifact)
            elif item['cohort'] == 'mutant' and spec['kind'] == 'admit':
                parent = artifacts[item['parent']]; parent_path = core_path.parent / 'generated.vive'
                raw = support.read_regular(parent_path); same(norm(raw), parent['core'], 'correct Core changed before mutation')
                require(parent_path.parent == core_path.parent, 'mutation changed the import base directory')
                changed, edit = e.mutate_core(raw, item['mutation']['argument_order'])
                directory.mkdir()
                with core_path.open('x') as stream: stream.write(changed)
                artifact = dict(id=item['id'], core=norm(changed), mutation=dict(parent=item['parent'], **edit))
                artifacts[item['id']] = artifact; report['artifacts'].append(artifact); save()
            else: artifact = artifacts[item['id']]
            if spec['kind'] == 'reference':
                artifact['inputs'] = e.a.reference_inputs(item); (directory / 'inputs.json').write_text(json.dumps(artifact['inputs']) + '\n')
                report['source_execution'] = report['reference_execution'] = True
            if spec['kind'] == 'build': owned.append(Path(argv[-1]))
            if spec['kind'] == 'native': report['native_execution'] = True
        row = dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], protected_before=protection())
        same(row['protected_before'], report['protection'], 'implementation changed before actor')
        try: p = run_process(argv, cwd=cwd, timeout=180, env=env)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            report['commands'].append(row); save()
            try: row['protected_after'] = protection()
            except BaseException as capture_error: row['protected_after_error'] = str(capture_error)
            save(); raise
        row.update(returncode=p.returncode, stdout=norm(p.stdout), stderr=norm(p.stderr)); report['commands'].append(row); save()
        row['protected_after'] = protection(); save(); same(row['protected_after'], report['protection'], 'actor changed protected implementation')
        require(p.returncode == 0 and not p.stderr, spec['label'] + ': ' + str(p.returncode) + ' ' + p.stderr[-2000:])
        text, kind = row['stdout'], spec['kind']
        if kind == 'provider': e.check_snapshot(decode(text), old_plan)
        elif kind == 'api': same(decode(text), e.a.expected_api(wrapper_plan, old_plan, 'compare_names'), 'wrong selected API')
        elif kind == 'check': same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', functions=12, core_admission='not-run'), 'wrong Source check')
        elif kind == 'context': e.check_context(decode(text), wrapper_plan, old_plan, report['source_objects'][e.SOURCE])
        elif kind == 'admit': require(text.startswith('checked '), 'actual Core admission missing')
        elif kind == 'emit':
            artifact.update(core=norm(support.read_regular(core_path)), map=normalized(decode(support.read_regular(directory / 'source-map.json'))))
            e.mutate_core(artifact['core'], ['condition', 'field', 'segment'])
        elif kind == 'snapshot':
            artifact['snapshot'] = decode(text); e.check_snapshot(artifact['snapshot'], old_plan, item, artifact)
            if item['cohort'] == 'mutant': same(artifact['snapshot']['interface'], artifacts[item['parent']]['snapshot']['interface'], 'mutant changed full ABI')
        elif kind == 'reference':
            artifact['reference'] = decode(text); same(artifact['reference'], e.reference_expected(item, plan), 'wrong frozen Reference words')
        elif kind == 'export':
            artifact['rust'] = text; (directory / 'generated.rs').write_text(p.stdout)
            artifact['observer'] = e.a.observer.render_observer(item['wrapper'], item['rows']); (directory / 'observer.rs').write_text(artifact['observer'])
        elif kind == 'native': same(decode(text), e.native_expected(item, spec['row'], plan), 'wrong literal native words')
        unchanged(); save(); return text
    def cleanup():
        recorded = {r['path'] for r in report['cleanup']}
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
                require(path.parent.resolve().is_relative_to(out), 'cleanup escaped owned output')
                row['recovered_allocated_bytes'] = path.stat().st_blocks * 512; path.unlink(); row['removed'] = True
            elif not consumers and not path.exists(): row['removed'] = True
            report['cleanup'].append(row)
        report['recovered_allocated_bytes'] = sum(r['recovered_allocated_bytes'] for r in report['cleanup']); save()
    save()
    try:
        require(report['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        report['initializers_before'] = [dict(path=p, present=(ROOT / p).exists() or (ROOT / p).is_symlink()) for p in e.INITIALIZERS]
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'tool pin resolved elsewhere')
        unchanged(); same(git('diff', args.core_tools_built_from, report['source_revision'], '--', 'core'), '', 'Core differs from actual build')
        same(git('check-ignore', report['artifacts_relative']).strip(), report['artifacts_relative'], 'artifacts not ignored')
        report['source_objects'] = {p: git('rev-parse', report['source_revision'] + ':' + p).strip() for p in e.DEPENDENCIES}
        for p, rev in e.FREEZES.items(): same(git('show', rev + ':' + p), (ROOT / p).read_text(), 'changed frozen role source')
        report['freezes'] = [dict(path=p, revision=r) for p, r in e.FREEZES.items()]
        plan, wrapper_plan, old_plan = e.contracts(); report['contracts'] = dict(plan=plan, wrapper_plan=wrapper_plan, source_plan=old_plan)
        report['protection'] = protection()
        paths = [shutil.which(str(v)) for v in (sys.executable, args.lake, args.rustc)]; require(all(paths), 'role tool unavailable')
        python, lake, rustc = [Path(p).absolute() for p in paths]
        report['tools'] = dict(python=norm(python), lake=norm(lake), rustc=norm(rustc), target='pending')
        specs = e.obligations(report, plan, wrapper_plan, old_plan); actor(specs[0]); verbose = actor(specs[1])
        hosts = [s.removeprefix('host: ') for s in verbose.splitlines() if s.startswith('host: ')]
        require(len(hosts) == 1 and re.fullmatch('[A-Za-z0-9_.-]+', hosts[0]) is not None, 'missing unique Rust host target')
        report['tools']['target'] = hosts[0]
        for spec in e.obligations(report, plan, wrapper_plan, old_plan)[2:]: actor(spec)
        for item in e.units(plan, wrapper_plan):
            artifact = artifacts[item['id']]; directory = out / item['id']
            same(norm(support.read_regular(out / item['core_relative'])), artifact['core'], 'final Core artifact changed')
            for filename, key in (('generated.rs', 'rust'), ('observer.rs', 'observer')):
                same(norm(support.read_regular(directory / filename)), artifact[key], 'final Rust artifact changed')
            same(decode(support.read_regular(directory / 'inputs.json')), artifact['inputs'], 'final input tape changed')
            if item['cohort'] == 'correct': same(normalized(decode(support.read_regular(directory / 'source-map.json'))), artifact['map'], 'original Source map changed')
        report['artifacts_verified'] = True; unchanged(); cleanup()
        report['initializers_after'] = [dict(path=p, present=(ROOT / p).exists() or (ROOT / p).is_symlink()) for p in e.INITIALIZERS]
        report['coverage'] = deepcopy(e.COUNTS); report['status'] = e.PASSED
        report['validated'] = e.validate_report(normalized(report), plan, wrapper_plan, old_plan); save()
        print('PASS:correct12 Reference/24 native; separate10 admitted mutants/10 Reference/10 native;14 Rust builds')
        return 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error)); save()
        if isinstance(error, (KeyboardInterrupt, SystemExit)): raise
        print('FAIL:', error, file=sys.stderr); return 1
    finally: cleanup()


if __name__ == '__main__': raise SystemExit(main())
