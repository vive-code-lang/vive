#!/usr/bin/env python3
"""Qualify frozen Core A on original36 + controlled14, without a cost claim."""
import argparse
from copy import deepcopy
from importlib import import_module
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

e = import_module('surface.tests.host-ordering.algorithm.comparison_evidence')
support = import_module('surface.tests.host-ordering.algorithm.run_algorithm')
require, same, decode = e.require, e.same, e.decode


def implementation_state(out, fixtures):
    paths = {p: ROOT / p for p in e.ORIGINALS}
    for provider in fixtures:
        paths[provider['path']] = out / provider['id'] / 'provider.vive'
        paths['$RUN_ROOT/' + provider['id'] + '/control.vive'] = out / provider['id'] / 'control.vive'
    return {name: dict(kind='regular-file', canonical=str(p.resolve()), mode=format(stat.S_IMODE(p.lstat().st_mode), '04o'),
                      text=support.read_regular(p)) for name, p in paths.items()}


def active_consumers(path):
    """Check the exact owned executable and rustc command lines before deletion."""
    result = []
    for proc in Path('/proc').iterdir():
        if not proc.name.isdigit(): continue
        try:
            if (proc / 'exe').resolve() == path: result.append(int(proc.name)); continue
            argv = (proc / 'cmdline').read_bytes().split(b'\0')
            if argv and b'rustc' in Path(os.fsdecode(argv[0])).name.encode() and os.fsencode(path) in argv:
                result.append(int(proc.name))
        except (OSError, RuntimeError): pass
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from) is not None, 'supply the full actual Core build revision')
    out = args.artifacts.resolve(); relative = out.relative_to(ROOT).as_posix() if out.is_relative_to(ROOT) else ''
    e.c.artifact_relative(relative); out.mkdir(parents=True, exist_ok=False)
    report = dict(native_backend="c", status='running', commands=[], git_commands=[], artifacts=[], fixtures=[], cleanup=[], recovered_allocated_bytes=0,
        artifacts_relative=relative, artifacts_verified=False, coverage={k: 0 for k in e.COUNTS},
        source_compilation=False, source_execution=False, reference_execution=False, native_execution=False,
        environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'), RUSTUP_AUTO_INSTALL='0'),
        limits='Core A only: 36 original and 14 controlled literals, not Source compilation or new Source qualification. '
               'Diagnostic providers intentionally violate projection meaning; count-upper-bound uses the one-root wrapper. '
               'Original-object/allocator observers and native lowering remain trusted. Short-circuit outcomes are not call traces. '
               'No general semantic/purity/no-copy proof, timing/size ratio, tokenizer or whole-agent claim. '
               'Source/API/misuse/role cohorts and Core B remain separate. Retained paths normalize to $VIVE_ROOT/$RUN_ROOT.')
    env = {**os.environ, 'RUSTUP_AUTO_INSTALL': '0'}; artifacts = {}; owned = []

    def norm(text): return str(text).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')
    def normalized(value): return decode(norm(json.dumps(value)))
    def save():
        path = out / 'report.tmp'; path.write_text(norm(json.dumps(report, indent=2)) + '\n'); path.replace(out / 'report.json')
    def protection(): return normalized(implementation_state(out, report['fixtures']))
    def git(*argv):
        row = dict(label='git-' + str(len(report['git_commands'])), argv=list(map(norm, ['git', *argv])), cwd='$VIVE_ROOT')
        try: p = run_process(['git', *argv], cwd=ROOT, timeout=30)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            report['git_commands'].append(row); save(); raise
        row.update(returncode=p.returncode, stdout=norm(p.stdout), stderr=norm(p.stderr)); report['git_commands'].append(row); save()
        require(p.returncode == 0 and not p.stderr, 'comparison source guard failed: ' + p.stderr)
        return p.stdout
    def initializers(): return [dict(path=p, present=(ROOT / p).exists() or (ROOT / p).is_symlink()) for p in e.INITIALIZERS]
    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed during Core comparison')
        same(git('status', '--porcelain', '--', *e.DEPENDENCIES, *e.INITIALIZERS), '', 'guarded comparison dependency is dirty')
        require(not any(r['present'] for r in initializers()), 'unreviewed initializer appeared')
    def retire(path):
        if any(r['path'] == norm(path) for r in report['cleanup']): return
        require(path in owned and path.parent.resolve().is_relative_to(out), 'cleanup escaped owned Rust output')
        consumers = active_consumers(path)
        row = dict(path=norm(path), active_consumers=consumers, removed=False, recovered_allocated_bytes=0)
        if not consumers:
            if path.is_file() and not path.is_symlink():
                row['recovered_allocated_bytes'] = path.stat().st_blocks * 512; path.unlink(); row['removed'] = True
            elif not path.exists() and not path.is_symlink(): row['removed'] = True
        report['cleanup'].append(row); report['recovered_allocated_bytes'] = sum(r['recovered_allocated_bytes'] for r in report['cleanup']); save()
        require(row['removed'] is True, 'owned Rust output still active or not a regular file; retained')
    def cleanup():
        for path in owned:
            if any(r['path'] == norm(path) for r in report['cleanup']): continue
            try: retire(path)
            except BaseException as error:
                report.setdefault('cleanup_errors', []).append(type(error).__name__ + ': ' + str(error)); save()
    def actor(spec):
        unchanged()
        argv = [s.replace('$RUN_ROOT', str(out)).replace('$VIVE_ROOT', str(ROOT)) for s in spec['argv']]
        cwd = spec['cwd'].replace('$VIVE_ROOT', str(ROOT)); item = spec.get('unit')
        artifact = artifacts[item['id']] if item else None; kind = spec['kind']
        if kind == 'reference': report['reference_execution'] = True
        if kind == 'native': report['native_execution'] = True
        if kind == 'build':
            path = Path(argv[-1]); require(not path.exists() and not path.is_symlink(), 'Rust output was not fresh'); owned.append(path)
        row = dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], protected_before=protection())
        report['commands'].append(row); save(); same(row['protected_before'], report['protection'], 'protected source changed before actor')
        try: p = run_process(argv, cwd=cwd, timeout=180, env=env)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or '')); save()
            try: row['protected_after'] = protection()
            except BaseException as capture_error: row['protected_after_error'] = type(capture_error).__name__ + ': ' + str(capture_error)
            try: unchanged()
            except BaseException as guard_error: row['post_guard_error'] = str(guard_error)
            save(); raise
        row.update(returncode=p.returncode, stdout=norm(p.stdout), stderr=norm(p.stderr)); save()
        row['protected_after'] = protection(); save(); unchanged()
        same(row['protected_after'], report['protection'], 'actor changed protected source/provider')
        require(type(p.returncode) is int and p.returncode == 0 and not p.stderr, spec['label'] + ': ' + str(p.returncode) + ' ' + p.stderr[-2000:])
        if kind == 'rust-version':
            hosts = [s.removeprefix('host: ') for s in row['stdout'].splitlines() if s.startswith('host: ')]
            require(len(hosts) == 1 and re.fullmatch('[A-Za-z0-9_.-]+', hosts[0]) is not None, 'missing unique Rust host target')
            report['tools']['target'] = hosts[0]
        elif kind == 'snapshot': artifact['snapshot'] = decode(row['stdout'])
        elif kind == 'reference': artifact['reference'] = decode(row['stdout'])
        elif kind == 'export':
            artifact['rust'] = row['stdout']
            with (out / item['id'] / 'generated.rs').open('x') as stream: stream.write(p.stdout)
        e.check_output(spec, row, report, plan, controlled, old, behavior, providers, artifacts)
        if kind == 'native' and spec['retire_after']: retire(Path(argv[0]))
        save()
    save()
    try:
        require(report['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        report['initializers_before'] = initializers(); report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'actual build pin resolved elsewhere')
        unchanged(); same(git('diff', args.core_tools_built_from, report['source_revision'], '--', 'core'), '', 'Core differs from actual build')
        same(git('check-ignore', relative).strip(), relative, 'comparison artifacts not ignored')
        report['source_objects'] = {p: git('rev-parse', report['source_revision'] + ':' + p).strip() for p in e.DEPENDENCIES}
        for p, revision in e.FREEZES.items(): same(git('show', revision + ':' + p), support.read_regular(ROOT / p), 'changed frozen comparison input')
        report['freezes'] = [dict(path=p, revision=r) for p, r in e.FREEZES.items()]
        plan, controlled, old, behavior = e.contracts(); report['contracts'] = dict(plan=plan, controlled=controlled, source_plan=old, behavior=behavior)
        providers = {}
        for item in e.units(controlled, behavior):
            directory = out / item['id']; directory.mkdir(); provider = e.fixture(item, controlled, relative)
            providers[item['id']] = provider; report['fixtures'].append(provider)
            artifact = dict(id=item['id'], core=e.frozen(e.CONTROL), inputs=e.reference_inputs(item), observer=e.render_observer(item))
            artifacts[item['id']] = artifact; report['artifacts'].append(artifact)
            for name, text in [('control.vive', artifact['core']), ('provider.vive', provider['text']),
                               ('inputs.json', json.dumps(artifact['inputs']) + '\n'), ('observer.rs', artifact['observer'])]:
                with (directory / name).open('x', encoding='utf-8') as stream: stream.write(text)
        report['protection'] = protection(); save()
        paths = [shutil.which(str(v)) for v in (args.lake, args.rustc)]; require(all(paths), 'comparison tool unavailable')
        lake, rustc = [Path(p).absolute() for p in paths]; report['tools'] = dict(lake=norm(lake), rustc=norm(rustc), target='pending')
        preliminary = e.obligations(report, controlled, behavior); actor(preliminary[0]); actor(preliminary[1])
        for spec in e.obligations(report, controlled, behavior)[2:]: actor(spec)
        for item in e.units(controlled, behavior):
            directory = out / item['id']; artifact = artifacts[item['id']]
            for filename, key in [('control.vive', 'core'), ('generated.rs', 'rust'), ('observer.rs', 'observer')]:
                same(norm(support.read_regular(directory / filename)), artifact[key], 'final source artifact changed')
            same(decode(support.read_regular(directory / 'inputs.json')), artifact['inputs'], 'final input tape changed')
        same(protection(), report['protection'], 'final protected sources changed')
        report['artifacts_verified'] = True; unchanged(); cleanup(); report['initializers_after'] = initializers()
        report['status'] = e.PASSED; report['coverage'] = deepcopy(e.COUNTS)
        report['validated'] = e.validate_report(normalized(report), plan, controlled, old, behavior); save()
        print('PASS: Core A only; original36 + controlled14; 50 Reference/100 native O0/O3/30 retired Rust outputs; no cost claim')
        return 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error)); save()
        if isinstance(error, (KeyboardInterrupt, SystemExit)): raise
        print('FAIL:', error, file=sys.stderr); return 1
    finally: cleanup()


if __name__ == '__main__': raise SystemExit(main())
