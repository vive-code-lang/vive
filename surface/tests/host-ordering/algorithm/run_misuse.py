#!/usr/bin/env python3
"""Check three frozen binding refusals and one original direct-Core word input.

This does not execute a Source program, export native code, or refresh tools.
Core admission is mandatory setup; only exact S_LIBRARY is an intended refusal.
"""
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

e = import_module('surface.tests.host-ordering.algorithm.misuse_evidence')
support = import_module('surface.tests.host-ordering.algorithm.run_algorithm')
require, same, decode = e.require, e.same, e.decode


def capture_tools(paths):
    """Observe executable identity/stability, not authenticity or process tracing."""
    result = {}
    for name, value in paths.items():
        path = Path(value).absolute(); canonical = path.resolve(strict=True); info = canonical.stat()
        require(stat.S_ISREG(info.st_mode) and info.st_mode & 0o111, 'tool is not an executable regular file')
        result[name] = dict(path=str(path), canonical=str(canonical), kind='regular-file',
            mode=format(stat.S_IMODE(info.st_mode), '04o'), device=info.st_dev, inode=info.st_ino,
            size=info.st_size, mtime_ns=info.st_mtime_ns)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from) is not None, 'supply the full actual Core build revision')
    out = args.artifacts.resolve(); relative = out.relative_to(ROOT).as_posix() if out.is_relative_to(ROOT) else ''
    e.relative_root(relative); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], git_commands=[], artifacts_relative=relative,
        coverage={k: 0 for k in e.COUNTS}, source_runtime_execution=False, native_execution=False,
        reference_execution=False, artifacts_verified=False,
        environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE')),
        limits='Three informed Core-valid binding variants, four Source operations and two publication states. '
               'Separate original direct-Core UINT64_MAX input observes ordinary error through Reference only. '
               'No native execution, Source-runtime observation, compiler refresh, semantic proof or performance claim. '
               'Git/checked snapshots and executable stats are trusted observations, not tool authentication or tracing. '
               'Paths in all retained streams are normalized to $VIVE_ROOT/$RUN_ROOT; no binary outputs are created.')
    tool_paths = {}

    def norm(text): return str(text).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')
    def normalized(value): return decode(norm(json.dumps(value)))
    def save():
        path = out / 'report.tmp'; path.write_text(norm(json.dumps(report, indent=2)) + '\n'); path.replace(out / 'report.json')
    def git(*argv):
        row = dict(label='git-' + str(len(report['git_commands'])), argv=list(map(norm, ['git', *argv])), cwd='$VIVE_ROOT')
        try: p = run_process(['git', *argv], cwd=ROOT, timeout=30)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            report['git_commands'].append(row); save(); raise
        row.update(returncode=p.returncode, stdout=norm(p.stdout), stderr=norm(p.stderr)); report['git_commands'].append(row); save()
        require(p.returncode == 0 and not p.stderr, 'misuse source guard failed: ' + p.stderr)
        return p.stdout
    def initializers(): return [dict(path=p, present=(ROOT / p).exists() or (ROOT / p).is_symlink()) for p in e.INITIALIZERS]
    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed during misuse gate')
        same(git('status', '--porcelain', '--', *e.DEPENDENCIES, *e.INITIALIZERS), '', 'guarded misuse dependency is dirty')
        require(not any(r['present'] for r in initializers()), 'unreviewed package initializer appeared')
    def protection():
        return normalized(dict(originals={p: e.targets.capture_tree(ROOT / p) for p in (e.SOURCE, e.PROVIDER, e.HOST)},
            fixtures={f['id']: e.targets.capture_tree(out / f['id']) for f in report['fixtures']},
            direct_inputs=e.targets.capture_tree(out / 'direct-inputs.json')))
    def products(spec):
        pub = spec['publication']
        return normalized({p: e.targets.capture_tree(out / pub['directory'] / p) for p in plan['publication_matrix'][pub['state']]})
    def tool_state(): return normalized(capture_tools(tool_paths))
    def actor(spec):
        unchanged()
        argv = [s.replace('$RUN_ROOT', str(out)).replace('$VIVE_ROOT', str(ROOT)) for s in spec['argv']]
        cwd = spec['cwd'].replace('$VIVE_ROOT', str(ROOT))
        row = dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], protected_before=protection(), tools_before=tool_state())
        report['commands'].append(row); save()
        same(row['protected_before'], report['protection'], 'protected file changed before actor')
        same(row['tools_before'], report['tool_state'], 'executable changed before actor')
        if spec['kind'] == 'refusal': row['products_before'] = products(spec)
        if spec['kind'] == 'reference': report['reference_execution'] = True
        save()
        try: p = run_process(argv, cwd=cwd, timeout=180)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            save()
            for name, capture in [('protected_after', protection), ('tools_after', tool_state)]:
                try: row[name] = capture()
                except BaseException as capture_error: row[name + '_error'] = type(capture_error).__name__ + ': ' + str(capture_error)
            if spec['kind'] == 'refusal':
                try: row['products_after'] = products(spec)
                except BaseException as capture_error: row['products_after_error'] = str(capture_error)
            try: unchanged()
            except BaseException as guard_error: row['post_guard_error'] = str(guard_error)
            save(); raise
        row.update(returncode=p.returncode, stdout=norm(p.stdout), stderr=norm(p.stderr)); save()
        row['protected_after'] = protection(); row['tools_after'] = tool_state()
        if spec['kind'] == 'refusal': row['products_after'] = products(spec)
        save(); unchanged()
        same(row['protected_after'], report['protection'], 'actor changed protected source/product state')
        same(row['tools_after'], report['tool_state'], 'actor changed executable state')
        e.check_output(spec, row, plan, old, behavior, fixtures)
        if spec['kind'] == 'reference': report['direct_reference'] = decode(row['stdout'])
        save()
    def write(path, text, mode=0o640):
        with path.open('x', encoding='utf-8') as stream: stream.write(text)
        path.chmod(mode)
    save()
    try:
        report['initializers_before'] = initializers()
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'actual build pin resolved elsewhere')
        unchanged(); same(git('diff', args.core_tools_built_from, report['source_revision'], '--', 'core'), '', 'Core differs from actual build')
        same(git('check-ignore', relative).strip(), relative, 'artifacts not ignored')
        report['source_objects'] = {p: git('rev-parse', report['source_revision'] + ':' + p).strip() for p in e.DEPENDENCIES}
        for p, revision in e.FREEZES.items(): same(git('show', revision + ':' + p), support.read_regular(ROOT / p), 'changed frozen misuse input')
        report['freezes'] = [dict(path=p, revision=r) for p, r in e.FREEZES.items()]
        plan, old, behavior = e.contracts(); report['contracts'] = dict(plan=plan, source_plan=old, behavior=behavior)
        report['fixtures'] = [e.fixture(c, plan, relative) for c in plan['refusal_cases']]
        fixtures = {f['id']: f for f in report['fixtures']}
        for item in report['fixtures']:
            directory = out / item['id']; directory.mkdir(); directory.chmod(0o750)
            for name, text in (('source.vive', item['source']), ('provider.vive', item['provider'])): write(directory / name, text)
        for pub in e.publications(plan):
            directory = out / pub['directory']; directory.mkdir(); directory.chmod(0o750)
            for name, state in plan['publication_matrix'][pub['state']].items():
                if state['kind'] == 'regular-file': write(directory / name, state['utf8'], int(state['mode'], 8))
        report['direct_inputs'] = e.direct_inputs(plan, behavior); write(out / 'direct-inputs.json', json.dumps(report['direct_inputs']) + '\n')
        report['protection'] = protection()
        paths = [shutil.which(str(v)) for v in (sys.executable, args.lake)]; require(all(paths), 'misuse tool unavailable')
        python, lake = [Path(p).absolute() for p in paths]; report['tools'] = dict(python=norm(python), lake=norm(lake))
        tool_paths = dict(python=python, lake=lake, vive=ROOT / 'core/.lake/build/bin/vive', declarations=ROOT / 'core/.lake/build/bin/declarations')
        report['tool_state'] = tool_state(); save()
        for spec in e.obligations(report, plan): actor(spec)
        same(protection(), report['protection'], 'final protected files changed'); same(tool_state(), report['tool_state'], 'final executable changed')
        report['artifacts_verified'] = True; unchanged(); report['initializers_after'] = initializers()
        report['status'] = e.PASSED; report['coverage'] = deepcopy(e.COUNTS)
        report['validated'] = e.validate_report(normalized(report), plan, old, behavior); save()
        print('PASS: 24 Source S_LIBRARY refusals; 8 Core admissions/8 snapshots; 1 separate direct-Core Reference ordinary error; no native execution')
        return 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error)); save()
        if isinstance(error, (KeyboardInterrupt, SystemExit)): raise
        print('FAIL:', error, file=sys.stderr); return 1


if __name__ == '__main__': raise SystemExit(main())
