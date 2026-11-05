#!/usr/bin/env python3
"""Replay only the two frozen projection-group tool histories.

This receiver executes public Source tools and checked Core declaration queries,
never provider procedures, Reference, native code or a tokenizer. Synthetic
receipts exercise validation only. Existing Git-blob editor identities are
recomputed from exact text and original canonical path bases.
"""
import argparse
from functools import lru_cache
import hashlib
from importlib import import_module
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import shutil
import stat
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

runtime = import_module('surface.tests.projection-catalog.runtime')
require, same, decode = runtime.require, runtime.same, runtime.decode
journal_api = runtime.journal_api
HERE, PIN = runtime.HERE, runtime.PIN
PROVIDER, HOST, SOURCE_PLAN = runtime.c.PROVIDER, runtime.c.HOST, runtime.c.OLD_PLAN
FREEZES = {path: pin for path, pin in runtime.FREEZES.items()
           if path.startswith(HERE) or path in (PROVIDER, HOST, SOURCE_PLAN)}
DEPENDENCIES = tuple(dict.fromkeys((*[p for p in runtime.DEPENDENCIES if p not in runtime.FREEZES or p.endswith('.py')],
                                   *FREEZES, HERE + 'tools.py')))
INITIALIZERS = runtime.INITIALIZERS
COMMENT = '# catalogue freshness comment\n'
PASSED = 'passed-projection-catalog-two-tool-histories'
COUNTS = dict(commands=21, histories=2, provider_admissions=4, provider_snapshots=4,
              source_checks=2, full_APIs=2, selected_APIs=2, inspections=3,
              stale_edit_refusals=1, whole_graph_refusals=1,
              Reference_observations=0, native_observations=0, builds=0)
LIMITS = ('Two frozen tool histories only; no Source behavior, provider execution, '
          'Reference/native execution, binary builds, context-origin cohort, cost or general freshness claim.')


@lru_cache(maxsize=7)
def frozen(path):
    require(path in FREEZES, 'unknown frozen tool input')
    return runtime.rt.git_read('show', FREEZES[path] + ':' + path)


def contracts():
    value = dict(packet=decode(frozen(HERE + 'cases.json')),
                 refusals=decode(frozen(HERE + 'rejections.json')),
                 source_plan=decode(frozen(SOURCE_PLAN)))
    same([row['id'] for row in value['refusals']['tool_controls']],
         ['provider-body-comment-makes-edit-stale', 'imported-unreachable-resource-is-still-a-mixture'],
         'changed frozen tool histories')
    return value


def body(source):
    """Literal packet boundary, independent of the parser under test."""
    header = 'pub run(mode:Case, view order:host Order, view index:host Index)->CountRead '
    require(source.count(header) == 1 and source.endswith('}\n'), 'changed frozen run boundary')
    result = source.split(header, 1)[1][:-1]
    require(result.startswith('{') and result.endswith('}'), 'missing frozen body')
    return result


def provider_text(relative, identity, changed=False):
    runtime.c.artifact_relative(relative)
    original = frozen(PROVIDER)
    prefix = 'import ../../../../core/bench/defradb-ordering/host.vive\n'
    require(original.count(prefix) == 1 and original.startswith(prefix), 'changed original provider import')
    target = posixpath.relpath(HOST, relative + '/fixtures/' + identity)
    result = original.replace(prefix, 'import ' + target + '\n', 1)
    return result + (COMMENT if changed and identity == 'stale' else '')


def expected_tree(f, relative, changed):
    result = {}
    def directory(name): result[name] = dict(kind='directory', mode='0750')
    directory('fixtures'); directory('requests')
    for identity, history in zip(('stale', 'mixture'), f['refusals']['tool_controls']):
        directory('fixtures/' + identity)
        texts = {**history['files'], 'provider.vive': provider_text(relative, identity, changed)}
        for name, text in texts.items():
            path = 'fixtures/' + identity + '/' + name
            result[path] = dict(kind='regular-file', canonical='$RUN_ROOT/' + path, mode='0640', text=text)
    result['requests/body.vive'] = dict(kind='regular-file', canonical='$RUN_ROOT/requests/body.vive',
        mode='0640', text=body(f['refusals']['tool_controls'][0]['files']['source.vive']))
    return result


def originals():
    return {'$VIVE_ROOT/' + p: dict(kind='regular-file', canonical='$VIVE_ROOT/' + p,
        mode='0644', text=frozen(p)) for p in (PROVIDER, HOST)}


def closure(report, identity, changed):
    entry = '$RUN_ROOT/fixtures/' + identity + '/provider.vive'
    return [[entry, provider_text(report['artifacts_relative'], identity, changed)],
            ['$VIVE_ROOT/' + HOST, frozen(HOST)]]


def path_basis(report):
    value = report['path_basis']
    require(type(value) is dict and set(value) == {'repository', 'artifacts'}, 'missing original path basis')
    result = {}
    for name, parts in value.items():
        require(type(parts) is list and len(parts) > 1 and parts[0] == '/' and
                all(type(p) is str and p and '/' not in p and p not in ('.', '..') and '\0' not in p
                    for p in parts[1:]), 'invalid canonical path components')
        result[name] = str(PurePosixPath(*parts))
    same(result['artifacts'], result['repository'] + '/' + report['artifacts_relative'], 'wrong original run path')
    return result


def blob(text):
    raw = text.encode('utf-8')
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def revisions(report, f, identity, changed):
    """Use existing public editor Git-blob protocols, not a new identity."""
    basis = path_basis(report)
    def expand(text):
        return text.replace('$RUN_ROOT', basis['artifacts']).replace('$VIVE_ROOT', basis['repository'])
    sources = closure(report, identity, changed)
    manifest = dict(entry=expand(sources[0][0]), sources=[[expand(p), expand(t)] for p, t in sources])
    provider = blob('vive-core-provider-source-v1\0' + json.dumps(manifest, ensure_ascii=False, sort_keys=True, separators=(',', ':')))
    files = f['refusals']['tool_controls'][0 if identity == 'stale' else 1]['files']
    source = (blob(files['source.vive']) if len(files) == 1 else
              blob('vive-module-source-graph-v1\0' + json.dumps(files, sort_keys=True, separators=(',', ':'), ensure_ascii=False)))
    combined = blob('vive-provider-bound-edit-v1\0' + json.dumps([source, provider], separators=(',', ':')))
    return provider, combined


def obligations(report, f):
    tools = report['tools']; result = []
    def add(label, argv, kind, identity='stale', changed=False, cwd='$VIVE_ROOT'):
        result.append(dict(label=label, argv=argv, kind=kind, identity=identity,
                           changed=changed, cwd=cwd, timeout=30 if kind in ('python', 'lean') else 180))
    def provider(identity, phase, changed):
        entry = '$RUN_ROOT/fixtures/' + identity + '/provider.vive'
        add(identity + '-admit-' + phase, ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', entry], 'admit', identity, changed)
        add(identity + '-snapshot-' + phase, ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', entry], 'snapshot', identity, changed)
    def source(identity, phase, changed):
        entry = '$RUN_ROOT/fixtures/' + identity + '/source.vive'
        options = ['--core-library', '$RUN_ROOT/fixtures/' + identity + '/provider.vive', '--core-query', 'compiled', '--lake', tools['lake']]
        prefix = [tools['python'], '$VIVE_ROOT/surface/vive']
        add(identity + '-check-' + phase, [*prefix, 'check', entry, *options], 'check' if identity == 'stale' else 'refuse', identity, changed)
        if identity == 'stale':
            for selection, extra in (('full', []), ('selected', ['--entry', 'run'])):
                add(identity + '-' + selection + '-api-' + phase, [*prefix, 'api', entry, *extra, *options], 'api', identity, changed)
    def inspect(identity, phase, changed):
        entry = '$RUN_ROOT/fixtures/' + identity + '/source.vive'
        options = ['--core-library', '$RUN_ROOT/fixtures/' + identity + '/provider.vive', '--core-query', 'compiled', '--lake', tools['lake']]
        add(identity + '-inspect-' + phase, [tools['python'], '$VIVE_ROOT/surface/vive', 'edit', 'inspect', entry, '--entry', 'run', *options], 'inspect', identity, changed)
    add('python-version', [tools['python'], '--version'], 'python')
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean', cwd='$VIVE_ROOT/core')
    provider('stale', 'before', False); source('stale', 'before', False); inspect('stale', 'before', False)
    provider('stale', 'after', True)
    add('stale-apply', [tools['python'], '$VIVE_ROOT/surface/vive', 'edit', 'apply', '$RUN_ROOT/fixtures/stale/source.vive',
        '--entry', 'run', '--expect', revisions(report, f, 'stale', False)[1], '--body-file', '$RUN_ROOT/requests/body.vive',
        '--core-library', '$RUN_ROOT/fixtures/stale/provider.vive', '--core-query', 'compiled', '--lake', tools['lake']], 'stale', changed=True)
    inspect('stale', 'after', True); source('stale', 'after', True)
    provider('mixture', 'before', True); source('mixture', 'only', True); inspect('mixture', 'only', True); provider('mixture', 'after', True)
    require(len(result) == COUNTS['commands'], 'changed actor count')
    return result


def check_diagnostic(value, code, f):
    require(type(value) is dict and set(value) <= {'code', 'message', 'line', 'column', 'source'}, 'malformed diagnostic')
    same(value['code'], code, 'wrong diagnostic code')
    require(type(value['message']) is str and value['message'], 'missing diagnostic message')
    require(all(type(value.get(k)) is int and value[k] > 0 for k in ('line', 'column')), 'invalid diagnostic coordinates')
    text = f['refusals']['tool_controls'][1]['files']['source.vive'].splitlines()
    require(value['line'] <= len(text) and value['column'] <= len(text[value['line'] - 1]) + 1, 'diagnostic outside source')
    same(value.get('source'), 'source.vive', 'wrong diagnostic source')


def check_inspection(value, spec, report, f):
    failed = spec['identity'] == 'mixture'
    expected_keys = {'entry', 'revision', 'body', 'profile', 'experiment', 'revision_scope',
                     'provider_revision', 'core_admission', 'boundaries', 'validation'} | ({'diagnostic'} if failed else set())
    same(sorted(value), sorted(expected_keys), 'wrong inspection schema')
    provider, combined = revisions(report, f, spec['identity'], spec['changed'])
    files = f['refusals']['tool_controls'][1 if failed else 0]['files']
    expected = dict(entry='run', revision=combined, body=body(files['source.vive']),
        profile='scalar-0' if failed else 'scalar-0-readonly-host', experiment='provider-bound-edit-v1',
        revision_scope='surface-source-graph-and-core-provider-closure', provider_revision=provider,
        core_admission='not-run', validation='surface-check-failed' if failed else 'surface-check-passed',
        boundaries=dict(public_editor='unchanged', source='one root body only',
            provider='checked source declarations; no provider operation executed',
            unbound='compiler, foreign implementations, tests and intent',
            publication='single-file replace; noncooperating writers may race final checks'))
    same({k: value[k] for k in expected}, expected, 'wrong provider-aware inspection')
    if failed: check_diagnostic(value['diagnostic'], 'S_VIEW', f)


def validate_actor(spec, row, report, f):
    require(type(row) is dict and 'outcome' not in row, 'incomplete actor')
    for key in ('label', 'argv', 'cwd', 'timeout'): same(row[key], spec[key], 'wrong actor ' + key)
    require(type(row['returncode']) is int and type(row['stdout']) is str and type(row['stderr']) is str, 'lost actor status/streams')
    want = expected_tree(f, report['artifacts_relative'], spec['changed'])
    same(row['tree_before'], want, 'changed pre-actor files/modes/inventory')
    same(row['tree_after'], want, 'actor changed files/modes or left residue')
    same(row['originals_before'], originals(), 'changed original input before actor')
    same(row['originals_after'], originals(), 'changed original input after actor')
    kind = spec['kind']
    if kind in ('stale', 'refuse'):
        same([row['returncode'], row['stdout']], [2, ''], 'not an ordinary tool refusal')
        answer = decode(row['stderr']); same(answer['status'], 'rejected', 'tool failure is not a refusal')
        if kind == 'stale':
            same(sorted(answer), ['code', 'message', 'status'], 'wrong edit refusal schema')
            same(answer['code'], 'E_STALE', 'wrong editor refusal')
            require(type(answer['message']) is str and answer['message'], 'missing edit diagnostic')
        else:
            same(sorted(answer), ['diagnostic', 'status'], 'wrong Source refusal schema')
            check_diagnostic(answer['diagnostic'], 'S_VIEW', f)
        return
    same([row['returncode'], row['stderr']], [0, ''], 'actor failed or wrote stderr')
    text = row['stdout']
    if kind == 'python': require(re.fullmatch(r'Python 3\.[0-9]+\.[0-9]+\n', text) is not None, 'missing Python identity')
    elif kind == 'lean': require(text.startswith('Lean (version ') and text.endswith('\n'), 'missing Lean identity')
    elif kind == 'admit': require(text.startswith('checked ') and text.endswith('\n'), 'missing Core admission')
    elif kind == 'snapshot':
        sources = closure(report, spec['identity'], spec['changed'])
        snapshot = decode(text)
        runtime.snapshot(snapshot, f, dict(path=sources[0][0], text=sources[0][1]))
        # Retain the imported historical entry's contract too, although no actor
        # invokes it. The six accessors and four schemas are checked above.
        runtime.transport.check_declaration(snapshot['interface'], 'ordering_host', ordering=True)
        old = next(p for p in snapshot['interface']['procedures'] if p['name'] == 'ordering_host')
        same([p['name'] for p in old['formals']], ['order', 'index', 'result'], 'imported formal names changed')
        require(all(p.get(k) is None for p in old['formals'] for k in ('loanFrom', 'loanFromAny', 'pairedFrom')), 'imported origin changed')
    elif kind == 'check': same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', functions=3, core_admission='not-run'), 'wrong Source check')
    elif kind == 'api': same(decode(text), runtime.expected_api(f), 'public API changed or incomplete')
    elif kind == 'inspect': check_inspection(decode(text), spec, report, f)
    else: raise ValueError('unknown tool actor')


def git_obligations(report):
    revision, build = report['source_revision'], report['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], revision + '\n')
    status = (['status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
              (['diff', build, revision, '--', 'core'], ''),
              (['check-ignore', report['artifacts_relative']], report['artifacts_relative'] + '\n')]
    result += [(['rev-parse', revision + ':' + p], report['source_objects'][p] + '\n') for p in DEPENDENCIES]
    result += [(['show', pin + ':' + p], frozen(p)) for p, pin in FREEZES.items()]
    for _ in range(COUNTS['commands']): result += [head, status, head, status]
    return [*result, head, status]


def validate_report(report, f=None):
    try: return _validate(report, contracts() if f is None else f)
    except (KeyError, TypeError, IndexError, AttributeError, RuntimeError) as error:
        raise ValueError('malformed projection tool receipt: ' + str(error)) from error


def _validate(report, f):
    same(report['format'], 'surface-projection-catalog-tools-1', 'wrong format')
    same(report['status'], PASSED, 'incomplete tools run'); same(report['coverage'], COUNTS, 'wrong coverage')
    same(report['contracts'], f, 'changed retained contract'); same(f, contracts(), 'changed frozen data')
    same(report['limits'], LIMITS, 'overstated qualification')
    same(report['execution'], dict(source_tools=True, Core_declarations=True, Reference=False, native=False, builds=False), 'wrong execution boundary')
    same(report['environment'], dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), 'wrong environment')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(report[key]) is str and re.fullmatch('[0-9a-f]{40}', report[key]), 'mutable pin')
        same(runtime.rt.git_read('rev-parse', '--verify', report[key] + '^{commit}').strip(), report[key], 'unknown pin')
    same(runtime.rt.git_read('diff', report['core_tools_built_from'], report['source_revision'], '--', 'core'), '', 'stale actual Core build')
    runtime.c.artifact_relative(report['artifacts_relative']); path_basis(report)
    same(sorted(report['tools']), ['lake', 'python'], 'wrong tools')
    require(all(type(v) is str and v.startswith(('/', '$VIVE_ROOT/')) and '\0' not in v for v in report['tools'].values()), 'unresolved tools')
    same(sorted(report['source_objects']), sorted(DEPENDENCIES), 'wrong executed dependencies')
    for path in DEPENDENCIES:
        same(runtime.rt.git_read('rev-parse', report['source_revision'] + ':' + path).strip(), report['source_objects'][path], 'changed executed object')
    same(report['freezes'], [dict(path=p, revision=r) for p, r in FREEZES.items()], 'changed freezes')
    expected_initializers = [dict(path=p, present=False) for p in INITIALIZERS]
    same(report['initializers_before'], expected_initializers, 'unreviewed initializer')
    same(report['initializers_after'], expected_initializers, 'initializer changed')
    same(report['tree_before'], expected_tree(f, report['artifacts_relative'], False), 'wrong initial materialization')
    same(report['tree_after'], expected_tree(f, report['artifacts_relative'], True), 'wrong final files or residue')
    same(report['originals_before'], originals(), 'wrong initial originals'); same(report['originals_after'], originals(), 'originals changed')
    same(report['mutation'], dict(after_label='stale-inspect-before', before_label='stale-admit-after',
        path='$RUN_ROOT/fixtures/stale/provider.vive', appended=COMMENT,
        before=provider_text(report['artifacts_relative'], 'stale'),
        after=provider_text(report['artifacts_relative'], 'stale', True)), 'wrong intentional mutation')
    specs = obligations(report, f)
    require(type(report['commands']) is list and len(report['commands']) == len(specs), 'missing/extra actors')
    for spec, row in zip(specs, report['commands']): validate_actor(spec, row, report, f)
    by_label = {row['label']: row for row in report['commands']}
    snapshots = [decode(row['stdout'])['interface'] for row in report['commands'] if '-snapshot-' in row['label']]
    for interface in snapshots[1:]: same(interface, snapshots[0], 'comment or copying changed provider metadata')
    require(decode(by_label['stale-inspect-before']['stdout'])['revision'] !=
            decode(by_label['stale-inspect-after']['stdout'])['revision'], 'provider mutation did not change editor revision')
    guards = git_obligations(report)
    require(type(report['git_commands']) is list and len(report['git_commands']) == len(guards), 'incomplete Git guard program')
    for i, (row, (argv, stdout)) in enumerate(zip(report['git_commands'], guards)):
        same(row, dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT',
                       returncode=0, stdout=stdout, stderr=''), 'wrong exact Git guard')
    same(report['artifacts'], [], 'unexpected generated code'); same(report['cleanup'], [], 'unexpected binaries')
    return dict(commands=21, histories=2, provider_admissions=4, snapshots=4, stale_refusals=1,
                whole_graph_refusals=1, Reference=0, native=0, builds=0)


def read_exact(path):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and path.resolve() == path,
            'expected canonical regular file without aliases: ' + str(path))
    raw = path.read_bytes(); text = raw.decode('utf-8')
    require(b'\r' not in raw and '\0' not in text, 'CRLF/NUL source is outside this replay')
    return text


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args(argv)
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from), 'supply the full actual Core build pin')
    out = args.artifacts.absolute()
    require(out.resolve() == out and out.is_relative_to(ROOT / '.local/object-model-research')
            and out != ROOT / '.local/object-model-research', 'use a fresh canonical ignored output directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(format='surface-projection-catalog-tools-1', status='running', commands=[], git_commands=[],
        artifacts=[], cleanup=[], source_objects={}, freezes=[], artifacts_relative=out.relative_to(ROOT).as_posix(),
        path_basis=dict(repository=list(ROOT.parts), artifacts=list(out.parts)), limits=LIMITS,
        environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'), RUSTUP_AUTO_INSTALL='0'))
    env = {**os.environ, 'RUSTUP_AUTO_INSTALL': '0'}
    def norm(value): return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')
    def normalized(value): return decode(norm(json.dumps(value)))
    journal = journal_api.CheckpointJournal(out, report, normalized)
    def save(): journal.checkpoint(report); journal.progress(report)
    def git(*argv):
        row = dict(label='git-' + str(len(report['git_commands'])), argv=list(map(norm, ['git', *argv])),
                   cwd='$VIVE_ROOT', outcome='attempted')
        report['git_commands'].append(row); save()
        try: result = run_process(['git', *argv], cwd=ROOT, timeout=30, env=env)
        except BaseException as error:
            runtime.capture_failure(row, error, norm); save(); raise
        row.pop('outcome'); row.update(returncode=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)); save()
        require(result.returncode == 0 and not result.stderr, 'Git provenance failed')
        return result.stdout
    def initializers(): return [dict(path=p, present=(ROOT / p).exists() or (ROOT / p).is_symlink()) for p in INITIALIZERS]
    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed')
        same(git('status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS), '', 'dirty executed dependencies')
        same(initializers(), [dict(path=p, present=False) for p in INITIALIZERS], 'unreviewed initializer')
    def file_state(path):
        return dict(kind='regular-file', canonical=norm(path.resolve()), mode=format(stat.S_IMODE(path.lstat().st_mode), '04o'), text=norm(read_exact(path)))
    def tree():
        values = {}
        def visit(path):
            info = path.lstat(); relative = path.relative_to(out).as_posix()
            if stat.S_ISDIR(info.st_mode):
                require(path.resolve() == path, 'directory alias')
                values[relative] = dict(kind='directory', mode=format(stat.S_IMODE(info.st_mode), '04o'))
                for child in sorted(path.iterdir()): visit(child)
            else: values[relative] = file_state(path)
        for name in ('fixtures', 'requests'): visit(out / name)
        return values
    def protected(): return {'$VIVE_ROOT/' + p: file_state(ROOT / p) for p in (PROVIDER, HOST)}
    def actor(spec):
        unchanged()
        row = {k: spec[k] for k in ('label', 'argv', 'cwd', 'timeout')}
        row.update(outcome='attempted', tree_before=tree(), originals_before=protected())
        report['commands'].append(row); save()
        same(row['tree_before'], expected_tree(f, report['artifacts_relative'], spec['changed']), 'pre-actor file change')
        same(row['originals_before'], originals(), 'pre-actor original change')
        args = [v.replace('$RUN_ROOT', str(out)).replace('$VIVE_ROOT', str(ROOT)) for v in spec['argv']]
        try: result = run_process(args, cwd=spec['cwd'].replace('$VIVE_ROOT', str(ROOT)), timeout=spec['timeout'], env=env)
        except BaseException as error:
            runtime.capture_failure(row, error, norm)
            try: row.update(tree_after=tree(), originals_after=protected())
            except BaseException as capture: row['capture_error'] = type(capture).__name__ + ': ' + str(capture)
            save(); raise
        row.pop('outcome'); row.update(returncode=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)); save()
        try: row.update(tree_after=tree(), originals_after=protected())
        except BaseException as error:
            row['capture_error'] = type(error).__name__ + ': ' + str(error); save(); raise
        save(); validate_actor(spec, row, report, f); unchanged(); save()
    result, interrupted, f = 1, None, None
    try:
        require(report['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        report['initializers_before'] = initializers()
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'Core build pin changed'); unchanged()
        same(git('diff', args.core_tools_built_from, report['source_revision'], '--', 'core'), '', 'stale Core tools')
        same(git('check-ignore', report['artifacts_relative']), report['artifacts_relative'] + '\n', 'output not ignored')
        report['source_objects'] = {p: git('rev-parse', report['source_revision'] + ':' + p).strip() for p in DEPENDENCIES}
        f = contracts(); report['contracts'] = f
        for path, pin in FREEZES.items():
            same(git('show', pin + ':' + path), read_exact(ROOT / path), 'frozen bytes changed: ' + path)
            report['freezes'].append(dict(path=path, revision=pin))
        for name, state in expected_tree(f, report['artifacts_relative'], False).items():
            path = out / name
            if state['kind'] == 'directory': path.mkdir(); path.chmod(0o750)
            else:
                with path.open('x', encoding='utf-8', newline='') as stream: stream.write(state['text'])
                path.chmod(0o640)
        report.update(tree_before=tree(), originals_before=protected())
        paths = [shutil.which(str(value)) for value in (sys.executable, args.lake)]
        require(all(paths), 'Python/Lake tools unavailable')
        report['tools'] = dict(zip(('python', 'lake'), [norm(Path(p).absolute()) for p in paths]))
        for spec in obligations(report, f):
            if spec['label'] == 'stale-admit-after':
                path = out / 'fixtures/stale/provider.vive'
                before = read_exact(path); same(before, provider_text(report['artifacts_relative'], 'stale'), 'provider changed before planned append')
                with path.open('a', encoding='utf-8', newline='') as stream: stream.write(COMMENT)
                report['mutation'] = dict(after_label='stale-inspect-before', before_label=spec['label'], path=norm(path),
                    appended=COMMENT, before=before, after=read_exact(path)); save()
            actor(spec)
        report.update(tree_after=tree(), originals_after=protected(), initializers_after=initializers())
        unchanged(); report.update(status=PASSED, coverage=dict(COUNTS),
            execution=dict(source_tools=True, Core_declarations=True, Reference=False, native=False, builds=False))
        report['validated'] = validate_report(normalized(report), f); save(); result = 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error))
        try: save()
        except BaseException as capture: report['journal_error'] = str(capture)
        if isinstance(error, (KeyboardInterrupt, SystemExit)): interrupted = error
    finally:
        try:
            validator = (lambda value: validate_report(value, f)) if result == 0 else journal_api.validate_failed_report
            journal.finalize(report, validator)
        except BaseException as error:
            result = 1; report.update(status='failed', journal_error=type(error).__name__ + ': ' + str(error))
            try: journal_api.write_report_exclusive(out / 'report.json', normalized(report), journal_api.validate_failed_report)
            except BaseException: pass
        journal.close()
    if interrupted is not None: raise interrupted
    if result: print(report.get('error', report.get('journal_error', 'tool replay failed')), file=sys.stderr)
    else: print('PASS: two frozen tool histories; one stale edit and one whole-graph refusal; no runtime execution.')
    return result


if __name__ == '__main__': raise SystemExit(main())
