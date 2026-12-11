"""Inspect, preview or apply definition edits against the current checked program."""
import argparse
from collections import defaultdict
from contextlib import ExitStack, contextmanager
from functools import cache
import json
import os
from pathlib import Path
import subprocess
import sys

from core.tools.packages import editor
from surface.tools import edit
from surface.tools.json_wire import encode


def reader(coverage):
    return 'viveCoverage' if coverage else 'viveEdit'


class Rejected(edit.EditError):
    def __init__(self, code, message, **details):
        super().__init__(code, message)
        self.details = details


def exchange(process, data):
    process.stdin.write(json.dumps(data, ensure_ascii=False) + '\n')
    process.stdin.flush()
    line = process.stdout.readline()
    if not line:
        raise RuntimeError(f'editor closed its response stream (exit {process.wait()})')
    row = json.loads(line, parse_int=lambda number: encode(int(number)))
    if 'diagnostic' in row:
        raise Rejected('E_ADMISSION', 'program did not pass admission', **row)
    return row


def import_binding(path):
    # A missing local override can appear without changing the resolved path.
    return path.resolve(), path.exists()


class Program:
    """Keep compiler symbols inside one snapshot. Source selectors survive reordering."""

    def __init__(self, directory, report):
        @cache
        def relative(file):
            return os.path.relpath(file, directory) if os.path.isabs(file) else file

        self.texts = {relative(p): text for p, text in report['files'].items()}
        self.paths = {p: import_binding(p) for p in dict.fromkeys(map(Path, report['paths']))}
        self.symbols = {}
        self.rows = defaultdict(list)
        self.public = defaultdict(list)
        self.spans = {}
        self.contracts = {}
        self.calls = {}
        self.interfaces = {}
        for row in report['procedures']:
            file = relative(row['file'])
            span = row['range']
            name = span['name'] if span else row['name']
            if span and row['name'].endswith('_' + name):
                name = row['name']  # A namespace can reuse the same local spelling.
            key = file + '::' + name
            self.symbols[row['symbol']] = key
            self.rows[key].append(row)
            if row['public']:
                self.public[row['name']].append(row)
            if span:
                self.spans[key] = span
        for key, rows in self.rows.items():
            self.calls[key] = {self.symbols.get(s, s) for row in rows for s in row['calls']}
        for row in report['interfaces']:
            key = relative(row['file']) + '::' + row['range']['name']
            if row['target'] in self.symbols:
                self.spans[key] = row['range']
                self.interfaces[key] = self.symbols[row['target']]

        self.names = defaultdict(list)
        for key in self.spans:
            self.names[key.partition('::')[2]].append(key)

    def read_contracts(self, proc, keys=None):
        """Include every specialization of each authored definition in the revision."""
        names = None
        if keys is not None:
            selected = {self.interfaces.get(key, key) for key in keys}
            needed = selected | {c for key in selected for c in self.calls[key]}
            names = [row['symbol'] for key in needed for row in self.rows.get(key, ())]
        report = exchange(proc, names)
        values = {s: value for symbols, value in report['instances'] for s in symbols}
        grouped = defaultdict(list)
        for symbol, contract in report['workers']:
            if symbol in values:
                contract['value'] = values[symbol]
            instances = grouped[self.symbols[symbol]]
            if contract not in instances:
                instances.append(contract)
        self.contracts = {k: cs[0] if len(cs) == 1 else {'instances': cs} for k, cs in grouped.items()}

    def select(self, name):
        if name in self.spans:
            return name
        matches = self.names.get(name, ())
        if len(matches) != 1:
            raise Rejected('E_ENTRY', f'select one authored declaration for {name}', matches=sorted(matches))
        return matches[0]

    def entry(self, name):
        key = self.interfaces.get(name, name)
        rows = self.rows.get(key) or self.public.get(name, ())
        if len(rows) != 1:
            raise Rejected('E_ENTRY', f'select one procedure for {name}')
        return rows[0]['symbol']

    def arithmetic(self, key):
        return self.rows[self.interfaces.get(key, key)][0]['arithmetic']

    def revision(self, key):
        span = self.spans[key]
        text = self.texts[key.partition('::')[0]]
        target = self.interfaces.get(key, key)
        return dict(header=text[span['start']:span['body']], body=text[span['body']:span['stop']],
                    contract=self.contracts[target], calls={c: self.contracts.get(c) for c in sorted(self.calls[target])},
                    arithmetic=self.arithmetic(key))


class Project:
    def __init__(self, path, features, coverage):
        self.command = [edit.ROOT / 'core/.lake/build/bin' / reader(coverage)]
        if coverage:
            self.command.append('--edit-index')
        self.path = path.resolve(strict=True)
        self.directory = self.path if self.path.is_dir() else self.path.parent
        self.packages = [] if self.path.suffix == '.vive' else editor.resolve(self.path, features)
        self.manifests = {p.path: p.path.stat() for p in self.packages}
        self.inputs = [editor.describe(p) for p in self.packages]

    @contextmanager
    def check(self, texts=None, *, inspect=False):
        overlay = [(str((self.directory / name).resolve()), text) for name, text in (texts or {}).items()]
        request = dict(file=str(self.path), packages=self.inputs, texts=overlay)
        with subprocess.Popen(self.command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              text=True, encoding='utf-8') as proc:
            try:
                program = Program(self.directory, exchange(proc, request))
                if not inspect:
                    program.read_contracts(proc)
            except Rejected as e:
                e.details['phase'] = 'current' if texts is None else 'proposed'
                raise
            yield program, proc
            proc.stdin.close()
            if code := proc.wait():
                raise RuntimeError(f'editor exited with status {code}')

    def verify(self, program):
        for path, stamp in self.manifests.items():
            if path.stat().st_ctime_ns != stamp.st_ctime_ns:
                raise Rejected('E_STALE', f'package changed during validation: {path}')
        for path, binding in program.paths.items():
            if import_binding(path) != binding:
                raise Rejected('E_STALE', f'import changed during validation: {path}')
        for file, text in program.texts.items():
            path = self.directory / file
            if path.read_bytes() != text.encode():
                raise Rejected('E_STALE', f'source changed during validation: {file}')

    def targets(self, program):
        if not self.packages:
            return {}
        public, qualified = {}, {}
        for name, rows in program.public.items():
            for row in rows:
                key = program.symbols[row['symbol']]
                public[row['symbol']] = key
                qualified[row['origin'].partition('/')[0], name] = key
        targets = {}
        for p in self.packages:
            for field, names in [('test', p.tests.items()), ('bin', p.binaries.items()),
                                 ('export', ((v, k) for k, v in p.exports.items()))]:
                for name, entry in names:
                    key = qualified.get((p.identity, entry), public.get(entry))
                    if key:
                        targets[(p.identity, field, name)] = key
        return targets


def inspect(path, selectors=(), features=()):
    with edit.edit_lock():
        project = Project(path, features, coverage=False)
        with project.check(inspect=True) as (current, proc):
            keys = [current.select(name) for name in selectors]
            if keys:
                current.read_contracts(proc, keys)
            project.verify(current)
            if not selectors:
                return dict(entries=sorted(current.spans), files=sorted(current.texts))
            return dict(edits={key: dict(expect=current.revision(key)) for key in keys})


def propose(program, edits):
    patches = defaultdict(list)
    targets, moves = {}, {}
    conflicts = []
    for key, (expected, change) in edits.items():
        file, _, name = key.partition('::')
        if file not in program.texts or not name:
            raise Rejected('E_ENTRY', f'select a loaded file and declaration: {key}')
        old = program.revision(key) if key in program.spans else None
        if expected != old:
            fields = ['presence'] if expected is None or old is None else [
                k for k in sorted(old.keys() | expected.keys()) if old.get(k) != expected.get(k)]
            conflicts.append(dict(entry=key, changed=fields, current=old))
            continue
        actions = change.keys()
        if not actions:
            continue
        if old is None:
            valid = actions == {'declaration'}
        else:
            valid = (actions == {'declaration'} or actions <= {'body', 'header'} or
                     actions <= {'move_to', 'body'} or (actions == {'delete'} and change['delete'] is True))
        if not valid:
            raise Rejected('E_ARGUMENT', f'invalid edit operations on {key}', operations=sorted(actions))
        if old:
            span = program.spans[key]
            start, stop = span['start'], span['stop']
        else:
            start = stop = len(program.texts[file])
        if 'delete' in actions:
            patches[file].append((start, stop, ''))
            targets[key] = None
            continue
        if 'declaration' in actions:
            header = None
            text = change['declaration']
        else:
            header = change.get('header', old['header'])
            if 'move_to' in actions:
                destination = change['move_to']
                if destination not in program.texts or destination == file:
                    raise Rejected('E_ENTRY', f'move {key} to a different loaded file')
                if span['modeSite'] is not None:
                    i = span['modeSite'] - start
                    header = header[:i] + ' [' + old['arithmetic'] + ']' + header[i:]
                patches[file].append((start, stop, ''))
                file = destination
                moves[key] = file + '::' + name
                key = moves[key]
                start = stop = len(program.texts[file])
            text = header + change.get('body', old['body'])
        if old and 'move_to' not in actions and text == old['header'] + old['body']:
            continue
        targets[key] = (text, header)
        if start == stop:
            text = '\n' + text + '\n'
        patches[file].append((start, stop, text))
    if conflicts:
        raise Rejected('E_STALE', 'selected definitions changed', conflicts=conflicts)
    updated = {}
    for file, changes in patches.items():
        current = program.texts[file]
        cursor = 0
        pieces = []
        for start, stop, text in sorted(changes, key=lambda item: item[0]):
            if start < cursor:
                raise Rejected('E_ENTRY', f'overlapping changes in {file}')
            pieces.extend((current[cursor:start], text))
            cursor = stop
        candidate = ''.join(pieces) + current[cursor:]
        if current != candidate:
            updated[file] = candidate
    return updated, targets, moves


def verify_definitions(before, after, targets, moves):
    for key, target in targets.items():
        if target is None:
            continue
        text, header = target
        if key in after.spans:
            actual = after.revision(key)
            if ((actual['header'] + actual['body']).rstrip() == text.rstrip() and
                    (header is None or actual['header'].rstrip() == header.rstrip())):
                continue
        raise Rejected('E_ENTRY', f'expected exactly one declaration of {key}')
    for key, dest in moves.items():
        if before.arithmetic(key) != after.arithmetic(dest):
            raise Rejected('E_MOVE', f'arithmetic changed moving {key} to {dest}')


def impact(before, after, targets, moves):
    previous = {moves.get(k, k): c for k, c in before.contracts.items()}
    changes = {}
    for key in sorted(previous.keys() | after.contracts.keys()):
        old = previous.get(key, {})
        new = after.contracts.get(key, {})
        delta = {field: dict(before=old.get(field), after=new.get(field))
                 for field in sorted(old.keys() | new.keys()) if old.get(field) != new.get(field)}
        if delta:
            changes[key] = delta
    previous_calls = {moves.get(k, k): {moves.get(c, c) for c in cs} for k, cs in before.calls.items()}
    reverse = defaultdict(set)
    bindings = {}
    for key in sorted(previous_calls.keys() | after.calls.keys()):
        old = previous_calls.get(key, set())
        new = after.calls.get(key, set())
        if old != new:
            bindings[key] = dict(before=sorted(old), after=sorted(new))
        for callee in old | new:
            reverse[callee].add(key)
    edited = {after.interfaces.get(k, before.interfaces.get(k, k)) for k in targets}
    affected = edited | changes.keys() | bindings.keys()
    pending = list(affected)
    callers = set()
    while pending:
        parents = reverse[pending.pop()]
        callers.update(parents)
        pending.extend(parents - affected)
        affected.update(parents)
    return changes, bindings, sorted(callers), affected


def combine(plans):
    """Pair each inspected revision with at most one distinct set of operations."""
    revisions, changes, checks = {}, {}, []
    for plan in plans:
        if type(plan) is not dict or type(plan.get('edits')) is not dict or plan.keys() - {'edits', 'checks'}:
            raise Rejected('E_ARGUMENT', 'expected edits by selector and optional Reference checks')
        for key, row in plan['edits'].items():
            if type(row) is not dict:
                raise Rejected('E_ARGUMENT', f'expected an edit object for {key}')
            operations = row.copy()
            if 'expect' in operations:
                expected = operations.pop('expect')
                if revisions.setdefault(key, expected) != expected:
                    raise Rejected('E_CONFLICT', f'conflicting revisions for {key}')
            current = changes.setdefault(key, {})
            if current and operations and current != operations:
                raise Rejected('E_CONFLICT', f'conflicting edits for {key}')
            current.update(operations)
        checks.extend(plan.get('checks', ()))
    edits = {}
    for key, operations in changes.items():
        if key not in revisions or not isinstance(revisions[key], (dict, type(None))):
            raise Rejected('E_ARGUMENT', f'{key} needs an expected revision')
        edits[key] = (revisions[key], operations)
    return edits, encode(checks)


def evidence(project, before, after, targets, moves, checks, proc, *, coverage):
    changes, bindings, callers, affected = impact(before, after, targets, moves)
    previous, current = project.targets(before), project.targets(after)
    missing = sorted(previous.keys() - current.keys())
    if missing:
        raise Rejected('E_ENTRY', 'edits remove configured package targets', targets=missing)
    tests = [dict(package=pkg, test=name, entry=entry)
             for (pkg, kind, name), entry in current.items() if kind == 'test' and entry in affected]
    roots = [r['symbol'] for k in sorted(affected) for r in after.rows.get(k, ())
             if r['public'] or k in targets] if coverage else []
    trials = [(after.entry(case['entry']), [str(i) for i in case.get('inputs', [])]) for case in checks]
    observations = exchange(proc, dict(proofs=roots, checks=trials))
    results = []
    for case, observed in zip(checks, observations['checks'], strict=True):
        matches = json.dumps(observed, sort_keys=True) == json.dumps(case['expect'], sort_keys=True)
        results.append(dict(case, actual=observed, passed=matches and 'error' not in observed))
    proofs = {name: dict(selector=after.symbols[name], **row)
              for name, row in observations['proofs'].items()} if coverage else None
    modes = {k: after.arithmetic(k) for k in targets if k in after.spans and after.arithmetic(k)}
    result = dict(checked=dict(files=sorted(after.texts), procedures=len(after.symbols)),
                  changed_contracts=changes, changed_calls=bindings, affected_callers=callers,
                  arithmetic=modes, moved=moves, proofs=proofs,
                  tests=dict(reference=results, native=dict(status='not-run', affected=tests)))
    if any(not row['passed'] for row in results):
        raise Rejected('E_REFERENCE', 'Reference check failed', **result)
    return result


def apply(path, *plans, preview=False, features=(), coverage=True):
    edits, checks = combine(plans)
    with edit.edit_lock():
        project = Project(path, features, coverage=coverage)
        files = {}
        with ExitStack() as compiler:
            before, proc = compiler.enter_context(project.check())
            updated, targets, moves = propose(before, edits)
            after = before
            if updated:
                # Only one compiler needs to keep a checked program alive at a time.
                compiler.close()
                for name, text in updated.items():
                    file = project.directory / name
                    old, info = edit.read_source(file)
                    files[file] = (old, text.encode(), info)
                after, proc = compiler.enter_context(project.check(before.texts | updated))
            verify_definitions(before, after, targets, moves)
            result = evidence(project, before, after, targets, moves, checks, proc, coverage=coverage)

        def verify():
            project.verify(before)
            for file, (_, _, info) in files.items():
                current = file.lstat()
                if (current.st_ino, current.st_ctime_ns) != (info.st_ino, info.st_ctime_ns):
                    raise Rejected('E_STALE', f'source changed during validation: {file}')
        if preview:
            verify()
        else:
            result.update(edit.publish_many(files, verify))
        return dict(status='preview' if preview else 'applied', files=sorted(updated), **result)


def options(argv):
    parser = argparse.ArgumentParser(prog='./dev edit', description=__doc__)
    parser.add_argument('action', choices=('inspect', 'preview', 'apply'))
    parser.add_argument('root', type=Path, help='entry .vive file, package directory or vive.toml')
    parser.add_argument('args', nargs='*', metavar='SELECTOR|PLAN')
    parser.add_argument('--feature', action='append', default=[])
    parser.add_argument('--no-coverage', action='store_false', dest='coverage',
                        help='omit per-procedure proof reports during preview or apply')
    args = parser.parse_intermixed_args(argv)
    if args.action == 'inspect':
        args.coverage = False
    elif not args.args:
        parser.error('provide one or more plans, or - for stdin')
    return args


def execute(args):
    try:
        if args.action == 'inspect':
            result = inspect(args.root, args.args, args.feature)
        else:
            plans = [json.loads(sys.stdin.read() if arg == '-' else Path(arg).read_text()) for arg in args.args]
            result = apply(args.root, *plans, preview=args.action == 'preview',
                           features=args.feature, coverage=args.coverage)
        print(json.dumps(result, ensure_ascii=False, separators=(',', ':')))
        return 0
    except edit.EditError as error:
        details = error.details if isinstance(error, Rejected) else {}
        result = dict(status='rejected', code=error.code, message=str(error), **details)
    except (TypeError, KeyError, ValueError) as error:
        result = dict(status='rejected', code='E_ARGUMENT', message=str(error))
    except (OSError, RuntimeError) as error:
        print(json.dumps(dict(status='tool-error', message=str(error))), file=sys.stderr)
        return 3
    print(json.dumps(result, ensure_ascii=False), file=sys.stderr)
    return 2


def main(argv=None):
    return execute(options(argv))


if __name__ == '__main__':
    raise SystemExit(main())
