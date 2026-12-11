# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Opt-in read-only localization for closed scalar returns and one local call."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple

from surface.tools import edit, native_frontend
from surface.tools.authored_source import SourceLines
from surface.tools.native_driver import CORE, ROOT


class _Call(NamedTuple):
    callee: str
    at: tuple[int, int]


class _Island(NamedTuple):
    name: str
    nominal: str
    head: list[int]
    sites: dict
    call: _Call | None
    arity: int
    start: int
    end: int


def require(holds, message):
    if not holds:
        raise edit.EditError('E_DIAGNOSTIC_PROFILE', message)


def site(token):
    return [token['line'], token['column']]


def children(expr):
    kind = expr['kind']
    if kind == 'unary':
        return (expr['arg'],)
    if kind == 'binary':
        return (expr['lhs'], expr['rhs'])
    return ()


def expression_sites(root, forbidden_names, allowed_callees, params):
    by_site = {}
    call = None
    pending = [(root, ())]
    while pending:
        expr, parents = pending.pop()
        kind = expr['kind']
        if kind == 'call':
            name, args = expr['name']['text'], expr['args']
            require(call is None and name in allowed_callees and len(args) == 1 and
                    args[0]['kind'] == 'name' and args[0]['name']['text'] in params,
                    'only one direct local scalar call with a parameter actual may be isolated')
            point = tuple(site(expr['site']))
            require(point == tuple(site(expr['name'])) and point not in by_site,
                    'call identity is not at a distinct authored expression site')
            call = _Call(name, point)
            by_site[point] = parents
            pending.append((args[0], (*parents, list(point))))
            continue
        require(kind in ('literal', 'boolean', 'name') or
                (kind == 'unary' and expr['op']['text'] in ('-', '!')) or
                (kind == 'binary' and expr['op']['text'] in ('+', '-', '*')),
                'only non-calling scalar expression forms can be isolated')
        if kind == 'name':
            require(expr['name']['text'] not in forbidden_names,
                    'a bare function name depends on an unselected declaration')
        token = site(expr['site'])
        require(tuple(token) not in by_site, 'expression sites are not distinct')
        by_site[tuple(token)] = parents
        pending.extend((child, (*parents, token)) for child in children(expr))
    return by_site, call


def profile(tree, source, *, single_call=False):
    require('declarations' in tree and not tree['imports'], 'only a standalone, provider-free module may be isolated')
    decls = tree['declarations']
    names = {row['name']['text'] for row in decls}
    require(len(names) == len(decls), 'duplicate declarations cannot be isolated')
    domains = {row['name']['text'] for row in decls if row['kind'] == 'domain'}
    require('Bool' not in names, 'built-in name cannot be redeclared')
    scalar = domains | {'Bool'}
    function_names = names - domains

    def named(data):
        if isinstance(data, dict) and data['kind'] == 'named':
            return data['name']['text']
        return None

    lines = SourceLines(source)
    functions = []
    previous_end = 0
    for row in decls:
        if row['kind'] == 'domain':
            continue
        require(row['kind'] == 'function', 'only scalar domains and functions may be isolated')
        name = row['name']['text']
        nominal = named(row['result'])
        params = [p['name']['text'] for p in row['params']]
        require(nominal in scalar and len(set(params)) == len(params) and
                all(p['mode'] == 'value' and named(p['type']) in scalar for p in row['params']) and
                not row.get('type_parameters') and row['effects'] is None and not row['exits'],
                'functions need distinct explicitly typed scalar values, with no effects or templates')
        body = row['body']
        statements = body.get('statements', ())
        require(body['kind'] == 'statements' and len(statements) == 1 and
                statements[0]['kind'] == 'ret' and statements[0]['value'] is not None,
                'functions must contain one scalar return with no local dependencies')
        statement = statements[0]
        first, last = (native_frontend.Site(**token) for token in row['span'])
        start, end = lines.offsets((first, last))
        require(last.text == '}' and previous_end <= start < end - 1 and source[end - 1] == '}' and
                source.startswith(first.text, start), 'invalid authored function extent')
        previous_end = end
        unshadowed = function_names - set(params)
        callees = unshadowed - {name} if single_call else set()
        sites, call = expression_sites(statement['value'], unshadowed, callees, params)
        functions.append(_Island(name, nominal, site(statement['site']), sites, call,
                                 len(params), start, previous_end))
    require(bool(functions), 'no closed scalar returns found')
    if single_call:
        callers = [target for target in functions if target.call is not None]
        require(len(callers) == 1, 'local-call mode requires exactly one eligible authored call')
        callee = next(target for target in functions if target.name == callers[0].call.callee)
        require(callee.arity == 1, 'the called leaf must have one explicit scalar parameter')
    return functions


def ordinary(path, source):
    try:
        native_frontend.request('check', path=str(path), files={path.name: source})
    except native_frontend.Diagnostic as error:
        return error.record()
    return None


def _overlay(source, functions, target, callee):
    if target is None:
        return source
    parts = []
    cursor = 0
    for other in functions:
        if other is target or other is callee:
            continue
        start, end = other.start, other.end
        parts.extend((source[cursor:start], ''.join(c if c in '\r\n\t' else ' ' for c in source[start:end])))
        cursor = end
    parts.append(source[cursor:])
    return ''.join(parts)


@contextmanager
def _cold(path, source):
    outline = native_frontend.request('authoring-parse', path=str(path), source=source)
    require(not outline['imports'], 'imports and provider graphs are not independent return islands')
    tree = native_frontend.request('parse', path=str(path), source=source)

    def check(functions, target=None, callee=None):
        return ordinary(path, _overlay(source, functions, target, callee))

    yield tree, check


class StudyAdapter:
    """Private ordered pipe. No capture or checked result survives an observation."""

    def __init__(self, process):
        self.process = process
        self.last_costs = None

    def request(self, op, **fields):
        self.process.stdin.write(json.dumps(dict(op=op, **fields), ensure_ascii=False) + '\n')
        self.process.stdin.flush()
        line = self.process.stdout.readline()
        if not line:
            raise RuntimeError(f'diagnostic adapter exited with status {self.process.wait()}')
        response = json.loads(line)
        if 'result' in response:
            return response['result']
        error = response['error']
        if error['status'] == 'rejected':
            raise native_frontend.Diagnostic(error['diagnostic'])
        raise RuntimeError(error['message'])

    @contextmanager
    def observation(self, path, source, reuse):
        self.last_costs = None
        opened = self.request('begin', path=str(path), source=source, reuse=reuse)
        capture = opened['capture']

        def check(functions, target=None, callee=None):
            if not reuse:
                return self.request('overlay', capture=capture, source=_overlay(source, functions, target, callee))
            if target is None:
                return self.request('whole', capture=capture)
            names = [target.name, callee.name] if callee else [target.name]
            return self.request('select', capture=capture, names=names)

        try:
            yield opened['tree'], check
        finally:
            self.last_costs = self.request('end', capture=capture)


@contextmanager
def study_adapter(executable=None):
    fixture = ROOT / 'surface/tests/editing/diagnostic-islands/Snapshot.lean'
    command = ([Path(executable).resolve(strict=True)] if executable is not None else
               ['lake', 'env', 'lean', '--run', fixture])
    with subprocess.Popen(command, cwd=CORE, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True, encoding='utf-8') as process:
        if process.stdout.readline().strip() != '{"ready":1}':
            raise RuntimeError('diagnostic adapter did not send the ready record')
        yield StudyAdapter(process)
        process.stdin.close()
        if code := process.wait():
            raise RuntimeError(f'diagnostic adapter exited with status {code}')


def _findings(canonical, functions, check):
    first_failure = check(functions)
    by_name = {target.name: target for target in functions}
    findings = {}
    # Check leaves before the one permitted caller, then restore authored order.
    for target in sorted(functions, key=lambda row: row.call is not None):
        row = dict(function=target.name, return_site=target.head, expected=target.nominal,
                   diagnostic=None, blocked_ancestors=[])
        callee = None
        if target.call is not None:
            callee_name, at = target.call
            callee = by_name[callee_name]
            blocked = findings[callee_name]['diagnostic'] is not None
            row['dependency'] = dict(callee=callee_name, call_site=list(at), status='blocked' if blocked else 'checked')
            if blocked:
                row['check_status'] = 'not-run'
                row['blocked_ancestors'] = list(target.sites[at])
                findings[target.name] = row
                continue
        # Both arms keep a healthy callee's complete authored declaration.
        error = check(functions, target, callee)
        if target.call is not None:
            row['check_status'] = 'failed' if error is not None else 'passed'
        if error is not None:
            token = (error['line'], error['column'])
            require(error.get('source') == canonical.name and error['code'] in ('S_NAME', 'S_TYPE') and
                    (token in target.sites or list(token) == target.head),
                    'failure is outside the supported scalar return body profile')
            row['diagnostic'] = error
            row['blocked_ancestors'] = list(target.sites.get(token, ()))
        findings[target.name] = row
    rows = [findings[target.name] for target in functions]
    require((first_failure is None and all(row['diagnostic'] is None for row in rows)) or
            (first_failure is not None and first_failure in (row['diagnostic'] for row in rows)),
            'ordinary module result does not match the isolated profile')
    return first_failure, rows


def inspect(path, *, expected=None, single_call=False, snapshot=False, adapter=None):
    """Report actual checker errors, not inferred types or errors from blocked callers."""
    if snapshot and adapter is None:
        with study_adapter() as process:
            return inspect(path, expected=expected, single_call=single_call, snapshot=True, adapter=process)
    path = Path(path).absolute()
    data, info = edit.read_source(path)
    canonical = path.resolve(strict=True)
    revision = edit.revision(data)
    if expected is not None and revision != expected:
        raise edit.EditError('E_STALE', 'source changed; inspect again')
    source = data.decode('utf-8')
    observation = _cold(canonical, source) if adapter is None else adapter.observation(canonical, source, snapshot)
    with observation as (tree, check):
        require(not tree['imports'], 'imports and provider graphs are not independent return islands')
        functions = profile(tree, source, single_call=single_call)
        first_failure, rows = _findings(canonical, functions, check)
    current, now = edit.read_source(path)
    if path.resolve(strict=True) != canonical or current != data or (
            now.st_dev, now.st_ino, now.st_mtime_ns, now.st_ctime_ns) != (
            info.st_dev, info.st_ino, info.st_mtime_ns, info.st_ctime_ns):
        raise edit.EditError('E_STALE', 'source changed during inspection')
    return dict(status='observed', revision=revision,
                profile='one-local-scalar-call' if single_call else 'closed-scalar-return-islands',
                ordinary=first_failure, declarations=rows, core_admission='not-run')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--expect', help='optional exact source revision')
    parser.add_argument('--single-call', action='store_true', help='require exactly one checked local scalar edge')
    parser.add_argument('--snapshot', action='store_true', help='reuse one parsed module only for this observation')
    parser.add_argument('--adapter', type=Path, help='executable for the private --snapshot adapter protocol')
    options = parser.parse_args()
    if options.adapter and not options.snapshot:
        parser.error('--adapter requires --snapshot')
    try:
        if options.snapshot:
            with study_adapter(options.adapter) as adapter:
                row = inspect(options.source, expected=options.expect, single_call=options.single_call,
                              snapshot=True, adapter=adapter)
        else:
            row = inspect(options.source, expected=options.expect, single_call=options.single_call)
    except edit.EditError as error:
        print(json.dumps(dict(status='rejected', code=error.code, message=str(error))), file=sys.stderr)
        return 2
    except native_frontend.Diagnostic as error:
        print(json.dumps(dict(status='rejected', diagnostic=error.record())), file=sys.stderr)
        return 2
    except (OSError, ValueError, RuntimeError) as error:
        print(json.dumps(dict(status='tool-error', message=str(error))), file=sys.stderr)
        return 3
    print(json.dumps(row, ensure_ascii=False))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
