# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Opt-in read-only localization for independent, closed scalar return bodies."""
import argparse
import json
from pathlib import Path
import sys

from surface.tools import edit, native_frontend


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


def expression_sites(root, forbidden_names):
    by_site = {}
    pending = [(root, ())]
    while pending:
        expr, parents = pending.pop()
        kind = expr['kind']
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
    return by_site


def profile(tree, source):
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

    lines = edit.SourceLines(source).starts

    def offset(token):
        return lines[token['line'] - 1] + token['column'] - 1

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
        first, last = row['span']
        start, close = offset(first), offset(last)
        require(last['text'] == '}' and previous_end <= start < close and source[close] == '}' and
                source.startswith(first['text'], start), 'invalid authored function extent')
        previous_end = close + 1
        sites = expression_sites(statement['value'], function_names - set(params))
        functions.append((name, nominal, site(statement['site']), sites, start, previous_end))
    require(bool(functions), 'no closed scalar returns found')
    return functions


def ordinary(path, source):
    try:
        native_frontend.request('check', path=str(path), files={path.name: source})
    except native_frontend.Diagnostic as error:
        return error.record()
    return None


def inspect(path, *, expected=None):
    """Report at most one actual body diagnostic per independent declaration."""
    path = Path(path).absolute()
    data, info = edit.read_source(path)
    canonical = path.resolve(strict=True)
    revision = edit.revision(data)
    if expected is not None and revision != expected:
        raise edit.EditError('E_STALE', 'source changed; inspect again')
    source = data.decode('utf-8')
    outline = native_frontend.request('authoring-parse', path=str(canonical), source=source)
    require(not outline['imports'], 'imports and provider graphs are not independent return islands')
    tree = native_frontend.request('parse', path=str(canonical), source=source)
    functions = profile(tree, source)
    first_failure = ordinary(canonical, source)
    rows = []
    # The syntactic profile has already excluded calls and unshadowed function
    # names. Keep all domains, the module identity, and authored coordinates.
    for target in functions:
        name, nominal, head, sites, _, _ = target
        parts = []
        cursor = 0
        for other in functions:
            if other is target:
                continue
            start, end = other[-2:]
            parts.extend((source[cursor:start], ''.join(c if c in '\r\n\t' else ' ' for c in source[start:end])))
            cursor = end
        parts.append(source[cursor:])
        error = ordinary(canonical, ''.join(parts))
        blocked = []
        if error is not None:
            token = (error['line'], error['column'])
            require(error.get('source') == canonical.name and error['code'] in ('S_NAME', 'S_TYPE') and
                    (token in sites or list(token) == head),
                    'failure is outside the supported independent return body profile')
            blocked = list(sites.get(token, ()))
        rows.append(dict(function=name, return_site=head, expected=nominal, diagnostic=error,
                         blocked_ancestors=blocked))
    require((first_failure is None and all(row['diagnostic'] is None for row in rows)) or
            (first_failure is not None and first_failure in (row['diagnostic'] for row in rows)),
            'ordinary module result does not match the isolated profile')
    current, now = edit.read_source(path)
    if path.resolve(strict=True) != canonical or current != data or (
            now.st_dev, now.st_ino, now.st_mtime_ns, now.st_ctime_ns) != (
            info.st_dev, info.st_ino, info.st_mtime_ns, info.st_ctime_ns):
        raise edit.EditError('E_STALE', 'source changed during inspection')
    return dict(status='observed', revision=revision, profile='closed-scalar-return-islands',
                ordinary=first_failure, declarations=rows, core_admission='not-run')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--expect', help='optional exact source revision')
    options = parser.parse_args()
    try:
        row = inspect(options.source, expected=options.expect)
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
