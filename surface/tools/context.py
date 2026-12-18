#!/usr/bin/env python3
"""Inspect checked signatures, selected source bodies, callees and callers."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from surface.tools import core_interface
from surface.tools.native_frontend import Diagnostic, entry_path, request
from surface.tools.json_wire import encode
from surface.tools.edit import EditError, source_revision, revision_scope
from surface.tools.authored_source import CommandPaths, checked_context
from surface.tools.source_file import NotRegularFile, open_regular


def describe(checked, entry, expand=(), dependencies=False):
    """Select checked bodies, calls and types from the native frontend snapshot."""
    result = request('authoring-context', **checked.fields, entry=entry, expand=list(expand),
                     dependencies=dependencies, context=True)
    return description(result)


def description(result):
    if 'selection_error' in result:
        raise EditError('E_ENTRY', result['selection_error'])
    return result['description']


def serialized(value):
    return json.dumps(encode(value), separators=(',', ':'), ensure_ascii=False)


def inspect(path, entry, expand=(), library=None, dependencies=False, output_format='structured'):
    if output_format not in ('structured', 'source', 'auto'):
        raise EditError('E_ARGUMENT', 'context format must be structured, source or auto')
    paths = CommandPaths(path, library.roots if library else ())
    path = paths.entry
    try:
        with open_regular(path) as (stream, _):
            data = stream.read()
    except NotRegularFile as error:
        raise EditError('E_FILE', str(error)) from error
    graph, root, selected = checked_context(
        paths, data, entry, expand, dependencies, output_format)
    details = description(selected)
    result = dict(profile=selected['profile'], revision=source_revision(graph, root),
                  validation='surface-check-passed', **revision_scope(root), **details,
                  **selected.get('authority', {}))
    if root.imports:
        result['boundaries']['revision'] = 'complete module source graph; compiler and libraries unbound'
    if output_format == 'structured':
        return result
    source = {key: result[key] for key in ('profile', 'revision', 'validation', 'module', 'entry', 'boundaries')}
    source.update(format='source', files=graph.source_files(), **revision_scope(root),
                  **selected.get('authority', {}), **selected.get('source_context', {}))
    if graph.redirects:
        source['redirects'] = graph.redirects
    if output_format == 'source':
        return source
    return source if len(serialized(source).encode('utf-8')) < len(serialized(result).encode('utf-8')) else result


def main(argv=None):
    parser = argparse.ArgumentParser(prog='vive context', description=__doc__)
    parser.add_argument('source')
    parser.add_argument('--entry', required=True)
    parser.add_argument('--expand', action='append', default=[], help='also include this function body')
    parser.add_argument('--dependencies', action='store_true', help='include reachable Surface callee bodies in one reply')
    parser.add_argument('--format', choices=('structured', 'source', 'auto'), default='structured',
                        help='source returns all checked files; auto chooses the shorter UTF-8 reply')
    parser.add_argument('--core-library', action='append', help='repeat to select more providers')
    parser.add_argument('--lake')
    parser.add_argument('--core-query', choices=('interpreted', 'compiled'),
                        help='use an external declaration query instead of the running compiler')
    args = parser.parse_args(argv)
    try:
        if args.lake and not args.core_library:
            raise EditError('E_ARGUMENT', '--lake requires --core-library')
        if args.core_query and not args.core_library:
            raise EditError('E_ARGUMENT', '--core-query requires --core-library')
        library = None
        if args.core_library:
            engine = core_interface.provider_engine(args.core_query, args.lake)
            first, *rest = args.core_library
            interface = None if engine == 'surface' else core_interface.query(
                *(entry_path(name, Path.cwd()) for name in args.core_library), lake=args.lake, engine=engine)
            library = core_interface.ProviderSource(first, interface, tuple(rest))
        result = inspect(args.source, args.entry, args.expand, library, args.dependencies, args.format)
        print(serialized(result))
        return 0
    except (Diagnostic, core_interface.CoreSourceRejected) as error:
        result = dict(status='rejected', diagnostic=error.record())
    except EditError as error:
        result = dict(status='rejected', code=error.code, message=str(error))
    except (OSError, UnicodeError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        result = dict(status='tool-error', message=str(error))
    print(json.dumps(encode(result), separators=(',', ':')), file=sys.stderr)
    return 2


if __name__ == '__main__':
    raise SystemExit(main())
