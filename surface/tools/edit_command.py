#!/usr/bin/env python3
"""Provider-aware function-body edits for the ordinary Surface CLI."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from surface.compiler.json_wire import encode
from surface.compiler.core_interface import CoreSourceRejected
from surface.compiler.frontend import Diagnostic
from surface.tools import edit, resource_edit


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=('inspect', 'apply'))
    parser.add_argument('source', type=Path)
    parser.add_argument('--entry', required=True)
    parser.add_argument('--expect', help='exact source-scope revision returned by inspection')
    parser.add_argument('--body-file', type=Path, help='one UTF-8 brace-delimited replacement body')
    parser.add_argument('--core-library', type=Path, help='explicit checked Core provider')
    parser.add_argument('--lake', help="path to Core's pinned Lake")
    parser.add_argument('--core-query', choices=('interpreted', 'compiled'))
    parser.add_argument('--context', action='store_true',
                        help='provider-bound inspect: include selected checked-signature context')
    args = parser.parse_args(argv)
    try:
        if args.context and (args.command != 'inspect' or not args.core_library):
            raise edit.EditError('E_ARGUMENT', '--context requires inspect with --core-library')
        if not args.core_library and (args.lake is not None or args.core_query is not None):
            raise edit.EditError('E_ARGUMENT', '--lake and --core-query require --core-library')
        if args.command == 'inspect' and (args.expect is not None or args.body_file is not None):
            raise edit.EditError('E_ARGUMENT', 'inspect does not accept edit arguments')
        if args.command == 'apply' and (not args.expect or args.body_file is None):
            raise edit.EditError('E_ARGUMENT', 'apply requires --expect and --body-file')
        implementation = resource_edit if args.core_library else edit
        extra = dict(provider=args.core_library, lake=args.lake,
                     core_query=args.core_query or 'interpreted') if args.core_library else {}
        if args.command == 'inspect':
            if args.context:
                extra['include_context'] = True
            result = implementation.inspect(args.source, args.entry, **extra)
        else:
            with args.body_file.open('rb') as stream:
                data = stream.read(65537)
            if len(data) > 65536:
                raise edit.EditError('E_LIMIT', 'replacement body exceeds 64 KiB')
            result = implementation.apply(args.source, args.entry, args.expect,
                                          data.decode('utf-8'), **extra)
        print(json.dumps(encode(result), separators=(',', ':'), ensure_ascii=False))
        return 0
    except CoreSourceRejected as error:
        result = dict(status='rejected', diagnostic=error.record())
    except Diagnostic as error:
        result = dict(status='rejected', diagnostic=error.record())
    except edit.EditError as error:
        result = dict(status='rejected', code=error.code, message=str(error))
    except (OSError, UnicodeError, subprocess.SubprocessError, RuntimeError, ValueError) as error:
        print(json.dumps(dict(status='tool-error', message=str(error)),
                         separators=(',', ':'), ensure_ascii=False), file=sys.stderr)
        return 3
    print(json.dumps(encode(result), separators=(',', ':'), ensure_ascii=False), file=sys.stderr)
    return 2


if __name__ == '__main__': raise SystemExit(main())
