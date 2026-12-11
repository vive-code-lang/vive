"""Filesystem publication, native linking and editor commands around Lean Surface requests."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
if __name__ == '__main__':
    sys.path.insert(0, str(ROOT))


def main(argv):
    cmd, *rest = argv
    from surface.tools.native_frontend import Diagnostic
    from surface.tools.core_interface import CoreSourceRejected
    try:
        if cmd == 'context':
            from surface.tools.context import main as context
            return context(rest)
        if cmd == 'edit':
            from surface.tools.edit_command import main as edit
            return edit(rest)
        if cmd == 'emit-core-exports':
            from surface.tools.export_groups import main as exports
            return exports(rest)
        parser = argparse.ArgumentParser(prog=f'vive {cmd}')
        # Keep an explicit ./ until Core resolves the command spelling.
        parser.add_argument('source')
        parser.add_argument('--core-query', choices=('interpreted', 'compiled'))
        parser.add_argument('--lake')
        if cmd == 'core-api':
            from surface.tools.core_api import run
            parser.add_argument('--within', action='store_true')
            parser.add_argument('--select', metavar='NAME', action='append', help='repeat to select more declarations')
        elif cmd == 'build-lib':
            from surface.tools.native_library import run
            parser.add_argument('--entry')
            parser.add_argument('--entries', nargs='+')
            parser.add_argument('-o', '--output', metavar='DIR', type=Path, help='new library directory (required)')
            parser.add_argument('--export-name')
            parser.add_argument('--calls', choices=('inline', 'shared', 'auto'), default='inline')
            parser.add_argument('--opt', choices=('0', '2', 's'), default='2')
            parser.add_argument('--link-layout', choices=('compact',))
            parser.add_argument('--core-library', type=Path)
            parser.add_argument('--inputs', default='[]', help=argparse.SUPPRESS)
            parser.add_argument('--map', dest='source_map', type=Path, help=argparse.SUPPRESS)
        else:
            raise ValueError(f'unknown host operation {cmd}')
        opts, unused = parser.parse_known_args(rest)
        if unused:
            flag = unused[0]
            if flag == '--export-name':
                raise ValueError('--export-name is supported only by emit-core-export or build-lib')
            if flag == '--calls':
                raise ValueError('use --calls with emit-core-export, emit-core-exports or build-lib')
            if flag in ('--entries', '--link-layout'):
                raise ValueError(f'{flag} requires build-lib')
            if flag in ('--select', '--within'):
                raise ValueError(f'{flag} requires core-api')
            raise ValueError(f'{cmd} does not accept {flag}')
        return run(opts)
    except (Diagnostic, CoreSourceRejected) as error:
        print(json.dumps({'status':'rejected','diagnostic':error.record()}), file=sys.stderr)
        return 2
    except (OSError, UnicodeError, ValueError, RuntimeError, subprocess.TimeoutExpired) as error:
        print(json.dumps({'status':'tool-error','message':str(error)}), file=sys.stderr)
        return 3


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
