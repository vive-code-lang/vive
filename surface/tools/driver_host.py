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
        parser = argparse.ArgumentParser(prog=f'surface/vive {cmd}')
        parser.add_argument('source', type=Path)
        parser.add_argument('--entry')
        parser.add_argument('--entries', nargs='+')
        parser.add_argument('-o', '--output', type=Path)
        parser.add_argument('--export-name')
        parser.add_argument('--calls', choices=('inline','shared','auto'), default='inline')
        parser.add_argument('--within', action='store_true')
        parser.add_argument('--select', action='append')
        parser.add_argument('--inputs', default='[]')
        parser.add_argument('--opt', choices=('0','2','s'),default='2')
        parser.add_argument('--map',dest='source_map',type=Path)
        parser.add_argument('--link-layout',choices=('compact',))
        parser.add_argument('--core-library',type=Path)
        parser.add_argument('--core-query',choices=('interpreted','compiled'))
        parser.add_argument('--lake')
        opts = parser.parse_args(rest)
        if opts.link_layout is not None and cmd != 'build-lib':
            raise ValueError('--link-layout requires build-lib')
        if opts.entries is not None and cmd != 'build-lib':
            raise ValueError('--entries requires build-lib')
        if opts.select is not None and cmd != 'core-api':
            raise ValueError('--select requires core-api')
        if opts.export_name is not None and cmd != 'build-lib':
            raise ValueError('--export-name is supported only by emit-core-export or build-lib')
        if cmd == 'core-api':
            from surface.tools.core_api import run
        elif cmd == 'build-lib':
            from surface.tools.native_library import run
        else:
            raise ValueError(f'unknown host operation {cmd}')
        return run(opts)
    except (Diagnostic, CoreSourceRejected) as error:
        print(json.dumps({'status':'rejected','diagnostic':error.record()}), file=sys.stderr)
        return 2
    except (OSError, UnicodeError, ValueError, RuntimeError, subprocess.TimeoutExpired) as error:
        print(json.dumps({'status':'tool-error','message':str(error)}), file=sys.stderr)
        return 3


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
