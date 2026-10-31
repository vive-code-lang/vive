"""Development CLI. Core remains the public checked execution boundary."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CORE = ROOT / 'core'


def tool(name):
    path = CORE / '.lake/build/bin' / name
    if not path.is_file():
        raise RuntimeError(f'Core tool {name} is unavailable; build the pinned core toolchain first')
    return str(path)


def command(args, *, timeout=60):
    result = subprocess.run([str(x) for x in args], cwd=CORE, capture_output=True,
                            text=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f'tool failed ({result.returncode}): {args[0]}\n{result.stderr[-3000:]}')
    return result.stdout


def observe(text, result_type):
    data = json.loads(text)
    if data.get('status') == 'err':
        return {'status': 'trap'}
    if data.get('status') != 'ok':
        raise RuntimeError('unexpected Core result status')
    values = [r['word'] for r in data['rows'] if r.get('word') is not None]
    if len(values) != 1:
        raise RuntimeError('unexpected Core result shape')
    if result_type == 'Bool' and values[0] not in (0, 1):
        raise RuntimeError('invalid Bool result from Core')
    return {'status': 'ok', 'value': bool(values[0]) if result_type == 'Bool' else values[0]}


def main(argv=None):
    arguments = list(sys.argv[1:] if argv is None else argv)
    if arguments and arguments[0] == 'emit-core-exports':
        # The standalone launcher exposes compiler/, while tools use the
        # repository's canonical surface package, just like edit dispatch.
        sys.path.insert(0, str(ROOT))
        from surface.tools.export_groups import main as export_main
        return export_main(arguments[1:])
    if arguments and arguments[0] == 'edit':
        # The command owns its diagnostics and canonical Surface module types.
        sys.path.insert(0, str(ROOT))
        from surface.tools.edit_command import main as edit_main
        return edit_main(arguments[1:])
    # Tool dispatch uses the canonical surface package. Loading compiler's
    # scalar pipeline first would initialize a second frontend for those tools.
    from .frontend import Diagnostic, Emitter, PROFILE
    from .shared import emit_shared
    from .core_interface import CoreSourceRejected
    parser = argparse.ArgumentParser(description='Vive Surface scalar-0 development frontend',
                                     epilog="For grouped pure exports, use 'emit-core-exports --help'. For body edits, use 'edit inspect' or 'edit apply'.")
    parser.add_argument('command', choices=['check', 'api', 'core-api', 'emit-core', 'emit-core-export', 'emit-core-unit', 'run', 'build'])
    parser.add_argument('source', type=Path)
    parser.add_argument('--entry', help='public function, or private typed-unit body; defaults to main for execution, all exports for api')
    parser.add_argument('--export-name', help='emit-core-export: opt-in public Core name with private shared helpers')
    parser.add_argument('--inputs', default='[]', help='JSON array of input integers/booleans')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--map', dest='source_map', type=Path)
    parser.add_argument('--opt', choices=['0', '2'], default='2')
    parser.add_argument('--calls', choices=['inline', 'shared'], default='inline',
                        help='experimental callable export strategy; default inline')
    parser.add_argument('--within', action='store_true', help='core-api: query the entry module lexical scope')
    parser.add_argument('--select', action='append', metavar='NAME',
                        help='core-api: retain selected declarations and dependent types; repeat for multiple names')
    parser.add_argument('--lake', help="path to Core's pinned Lake for declaration queries")
    parser.add_argument('--core-query', choices=['interpreted', 'compiled'],
                        help='declaration engine; compiled trades a larger first build for faster repeated queries')
    parser.add_argument('--core-library', type=Path, help='checked Core provider for private scalar or owner binding declarations')
    args = parser.parse_args(arguments)
    try:
        if args.select is not None and args.command != 'core-api':
            raise ValueError('--select requires core-api')
        if args.export_name is not None and args.command != 'emit-core-export':
            raise ValueError('--export-name is supported only by emit-core-export')
        if args.command == 'core-api':
            if args.entry or args.output or args.source_map or args.inputs != '[]' or args.calls != 'inline' or args.opt != '2' or args.core_library:
                raise ValueError('core-api accepts only source, --within, --select, --core-query and --lake')
            from .core_interface import query, select_declarations
            interface = query(args.source, within=args.within, lake=args.lake,
                              engine=args.core_query or 'interpreted')
            if args.select is not None:
                interface = select_declarations(interface, args.select)
            print(json.dumps(interface))
            return 0
        if args.within or (args.lake and not args.core_library):
            raise ValueError('--within requires core-api; --lake requires core-api or --core-library')
        if args.core_query and not args.core_library:
            raise ValueError('--core-query requires core-api or --core-library')
        if args.calls == 'shared' and args.command != 'emit-core-export':
            raise ValueError('--calls shared is supported only by emit-core-export')
        library = None
        if args.core_library:
            if args.command in ('emit-core-export', 'emit-core-unit') and not args.output:
                raise ValueError('library emission requires --output to anchor relative Core imports')
            from .core_interface import query
            from .core_calls import CoreLibrary
            library = CoreLibrary(args.core_library, query(args.core_library, lake=args.lake,
                                                         engine=args.core_query or 'interpreted'),
                                  args.output.resolve().parent if args.output else None)
        from .modules import load
        checked = load(args.source, library=library)
        if args.command == 'api':
            print(json.dumps(checked.api(args.entry), sort_keys=True)); return 0
        if args.command == 'check':
            result = {'status': 'checked', 'profile': PROFILE,
                      'functions': len(checked.functions), 'core_admission': 'not-run'}
            if hasattr(checked, 'operation_profile'):
                result['private_unit_profile'] = checked.operation_profile
            print(json.dumps(result)); return 0
        args.entry = args.entry or 'main'
        inputs = json.loads(args.inputs)
        if not isinstance(inputs, list):
            raise ValueError('--inputs must be a JSON array')
        if args.command == 'emit-core-unit':
            if inputs:
                raise ValueError('emit-core-unit binds typed inputs at runtime; omit --inputs')
            from .operation_units import emit_unit
            generated, mapping = emit_unit(checked, args.entry)
        elif args.command == 'emit-core-export':
            if inputs:
                raise ValueError('emit-core-export binds inputs at runtime; omit --inputs')
            generated, mapping = (emit_shared(checked, args.entry, export_name=args.export_name) if args.calls == 'shared'
                                  else Emitter(checked).program_export(args.entry, export_name=args.export_name))
        else:
            generated, mapping = Emitter(checked).program(args.entry, inputs)
        if args.source_map:
            args.source_map.write_text(json.dumps({'source': args.source.name,
                'mappings': mapping}, indent=2) + '\n')
        if args.command in ('emit-core', 'emit-core-export', 'emit-core-unit'):
            if args.output:
                args.output.write_text(generated)
            else:
                print(generated, end='')
            return 0
        if args.command == 'build' and not args.output:
            raise ValueError('build requires --output')
        with tempfile.TemporaryDirectory(prefix='vive-surface-') as directory:
            directory = Path(directory)
            core = directory / 'program.vive'; core.write_text(generated)
            command([tool('vive'), 'check-exe', core])
            if args.command == 'run':
                result = observe(command([tool('vive'), 'run', core]), checked.functions[args.entry].result)
                print(json.dumps(result)); return 0 if result['status'] == 'ok' else 1
            c = directory / 'program.c'; c.write_text(command([tool('nativeC'), core]))
            cc = os.environ.get('CC') or shutil.which('cc') or shutil.which('clang')
            if not cc:
                raise RuntimeError('C compiler unavailable; native stage cannot be skipped')
            # Fresh temporary binary: a failed build never publishes partial output.
            binary = directory / 'program'
            command([cc, '-std=c11', '-O'+args.opt, '-DVIVE_OBSERVE=1', '-pthread',
                     '-I', CORE / 'runtime', c, CORE / 'runtime/runtime.c', '-o', binary])
            output = args.output.resolve()
            with tempfile.NamedTemporaryFile(dir=output.parent, delete=False) as temp:
                temporary = Path(temp.name)
            try:
                shutil.copyfile(binary, temporary); temporary.chmod(0o755)
                os.replace(temporary, output)
            finally:
                temporary.unlink(missing_ok=True)
            print(json.dumps({'status': 'built', 'profile': PROFILE,
                              'format': 'Core observation JSON executable',
                              'bytes': output.stat().st_size}))
            return 0
    except (Diagnostic, CoreSourceRejected) as error:
        print(json.dumps({'status': 'rejected', 'diagnostic': error.record()}), file=sys.stderr)
        return 2
    except (OSError, UnicodeError, ValueError, RuntimeError, subprocess.TimeoutExpired) as error:
        print(json.dumps({'status': 'tool-error', 'message': str(error)}), file=sys.stderr)
        return 3


if __name__ == '__main__':
    sys.exit(main())
