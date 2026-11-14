"""Development CLI. Core remains the public checked execution boundary."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def main(argv=None):
    arguments = list(sys.argv[1:] if argv is None else argv)
    if arguments and arguments[0] == 'emit-core-exports':
        sys.path.insert(0, str(ROOT))
        from surface.tools.export_groups import main as export_main
        return export_main(arguments[1:])
    if arguments and arguments[0] == 'edit':
        sys.path.insert(0, str(ROOT))
        from surface.tools.edit_command import main as edit_main
        return edit_main(arguments[1:])
    from .model import Diagnostic, PROFILE, Token
    from .json_wire import decode_inputs, encode
    from .core_interface import CoreSourceRejected
    parser = argparse.ArgumentParser(description='Vive Surface scalar-0 development frontend',
                                     epilog="For grouped pure exports, use 'emit-core-exports --help'. For body edits, use 'edit inspect' or 'edit apply'.")
    parser.add_argument('command', choices=['check', 'api', 'core-api', 'emit-core', 'emit-core-export', 'emit-core-unit', 'run', 'build', 'build-lib'])
    parser.add_argument('source', type=Path)
    parser.add_argument('--entry', help='public function, or private typed-unit body; defaults to main for execution, all exports for api')
    parser.add_argument('--entries', nargs='+', metavar='NAME',
                        help='build-lib: package one to eight public Source entries into one library')
    parser.add_argument('--export-name', help='emit-core-export: public Core name; build-lib: public C symbol')
    parser.add_argument('--inputs', default='[]', help='JSON array of input integers/booleans')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--map', dest='source_map', type=Path)
    parser.add_argument('--opt', choices=['0', '2', 's'], default='2',
                        help='build: C optimization level; s optimizes for size')
    parser.add_argument('--link-layout', choices=['compact'],
                        help='build-lib: opt-in stripped compact ELF layout; default unchanged')
    parser.add_argument('--calls', choices=['inline', 'shared', 'auto'], default='inline',
                        help='callable export strategy; auto bounds pure scalar helper expansion; default inline')
    parser.add_argument('--within', action='store_true', help='core-api: query the entry module lexical scope')
    parser.add_argument('--select', action='append', metavar='NAME',
                        help='core-api: retain selected declarations and dependent types; repeat for multiple names')
    parser.add_argument('--lake', help="path to Core's pinned Lake for declaration queries")
    parser.add_argument('--core-query', choices=['interpreted', 'compiled'],
                        help='declaration engine; compiled trades a larger first build for faster repeated queries')
    parser.add_argument('--core-library', type=Path, help='checked Core provider for private scalar or owner binding declarations')
    args = parser.parse_args(arguments)
    try:
        if args.link_layout is not None and args.command != 'build-lib':
            raise ValueError('--link-layout requires build-lib')
        if args.entries is not None and args.command != 'build-lib':
            raise ValueError('--entries requires build-lib')
        if args.select is not None and args.command != 'core-api':
            raise ValueError('--select requires core-api')
        if args.export_name is not None and args.command not in ('emit-core-export', 'build-lib'):
            raise ValueError('--export-name is supported only by emit-core-export or build-lib')
        if args.command == 'core-api':
            from surface.tools.core_api import run
            return run(args)
        if args.within or (args.lake and not args.core_library):
            raise ValueError('--within requires core-api; --lake requires core-api or --core-library')
        if args.core_query and not args.core_library:
            raise ValueError('--core-query requires core-api or --core-library')
        if args.calls != 'inline' and args.command not in ('emit-core-export', 'build-lib'):
            raise ValueError('--calls ' + args.calls + ' is supported only by emit-core-export or build-lib')
        if args.command == 'build-lib':
            from surface.tools.native_library import run
            return run(args)
        library = None
        if args.core_library:
            if args.command in ('emit-core-export', 'emit-core-unit') and not args.output:
                raise ValueError('library emission requires --output to anchor relative Core imports')
            from .core_interface import query
            from .core_calls import CoreLibrary
            library = CoreLibrary.for_source(args.core_library, query(args.core_library, lake=args.lake,
                                                         engine=args.core_query or 'interpreted'),
                                  args.output.resolve().parent if args.output else None)
        from .modules import load
        checked = load(args.source, library=library)
        if args.command == 'api':
            print(json.dumps(encode(checked.api(args.entry)), sort_keys=True)); return 0
        if args.command == 'check':
            result = {'status': 'checked', 'profile': checked.interface_profile(checked.functions.values()),
                      'functions': len(checked.functions), 'core_admission': 'not-run'}
            if hasattr(checked, 'operation_profile'):
                result['private_unit_profile'] = checked.operation_profile
            print(json.dumps(encode(result))); return 0
        from .lowering import Emitter
        from .shared import emit_shared
        args.entry = args.entry or 'main'
        inputs = json.loads(args.inputs)
        if not isinstance(inputs, list):
            raise ValueError('--inputs must be a JSON array')
        token = checked.functions[args.entry].token if args.entry in checked.functions else Token(args.entry, 1, 1)
        inputs = decode_inputs(inputs, token)
        call_selection = None
        if args.command == 'emit-core-unit':
            if inputs:
                raise ValueError('emit-core-unit binds typed inputs at runtime; omit --inputs')
            from .operation_units import emit_unit
            generated, mapping = emit_unit(checked, args.entry)
        elif args.command == 'emit-core-export':
            if inputs:
                raise ValueError('emit-core-export binds inputs at runtime; omit --inputs')
            if args.calls == 'auto':
                from .call_planning import emit_auto
                generated, mapping, call_selection = emit_auto(checked, args.entry, export_name=args.export_name)
            else:
                generated, mapping = (emit_shared(checked, args.entry, export_name=args.export_name) if args.calls == 'shared'
                                      else Emitter(checked).program_export(args.entry, export_name=args.export_name))
        else:
            generated, mapping = Emitter(checked).program(args.entry, inputs)
        if args.source_map:
            args.source_map.write_text(json.dumps(encode({'source': args.source.name,
                'mappings': mapping, **({'call_selection': call_selection} if call_selection is not None else {})}), indent=2) + '\n')
        if args.command in ('emit-core', 'emit-core-export', 'emit-core-unit'):
            if args.output:
                args.output.write_text(generated)
            else:
                print(generated, end='')
            return 0
        from .native_driver import execute
        result_type = checked.functions[args.entry].result
        return execute(args, generated, result_type, checked.domains.get(result_type))
    except (Diagnostic, CoreSourceRejected) as error:
        print(json.dumps(encode({'status': 'rejected', 'diagnostic': error.record()})), file=sys.stderr)
        return 2
    except (OSError, UnicodeError, ValueError, RuntimeError, subprocess.TimeoutExpired) as error:
        print(json.dumps(encode({'status': 'tool-error', 'message': str(error)})), file=sys.stderr)
        return 3


if __name__ == '__main__':
    sys.exit(main())
