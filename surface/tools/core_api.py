"""Display a fresh Core declaration query, optionally restricted by name."""
import json
from surface.compiler.json_wire import encode


def run(args):
    if args.entry or args.output or args.source_map or args.inputs != '[]' or args.calls != 'inline' or args.opt != '2' or args.core_library:
        raise ValueError('core-api accepts only source, --within, --select, --core-query and --lake')
    from surface.compiler.core_interface import query
    from surface.compiler.declarations import select_declarations
    interface = query(args.source, within=args.within, lake=args.lake,
                      engine=args.core_query or 'interpreted')
    if args.select is not None:
        interface = select_declarations(interface, args.select)
    print(json.dumps(encode(interface)))
    return 0
