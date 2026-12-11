"""Display a fresh Core declaration query, optionally restricted by name."""
import json
from surface.tools.json_wire import encode


def run(args):
    from surface.tools.core_interface import provider_engine, query
    from surface.tools.core_declarations import select_declarations
    interface = query(args.source, within=args.within, lake=args.lake,
                      engine=provider_engine(args.core_query, args.lake))
    if args.select is not None:
        interface = select_declarations(interface, args.select)
    print(json.dumps(encode(interface)))
    return 0
