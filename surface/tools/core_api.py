"""Display a fresh Core declaration query, optionally restricted by name."""
import json
from pathlib import Path
from surface.tools.json_wire import encode


def run(args):
    from surface.tools.core_interface import provider_engine, query
    from surface.tools.core_declarations import select_declarations
    source = str(args.source)
    if source.startswith(('std.', 'std/')) and not Path(source).is_file():
        from surface.tools.native_frontend import request
        source = request('entry-path', path=source, directory=Path.cwd())
    interface = query(source, within=args.within, lake=args.lake,
                      engine=provider_engine(args.core_query, args.lake))
    if args.select is not None:
        interface = select_declarations(interface, args.select)
    print(json.dumps(encode(interface)))
    return 0
