#!/usr/bin/env python3
"""Test-only entry point for isolated failure scopes; never a normal CLI mode."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.failure_scopes import probe
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.shared import emit_shared


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source', type=Path)
    p.add_argument('--provider', required=True, type=Path)
    p.add_argument('--interface', required=True, type=Path)
    p.add_argument('--output', type=Path)
    p.add_argument('--calls', choices=('inline','shared'), default='inline')
    args = p.parse_args()
    try:
        library = CoreLibrary(args.provider, json.loads(args.interface.read_text()),
                              args.output.parent if args.output else None)
        checked = probe(args.source.read_text(), library, source_name=args.source.name)
        if args.output:
            text, mapping = (Emitter(checked).program_export('run') if args.calls == 'inline'
                             else emit_shared(checked, 'run'))
            args.output.write_text(text)
            args.output.with_suffix('.map.json').write_text(json.dumps(
                dict(source=args.source.name, mappings=mapping), indent=2)+'\n')
        print(json.dumps(dict(status='checked-experimental', report=checked.failure_scope_report)))
        return 0
    except Diagnostic as error:
        print(json.dumps(dict(status='rejected', diagnostic=error.record())))
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
