#!/usr/bin/env python3
"""Test-only entry point for isolated failure scopes; never a normal CLI mode."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.native import Diagnostic, Provider, export, load


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source', type=Path)
    p.add_argument('--provider', required=True, type=Path)
    p.add_argument('--interface', required=True, type=Path)
    p.add_argument('--output', type=Path)
    p.add_argument('--calls', choices=('inline','shared'), default='inline')
    args = p.parse_args()
    try:
        library = Provider(args.provider, json.loads(args.interface.read_text()),
                           args.output.parent if args.output else None)
        checked = load(args.source, library, source=args.source.read_text(),
                       experimental_failure_scopes=True, isolated_failure_scopes=True)
        if args.output:
            text, mapping = export(checked, 'run', calls=args.calls)
            args.output.write_text(text)
            args.output.with_suffix('.map.json').write_text(json.dumps(
                dict(source=args.source.name, mappings=mapping), indent=2)+'\n')
        print(json.dumps(dict(status='checked-experimental', report=checked.observation['failure_scope_report'])))
        return 0
    except Diagnostic as error:
        print(json.dumps(dict(status='rejected', diagnostic=error.record())))
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
