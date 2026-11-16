#!/usr/bin/env python3
"""Internal standalone loop probe; not a normal Surface admission command."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from surface.tests.native import Provider, export, load


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source', type=Path)
    p.add_argument('--provider', type=Path, required=True)
    p.add_argument('--interface', type=Path, required=True)
    p.add_argument('--calls', choices=('inline', 'shared'), required=True)
    p.add_argument('--entry', required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--share-terminals', action='store_true')
    args = p.parse_args()
    library = Provider(args.provider, json.loads(args.interface.read_text()), args.output.parent)
    source = args.source.read_text()
    checked = load(args.source, library, source=source, experimental_failure_scopes=True,
                   isolated_failure_scopes=True, experimental_loops=True,
                   terminal_sharing=args.share_terminals)
    report = checked.observation['failure_scope_report']
    assert report['loop_scope'] and report['ownership_checked']
    assert report['experimental'] and not report['public_admission']
    text, mappings = export(checked, args.entry, calls=args.calls)
    args.output.write_text(text)
    args.output.with_suffix('.map.json').write_text(json.dumps(mappings, indent=2) + '\n')
    print(json.dumps(dict(status='experimental-loop-emission', report=report,
                         source=source, mappings=mappings)))


if __name__ == '__main__':
    main()
