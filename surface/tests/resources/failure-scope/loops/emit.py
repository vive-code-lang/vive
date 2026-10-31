#!/usr/bin/env python3
"""Internal standalone loop probe; not a normal Surface admission command."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.failure_scopes import probe
from surface.compiler.frontend import Emitter
from surface.compiler.shared import emit_shared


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
    library = CoreLibrary(args.provider, json.loads(args.interface.read_text()), args.output.parent)
    checked = probe(args.source.read_text(), library, source_name=args.source.name, experimental_loops=True,
                    terminal_sharing=args.share_terminals)
    report = checked.failure_scope_report
    assert report['loop_scope'] and report['ordinary_custody_rechecked']
    assert report['experimental'] and not report['public_admission']
    text, mappings = (Emitter(checked).program_export(args.entry) if args.calls == 'inline'
                      else emit_shared(checked, args.entry))
    args.output.write_text(text)
    args.output.with_suffix('.map.json').write_text(json.dumps(mappings, indent=2) + '\n')
    print(json.dumps(dict(status='experimental-loop-emission', report=report,
                         source=checked.source, mappings=mappings)))


if __name__ == '__main__':
    main()
