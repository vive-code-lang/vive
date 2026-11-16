#!/usr/bin/env python3
"""Internal-only Source declaration probe with structured diagnostics."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.storage_replay import replay
from surface.tests.native import Diagnostic, Provider, check, export


def main():
    if '--storage' in sys.argv[1:]:
        return replay(__file__, sys.argv[1:])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--provider', type=Path, required=True)
    parser.add_argument('--interface', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--calls', choices=('inline', 'shared'), required=True)
    args = parser.parse_args()
    source = args.source.read_text()
    library = Provider(args.provider, json.loads(args.interface.read_text()), args.output.parent,
                          experimental_word_outcomes=True)
    try:
        checked = check(source, library)
        core, mappings = export(checked, 'run', calls=args.calls)
    except Diagnostic as error:
        print(json.dumps(dict(status='refused', public_admission=False, source=source,
            diagnostic=dict(code=error.code, message=error.message, line=error.token.line, column=error.token.column))))
        return 2
    args.output.write_text(core)
    args.output.with_suffix('.map.json').write_text(json.dumps(mappings, indent=2) + '\n')
    print(json.dumps(dict(status='internal-declaration-emission', public_admission=False, source=source,
        api=checked.api('run'), mappings=mappings, inputs=len(checked.functions['run']['parameters']),
        outputs=checked.functions['run']['result_width'], calls=args.calls)))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
