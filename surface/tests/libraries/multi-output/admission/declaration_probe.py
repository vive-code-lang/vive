#!/usr/bin/env python3
"""Internal-only Source declaration probe with structured diagnostics."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--provider', type=Path, required=True)
    parser.add_argument('--interface', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--calls', choices=('inline', 'shared'), required=True)
    parser.add_argument('--storage', choices=('ordinary', 'temporary', 'lazy'), required=True)
    args = parser.parse_args()
    source = args.source.read_text()
    library = CoreLibrary(args.provider, json.loads(args.interface.read_text()), args.output.parent,
                          experimental_word_outcomes=True)
    try:
        checked = Checked(source, library)
        options = dict(temporary_outputs=args.storage != 'ordinary', lazy_locals=args.storage == 'lazy')
        core, mappings = (Emitter(checked, **options).program_export('run') if args.calls == 'inline'
                          else emit_shared(checked, 'run', **options))
    except Diagnostic as error:
        print(json.dumps(dict(status='refused', public_admission=False, source=source,
            diagnostic=dict(code=error.code, message=error.message, line=error.token.line, column=error.token.column))))
        return 2
    args.output.write_text(core)
    args.output.with_suffix('.map.json').write_text(json.dumps(mappings, indent=2) + '\n')
    print(json.dumps(dict(status='internal-declaration-emission', public_admission=False, source=source,
        api=checked.api('run'), mappings=mappings, inputs=len(checked.functions['run'].params),
        outputs=checked.functions['run'].result.width, storage=args.storage, calls=args.calls)))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
