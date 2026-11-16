#!/usr/bin/env python3
"""Separate experimental process; never normal structured-call admission."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.native import Provider, check, export


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source', type=Path)
    p.add_argument('--provider', type=Path, required=True)
    p.add_argument('--interface', type=Path, required=True)
    p.add_argument('--entry', required=True)
    p.add_argument('--calls', choices=('inline', 'shared'), required=True)
    p.add_argument('--storage', choices=('ordinary', 'temporary', 'lazy'), default='ordinary')
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    library = Provider(args.provider, json.loads(args.interface.read_text()), args.output.parent,
                          experimental_word_outcomes=True)
    source = args.source.read_text()
    checked = check(source, library)
    options = dict(temporary_outputs=args.storage != 'ordinary', lazy_locals=args.storage == 'lazy')
    text, mappings = export(checked, args.entry, calls=args.calls, **options)
    args.output.write_text(text)
    args.output.with_suffix('.map.json').write_text(json.dumps(mappings, indent=2) + '\n')
    print(json.dumps(dict(status='experimental-structured-word-emission', public_admission=False,
        source=source, api=checked.api(args.entry), storage=args.storage,
        inputs=len(checked.functions[args.entry]['parameters']),
        outputs=checked.functions[args.entry]['result_width'],
        mappings=mappings)))


if __name__ == '__main__':
    main()
