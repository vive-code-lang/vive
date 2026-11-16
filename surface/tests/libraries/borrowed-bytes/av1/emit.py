#!/usr/bin/env python3
"""Explicit internal byte-source receiver; no normal CLI admission flag."""
import argparse
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[5]
sys.path.insert(0,str(ROOT))
from surface.tests.fixtures.storage_replay import replay
from surface.tests.native import Provider, check, export


def main():
    if '--storage' in sys.argv[1:]:
        return replay(__file__, sys.argv[1:])
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('--provider',type=Path,required=True)
    p.add_argument('--interface',type=Path,required=True)
    p.add_argument('--entry',required=True)
    p.add_argument('--calls',choices=('inline','shared'),required=True)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    library=Provider(args.provider,json.loads(args.interface.read_text()),args.output.parent,
        experimental_word_outcomes=True,experimental_byte_views=True)
    source=args.source.read_text();checked=check(source,library)
    text,mappings=export(checked, args.entry, calls=args.calls)
    args.output.write_text(text)
    args.output.with_suffix('.map.json').write_text(json.dumps(mappings,indent=2)+'\n')
    print(json.dumps(dict(status='experimental-byte-view-emission',normal_admission=False,
        source=source,api=checked.api(args.entry),entry=args.entry,calls=args.calls,
        outputs=checked.functions[args.entry]['result_width'],mappings=mappings)))


if __name__=='__main__':
    raise SystemExit(main())
