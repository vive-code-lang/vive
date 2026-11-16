#!/usr/bin/env python3
"""Opt-in emitter receiver; ordinary CLI source admission still checks the input."""
import argparse
import importlib
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT))
from surface.tests.native import Provider, export, load


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('--provider',required=True,type=Path)
    p.add_argument('--interface',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--entry',required=True)
    p.add_argument('--calls',choices=('inline','shared'),default='inline')
    p.add_argument('--lazy-locals',action='store_true')
    p.add_argument('--omit-scratch-drops',action='store_true')
    args=p.parse_args()
    if args.lazy_locals and args.omit_scratch_drops:
        p.error('lazy locals and terminal-drop omission are separate experiments')
    library=Provider(args.provider,json.loads(args.interface.read_text()),args.output.parent)
    checked=load(args.source,library)
    text,mapping=(export(checked, args.entry, temporary_outputs=True, lazy_locals=args.lazy_locals) if args.calls=='inline'
                  else export(checked, args.entry, temporary_outputs=True, lazy_locals=args.lazy_locals, calls="shared"))
    removed=0
    if args.omit_scratch_drops:
        transform=importlib.import_module('surface.tests.temporary-words.terminal-drops.transform')
        text,mapping,removed=transform.omit_terminal_word_drops(text,mapping)
    args.output.write_text(text)
    args.output.with_suffix('.map.json').write_text(json.dumps(dict(source=args.source.name,mappings=mapping),indent=2)+'\n')
    print(json.dumps(dict(status='experimental-emission',source_admission='normal',temporary_outputs=True,lazy_locals=args.lazy_locals,
                         omit_scratch_drops=args.omit_scratch_drops,removed_terminal_drops=removed,
                         entry=args.entry,calls=args.calls,mappings=len(mapping))))


if __name__=='__main__':main()
