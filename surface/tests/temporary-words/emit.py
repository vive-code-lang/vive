#!/usr/bin/env python3
"""Opt-in emitter receiver; ordinary CLI source admission still checks the input."""
import argparse
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.modules import load
from surface.compiler.frontend import Emitter
from surface.compiler.shared import emit_shared


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('--provider',required=True,type=Path)
    p.add_argument('--interface',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--entry',required=True)
    p.add_argument('--calls',choices=('inline','shared'),default='inline')
    p.add_argument('--lazy-locals',action='store_true')
    args=p.parse_args()
    library=CoreLibrary(args.provider,json.loads(args.interface.read_text()),args.output.parent)
    checked=load(args.source,library)
    text,mapping=(Emitter(checked,temporary_outputs=True,lazy_locals=args.lazy_locals).program_export(args.entry) if args.calls=='inline'
                  else emit_shared(checked,args.entry,temporary_outputs=True,lazy_locals=args.lazy_locals))
    args.output.write_text(text)
    args.output.with_suffix('.map.json').write_text(json.dumps(dict(source=args.source.name,mappings=mapping),indent=2)+'\n')
    print(json.dumps(dict(status='experimental-emission',source_admission='normal',temporary_outputs=True,lazy_locals=args.lazy_locals,
                         entry=args.entry,calls=args.calls,mappings=len(mapping))))


if __name__=='__main__':main()
