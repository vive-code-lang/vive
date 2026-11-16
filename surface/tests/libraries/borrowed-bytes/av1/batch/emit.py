#!/usr/bin/env python3
"""Internal bounded export group: one checked source, fresh emitters, no cache."""
import argparse
import json
from pathlib import Path
import re
import sys

ROOT=Path(__file__).resolve().parents[6]
sys.path.insert(0,str(ROOT))
from surface.tests.native import Diagnostic, request

MAX_ENTRIES=8


def products(source,provider,interface,destination,entries,storage,calls):
    if not 1<=len(entries)<=MAX_ENTRIES or len(set(entries))!=len(entries):
        raise ValueError('select one to eight distinct entries')
    if any(not re.fullmatch('[A-Za-z_][A-Za-z_0-9]*',entry) for entry in entries):
        raise ValueError('select explicit simple entry names')
    if storage not in ('ordinary','temporary','lazy') or calls not in ('inline','shared'):
        raise ValueError('unknown emission strategy')
    options=dict(experimentalWordOutcomes=True,experimentalByteViews=True)
    group=request('export-group',path='<source>',source=source,profile='scalar-0/internal-byte-views',
        provider=str(provider),providerInterface=interface,providerOptions=options,outputDir=str(destination),
        allowProvider=True,entries=entries,calls=calls,
        storage=dict(temporary_outputs=storage!='ordinary',lazy_locals=storage=='lazy'))
    result=[]
    for item in group['entries']:
        receipt=dict(status='experimental-byte-view-emission',normal_admission=False,
            source=source,api=item['api'],entry=item['entry'],storage=storage,calls=calls,
            outputs=item['result_width'],mappings=item['mappings'])
        result.append(dict(entry=item['entry'],core=item['core'],receipt=receipt))
    return result


def publish(destination,planned):
    # All source planning precedes this exclusive reservation. Existing targets,
    # including an empty directory or symlink, are never replaced.
    destination.mkdir()
    created=[]
    try:
        for item in planned:
            for name,value in [(item['entry']+'.vive',item['core']),
                    (item['entry']+'.map.json',json.dumps(item['receipt']['mappings'],indent=2)+'\n')]:
                path=destination/name
                with path.open('x') as file:
                    created.append(path);file.write(value)
        receipt=dict(status='experimental-export-batch',normal_admission=False,
            entries=[item['receipt'] for item in planned])
        manifest=destination/'manifest.json'
        with manifest.open('x') as file:
            created.append(manifest);file.write(json.dumps(receipt,indent=2)+'\n')
        return receipt
    except BaseException:
        for path in reversed(created):path.unlink(missing_ok=True)
        destination.rmdir()
        raise


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('--provider',type=Path,required=True)
    parser.add_argument('--interface',type=Path,required=True)
    parser.add_argument('--entry',action='append',required=True)
    parser.add_argument('--storage',choices=('ordinary','temporary','lazy'),required=True)
    parser.add_argument('--calls',choices=('inline','shared'),required=True)
    parser.add_argument('--output-dir',type=Path,required=True)
    args=parser.parse_args();destination=args.output_dir.absolute()
    if destination.exists() or destination.is_symlink():raise FileExistsError(destination)
    planned=products(args.source.read_text(),args.provider,json.loads(args.interface.read_text()),
        destination,args.entry,args.storage,args.calls)
    print(json.dumps(publish(destination,planned)))


if __name__=='__main__':
    try:main()
    except Diagnostic as error:
        print(json.dumps(dict(status='rejected-export-batch',normal_admission=False,diagnostic=error.record())),file=sys.stderr)
        raise SystemExit(2)
    except (ValueError,OSError) as error:
        print(json.dumps(dict(status='rejected-export-batch',normal_admission=False,
            diagnostic=dict(code='S_BATCH',message=str(error)))),file=sys.stderr)
        raise SystemExit(2)
