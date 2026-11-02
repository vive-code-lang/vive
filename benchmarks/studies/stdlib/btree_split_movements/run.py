"""Observe successful exchanges and comparisons in the original checked packed-map constructors."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import gzip
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent / 'btree_split_representations'))
from marks import digest
from products import ROOT, issue
sys.path.insert(0,str(HERE))
from observer import FIELDS, SOURCE, prepare

ROLES = {64:'exterior',32:'packed32',16:'packed16'}
STAGES = ('historical','before','after')


def original():
    groups = defaultdict(list)
    with (SOURCE/'movements.tsv').open() as stream:
        for record in csv.DictReader(stream,delimiter='\t'):
            cap,kind = int(record['capacity']), record['kind']
            frame = tuple(int(record[k]) for k in ('n','q','shape','reverse'))
            groups[cap,kind].append((frame,[int(record[k]) for k in FIELDS]))
    for (cap,kind),rows in groups.items():
        stream = (SOURCE/(str(cap)+'-'+kind+'.tsv')).read_text().splitlines()
        for (frame,fields),line in zip(rows,stream,strict=True):
            expected = [digest(kind,frame[0],frame[1],frame[3]),*fields]
            if list(map(int,line.split())) != expected:
                raise ValueError((cap,kind,frame,'retained complete result and seven counters'))
    return groups


def execute(exe, frames):
    tape = ''.join(' '.join(map(str,row))+'\n' for row in frames)
    p = subprocess.run([exe],input=tape,text=True,capture_output=True,check=True)
    if p.stderr:
        raise ValueError((exe,p.stderr))
    return [list(map(int,line.split())) for line in p.stdout.splitlines()]


def run(args, selected):
    def base(stage,role,kind):
        return args.products/stage/role/kind if args.products else issue(args,stage,role,kind)

    sources = {(stage,cap,kind):base(stage,ROLES[cap],kind)
               for stage in args.stages for cap,kind in selected}
    control_dirs = {(role,kind):base('historical',role,kind) for role in ('rust','cpp') for kind in ('map-word','map-owner')}
    cache = args.movement_products or args.cache/'movement-products'
    def build(key):
        stage,cap,kind = key
        destination = cache/stage/ROLES[cap]/kind
        program = destination/'observed' if args.movement_products else prepare(args,stage,sources[key],destination)
        symbols = json.loads((destination/'build.json').read_text())['symbols']
        if stage=='historical' and symbols != original_symbols[str(cap)+'-'+kind]:
            raise ValueError((stage,cap,kind,'source specialization mismatch'))
        return key,program

    original_symbols = json.loads((SOURCE/'symbols.json').read_text())
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        programs = dict(pool.map(build,sources))
    prepare_seconds = time.monotonic()-start
    start = time.monotonic()
    result = []
    for (stage,cap,kind),program in programs.items():
        rows = selected[cap,kind]
        actual = execute(program,[frame for frame,_ in rows])
        for (frame,fields),values in zip(rows,actual,strict=True):
            h = digest(kind,frame[0],frame[1],frame[3])
            if values != [h,*fields]:
                raise ValueError((stage,cap,kind,frame,values,[h,*fields]))
            result.append(dict(stage=stage,capacity=cap,kind=kind,frame=frame,digest=h,
                               fields=dict(zip(FIELDS,fields,strict=True))))
    controls = []
    for (role,kind),folder in control_dirs.items():
        frames = list(dict.fromkeys(frame for (cap,k),rows in selected.items() if k==kind for frame,_ in rows))
        rows = execute(folder/'clang-pristine',frames)
        for frame,(h,) in zip(frames,rows,strict=True):
            if h != digest(kind,frame[0],frame[1],frame[3]):
                raise ValueError((role,kind,frame,h))
            controls.append(dict(role=role,kind=kind,frame=frame,digest=h))
    return dict(observations=result,controls=controls,prepare_seconds=prepare_seconds,native_and_grade_seconds=time.monotonic()-start)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,default=ROOT)
    parser.add_argument('--cache',type=Path,default=Path('.cache/vive-bench/btree-split-representations'))
    parser.add_argument('--products',type=Path,help='prepared split representation source and language control products')
    parser.add_argument('--movement-products',type=Path,help='prepared construction counter executables')
    for stage in STAGES:
        parser.add_argument('--'+stage+'-core',type=Path)
    parser.add_argument('--stages',nargs='+',choices=STAGES,default=STAGES)
    parser.add_argument('--cc',default='clang-18')
    parser.add_argument('--cxx',default='clang++-18')
    parser.add_argument('--rustc',default='rustc')
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--lake',default='lake')
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--full',action='store_true',help='all 180 original construction records and matched controls')
    parser.add_argument('--regrade',action='store_true',help='grade the retained original seven counters and complete outputs')
    parser.add_argument('--out',type=Path)
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    groups = original()
    result = dict(original_rows=sum(map(len,groups.values())),fields_per_row=len(FIELDS),observations=[],controls=[])
    if not args.regrade:
        selected = groups if args.full else {(cap,kind):[(frame,v) for frame,v in rows if
            frame==((1024,1024,1,0) if kind=='map-word' else (1024,1024,2,1))]
            for (cap,kind),rows in groups.items()}
        result.update(run(args,selected))
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True)
        payload = json.dumps(result).encode()
        args.out.write_bytes(gzip.compress(payload,mtime=0) if args.out.suffix=='.gz' else payload+b'\n')
    print(json.dumps(dict(original_rows=result['original_rows'],observed_records=len(result['observations']),
                          fields=len(result['observations'])*len(FIELDS),complete_control_outputs=len(result['controls']))))


if __name__=='__main__':
    main()
