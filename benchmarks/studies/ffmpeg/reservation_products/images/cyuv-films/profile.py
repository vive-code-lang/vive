"""Profile one complete registered CYUV/Aura film pass at surviving linked symbols."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from run import Products
from reservation_products import studies


def linked_sizes(exe):
    rows = subprocess.check_output(['nm','-S','--defined-only',exe],text=True).splitlines()
    return {fields[-1]:int(fields[1],16) for row in rows if len(fields:=row.split())==4}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache',type=Path,required=True)
    parser.add_argument('--sources',type=Path)
    parser.add_argument('--cyuv',type=Path)
    parser.add_argument('--aura',type=Path)
    parser.add_argument('--artifacts',type=Path,required=True)
    args = parser.parse_args()
    work = args.artifacts.resolve()
    work.mkdir(parents=True)
    inputs = {codec:path.resolve() for codec,path in (('cyuv',args.cyuv),('aura',args.aura)) if path}
    products = Products(args.cache.resolve(),{},inputs,args.sources.resolve() if args.sources else None)
    study = studies()['cyuv-films']
    report = []
    for job in study.driver().jobs(study,products,work):
        if not job.name.endswith('-resident'):
            continue
        codec = job.name.split('-')[0]
        for arm,proof in job.qualification.items():
            exe,film,golden,_,mode = proof
            command = [exe,film,golden,'1',mode]
            sizes = linked_sizes(exe)
            symbols = ['cyuv_decode_frame']
            if arm.endswith('vive'):
                symbols += ['vive_cyuv_width','vive_cyuv_layout','vive_cyuv_plane','vive_cyuv_disjoint','vive_cyuv_row']
            for symbol in symbols:
                if symbol not in sizes:
                    report.append(dict(codec=codec,arm=arm,symbol=symbol,linked=False))
                    continue
                trace = work/(codec+'-'+arm+'-'+symbol+'.cg')
                run = subprocess.run(['valgrind','--tool=callgrind','--cache-sim=no','--branch-sim=yes',
                    '--collect-atstart=no','--toggle-collect='+symbol,'--callgrind-out-file='+str(trace),*command],
                    stdout=subprocess.PIPE,check=True)
                observed = json.loads(run.stdout)
                frames,packets = (150,150) if codec=='cyuv' else (24,25)
                if (observed['frames'],observed['packets'],observed['invalid'],observed['bytes'],observed['repeat'])!=(frames,packets,packets-frames,golden.stat().st_size,1):
                    raise ValueError(f'{arm} {codec} changed its registered frame or tail history')
                rows = trace.read_text().splitlines()
                events = next(r.split()[1:] for r in rows if r.startswith('events:'))
                totals = next(map(int,r.split()[1:]) for r in rows if r.startswith('totals:'))
                report.append(dict(codec=codec,arm=arm,symbol=symbol,linked=True,symbol_bytes=sizes[symbol],
                                   observed=observed,events=dict(zip(events,totals))))
    (work/'film-profile.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':
    main()
