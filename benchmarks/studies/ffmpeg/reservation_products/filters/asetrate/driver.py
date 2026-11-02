from pathlib import Path
import sys
from reservation_products.filters import common
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build

CASES = {'exact':(48000,96000,1,48000,12345,0,1,0), 'scaled':(48000,96000,1,1000,12345,0,1,0),
         'missing':(48000,96000,1,1000,-(1<<63),0,1,0), 'reset':(48000,96000,1,1000,12345,1,1,0),
         'transfer':(44100,20000,3,90000,-240,0,1,1)}


def jobs(study,products,work):
    result = []
    for origin in common.ORIGINS:
        for label,args in CASES.items():
            name = origin+'-'+label
            if common.requested(products,name):
                calls = {r:[study.exe(products,origin+'-'+r),*args] for r in ('stock','native','selected')}
                proofs = {r:[sys.executable,study.directory/'witness.py',label,r,work/(name+'-'+r+'.wire'),*c] for r,c in calls.items()}
                result.append(marked(name,calls,proofs,Path.read_bytes,1,'registered audio frame callback','function=filter_frame'))
    return result
