from pathlib import Path
import sys
from model import Job
from reservation_products.filters import common
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build


def jobs(study,products,work):
    result = []
    for origin in common.ORIGINS:
        for fmt in ('s16p','dblp'):
            for n,delay in ((64,7),(64,128),(2048,7),(2048,4096)):
                for metric in ('Ir','graph'):
                    name = f'{origin}-{fmt}-{n}-{delay}-{metric}'
                    if not common.requested(products,name):
                        continue
                    roles = ('stock','native','selected')
                    calls = {r:[study.exe(products,origin+'-'+r),fmt,delay,-1,0,0,0,1,work/(name+'-'+r),n] for r in roles}
                    proof = {r:[sys.executable,study.directory/'witness.py',*cmd] for r,cmd in calls.items()}
                    if metric=='Ir':
                        result.append(marked(name,calls,proof,Path.read_bytes,8,'registered audio input frames','function=filter_frame'))
                    else:
                        timed = {r:[study.exe(products,origin+'-'+r+'-elapsed'),fmt,n,delay] for r in roles}
                        result.append(Job(name,timed,Path.read_bytes,11*64,'registered stereo pulls',inner_timer=common.graph_clock,
                                          qualification=proof,operation_units=64))
    return result
