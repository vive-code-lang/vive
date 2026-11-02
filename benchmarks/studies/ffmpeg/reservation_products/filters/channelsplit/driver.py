from pathlib import Path
from model import Job
from reservation_products.filters import common
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build

TEN = 'FL+FR+FC+LFE+BL+BR+FLC+FRC+BC+SL'


def jobs(study,products,work):
    result = []
    for origin in common.ORIGINS:
        for n in (64,2048):
            for layout,select,held in [('stereo','all',0),(TEN,'all',0),(TEN,'FLC+SL',0),(TEN,'FLC+SL',1)]:
                short = 'stereo' if layout=='stereo' else 'ten'
                for mode in ('Ir','graph'):
                    key = f'{origin}-{n}-{short}-{select}-held{held}-{mode}'
                    if not common.requested(products,key):
                        continue
                    roles = ('stock','native','selected')
                    proof = {r:[study.exe(products,origin+'-'+r+'-proof'),n,layout,select,held,1] for r in roles}
                    if mode=='Ir':
                        calls = {r:[study.exe(products,origin+'-'+r),n,layout,select,held,1] for r in roles}
                        result.append(marked(key,calls,proof,Path.read_bytes,8,'registered input-frame pulls','toggles'))
                    else:
                        calls = {r:[study.exe(products,origin+'-'+r+'-elapsed'),n,layout,select,held,0] for r in roles}
                        result.append(Job(key,calls,Path.read_bytes,11*64,'registered input-frame pulls',inner_timer=common.graph_clock,
                                          qualification=proof,operation_units=64))
    return result
