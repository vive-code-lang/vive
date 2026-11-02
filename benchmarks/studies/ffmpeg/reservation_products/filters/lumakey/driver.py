from pathlib import Path
from model import Job
from reservation_products.filters import common
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build


def clock(path):
    elapsed, count = map(int,path.read_text().split())
    assert count==12
    return {'operation_ns':elapsed,'registered_pulls':count}


def jobs(study,products,work):
    result = []
    for origin in common.ORIGINS:
        for fmt in ('yuva444p','yuva444p16le'):
            for stage,soft in [('hard','0'),('soft','.25')]:
                for held in (0,1):
                    for label in ('Ir','graph'):
                        key = f'{origin}-{fmt}-{stage}-held{held}-{label}'
                        if not common.requested(products,key):
                            continue
                        w,h = (160,91) if label=='Ir' else (640,360)
                        proof = {role:[study.exe(products,origin+'-'+role),fmt,w,h,soft,held,'native']
                                 for role in ('stock','native','selected')}
                        if label=='Ir':
                            result.append(marked(key,proof,proof,Path.read_bytes,2,'registered frame callbacks','function=filter_frame'))
                        else:
                            timed = {role:[*cmd,14] for role,cmd in proof.items()}
                            result.append(Job(key,timed,Path.read_bytes,14,'registered frame pulls',inner_timer=clock,
                                              qualification=proof,operation_units=12))
    return result
