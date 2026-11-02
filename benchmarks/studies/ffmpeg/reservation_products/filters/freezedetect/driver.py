from pathlib import Path
from reservation_products.filters import common
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build


def jobs(study,products,work):
    result = []
    for origin in common.ORIGINS:
        for w,h in ((64,32),(320,180)):
            for fmt in ('gray','gray16le','yuv420p'):
                for held in (0,1):
                    name = f'{origin}-{w}x{h}-{fmt}-held{held}'
                    if not common.requested(products,name):
                        continue
                    roles = ('stock','native','selected')
                    args = [w,h,fmt,held]
                    calls = {role:[study.exe(products,origin+'-'+role),*args] for role in roles}
                    proofs = {role:[study.exe(products,origin+'-'+role+'-proof'),*args] for role in roles}
                    result.append(marked(name,calls,proofs,Path.read_bytes,12,'registered sink pulls','toggles'))
    return result
