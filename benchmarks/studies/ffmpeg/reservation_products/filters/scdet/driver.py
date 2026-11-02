from pathlib import Path
from reservation_products.filters import common
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build


def jobs(study, products, work):
    rows = []
    for origin in common.ORIGINS:
        for w, h in ((64,32), (320,180)):
            for fmt in ('gray','yuv420p','yuv420p10le'):
                for held in (0,1):
                    for passed in (0,1):
                        name = f'{origin}-{w}x{h}-{fmt}-held{held}-pass{passed}'
                        if not common.requested(products, name):
                            continue
                        args = [w,h,fmt,held,passed]
                        roles = study.manifest['registered']['actors']
                        count = {r:[study.exe(products, origin+'-'+r),*args] for r in roles}
                        proof = {r:[study.exe(products, origin+'-'+r+'-proof'),*args] for r in roles}
                        rows.append(marked(name,count,proof,Path.read_bytes,12,'registered sink pulls','toggles'))
    return rows
