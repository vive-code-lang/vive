from pathlib import Path
from reservation_products.filters import common
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build


def jobs(study,products,work):
    result = []
    choices = (('gray','default'),('gray16le','default'),('rgb24','default'),('rgb24','r'),
               ('rgba64le','a'),('gbrp10le','g'),('yuv420p','default'))
    for origin in common.ORIGINS:
        for w,h in ((31,17),(320,180)):
            for fmt,components in choices:
                for held in (0,1):
                    name = f'{origin}-{w}x{h}-{fmt}-{components}-held{held}'
                    if not common.requested(products,name):
                        continue
                    calls = {role:[study.exe(products,origin+'-'+role),fmt,w,h,components,held]
                             for role in ('stock','native','ownership','selected')}
                    result.append(marked(name,calls,calls,Path.read_bytes,2,'registered frame callbacks','function=filter_frame'))
    return result
