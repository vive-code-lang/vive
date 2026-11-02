"""The original six black-frame graph geometries, with separate full-frame proof."""
from pathlib import Path

from model import Job
from reservation_products.filters.common import ORIGINS, graph_clock, requested
from reservation_products.filters.registered import build

SHAPES = [(7,3,0,32,900),(319,181,0,32,50),(640,360,98,32,14),
          (1024,576,0,192,8),(1920,1080,98,32,4),(1920,1080,0,192,4)]


def jobs(study, products, work):
    result = []
    for origin in ORIGINS:
        for w,h,amount,threshold,loops in SHAPES:
            name = f'{origin}-{w}x{h}-{amount}-{threshold}'
            if requested(products, name):
                args = [w,h,amount,threshold]
                cmd = {r:[study.exe(products,origin+'-'+r),*args,loops] for r in ('stock','native','selected')}
                proof = {r:[study.exe(products,origin+'-'+r+'-proof'),*args,1] for r in cmd}
                result.append(Job(name,cmd,Path.read_bytes,5*loops,'registered frame pulls',
                                  qualification=proof,inner_timer=graph_clock,operation_units=loops))
    return result
