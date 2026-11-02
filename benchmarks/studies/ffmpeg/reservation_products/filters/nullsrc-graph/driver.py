"""Count 32 unpainted graph pulls and check the retained caller marks and references."""
import json
from pathlib import Path

from reservation_products.filters.common import ORIGINS, requested
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build


def observation(path):
    return json.loads(path.read_text())


def jobs(study,products,work):
    result = []
    for origin in ORIGINS:
        for w,h in ((64,48),(1920,1080)):
            for fmt in ('rgb24','yuv420p'):
                name = f'{origin}-{w}x{h}-{fmt}'
                if requested(products,name):
                    cmd = {r:[study.exe(products,origin+'-'+r),w,h,fmt,32] for r in ('stock','selected')}
                    result.append(marked(name,cmd,cmd,observation,32,'post-warmup unpainted graph pulls'))
    return result
