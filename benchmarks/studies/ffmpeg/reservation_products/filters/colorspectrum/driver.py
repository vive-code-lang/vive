"""Count the actual first draw or cached clone and compare both complete frame payloads."""
from pathlib import Path

from reservation_products.filters.common import ORIGINS, requested
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build


def jobs(study,products,work):
    result = []
    for origin in ORIGINS:
        for size in ('320x240','1920x1080'):
            for phase in ('draw','clone'):
                name = f'{origin}-{size}-{phase}'
                if requested(products,name):
                    args = [f'size={size}:rate=5:duration=0.4:sar=7/5:type=all',phase]
                    roles = ('stock','scalar','grouped','words')
                    outputs = {role:work/(name+'-'+role+'.gbrpf32') for role in roles}
                    proof = {r:[study.exe(products,origin+'-'+r),*args,outputs[r]] for r in roles}
                    commands = {r:[study.exe(products,origin+'-'+r),*args,'/dev/null'] for r in roles}
                    result.append(marked(name,commands,proof,Path.read_bytes,1,'registered buffer request',
                                         output_files=outputs))
    return result
