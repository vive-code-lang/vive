"""Count process_frame and compare all three-input mask output samples."""
from pathlib import Path
from reservation_products.filters import common
from reservation_products.filters.marked_jobs import marked


def jobs(study,products,work):
    result = []
    weighted = study.manifest['id']=='weighted-mask'
    roles = study.manifest['registered']['actors']
    for origin in common.ORIGINS:
        for w,h in [(31,17),(320,180)]:
            for fmt in ('gray','gray16le','grayf32le'):
                for held,neg in [(1,5),(0,0)]:
                    fx = 'maskedmerge' if weighted else 'maskedmin' if held else 'maskedmax'
                    name = f'{origin}-{fmt}-{w}x{h}'+('' if weighted else '-'+fx)+f'-held{held}'
                    if not common.requested(products,name):
                        continue
                    files = {role:work/(name+'-'+role+'.pixels') for role in roles}
                    head = {role:[study.exe(products,origin+'-'+role),fx,fmt,neg,0,held,0,0,w,h] for role in roles}
                    proof = {role:[*head[role],files[role]] for role in roles}
                    calls = {role:[*head[role],'/dev/null'] for role in roles}
                    result.append(marked(name,calls,proof,Path.read_bytes,w*h,'three-input pixels',
                                         'function=process_frame',output_files=files))
    return result
