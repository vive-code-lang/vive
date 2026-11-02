from pathlib import Path
import shutil
import sys

from model import Job
from reservation_products.filters import common
from reservation_products.filters.marked_jobs import counters, marked
from reservation_products.filters import registered
from reservation_products.filters.build import command


def build(study,args):
    registered.build(study,args)
    command([args.cc,study.directory/'cpu.c','-O2','-o',study.output(args.cache)/'cpu-flags'])


def jobs(study,products,work):
    result = []
    for origin in common.ORIGINS:
        for w,h in ((31,17),(320,180)):
            for fmt in ('gray','gray16le'):
                for held,neg in [(0,0),(1,5)]:
                    for dispatch in ('native','scalar'):
                        key = f'{origin}-{fmt}-{w}x{h}-negative{neg}-held{held}-{dispatch}'
                        if not common.requested(products,key):
                            continue
                        roles = study.manifest['registered']['actors']
                        if dispatch == 'scalar' and fmt == 'gray16le':
                            roles = [r for r in roles if r != 'stock']
                        calls = {r:[study.exe(products,origin+'-'+r),fmt,w,h,neg,held,dispatch] for r in roles}
                        result.append(marked(key,calls,calls,Path.read_bytes,w*h,'four-input pixels','function=process_frame'))
                    legacy = f'{origin}-{fmt}-{w}x{h}-negative{neg}-held{held}-upstream-scalar'
                    if fmt == 'gray16le' and common.requested(products,legacy):
                        calls = {'stock':[study.exe(products,origin+'-stock'),fmt,w,h,neg,held,'legacy-scalar']}
                        result.append(marked(legacy,calls,calls,Path.read_bytes,w*h,'upstream wrong-output pixels','function=process_frame'))
        name = origin+'-nehalem-outputs'
        if common.requested(products,name):
            qemu = products.inputs.get('threshold-qemu') or shutil.which('qemu-x86_64') or shutil.which('qemu-x86_64-static')
            if not qemu:
                raise FileNotFoundError('the Nehalem output control needs qemu-x86_64 or --input threshold-qemu=PATH')
            roles = ('adaptive','grouped')
            tail = {role:[qemu,study.exe(products,'cpu-flags'),study.exe(products,origin+'-'+role)] for role in roles}
            proof = {role:[sys.executable,study.directory/'noavx.py','proof',*args] for role,args in tail.items()}
            counts = {role:[sys.executable,study.directory/'noavx.py','counts',*args] for role,args in tail.items()}
            result.append(Job(name,counts,Path.read_bytes,8,'complete guest threshold frames',qualification=proof,inner_timer=counters))
    return result
