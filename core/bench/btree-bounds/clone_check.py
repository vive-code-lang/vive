"""Fork forward, reverse and bounded map cursors and advance them independently."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

from check import CORE, HERE, MASK, keys
from range_check import fold


def check(tmp,sanitize):
    native=CORE/'.lake/build/bin/nativeC'
    src=HERE/'bounds.vive'
    (tmp/'unit.c').write_bytes(sp.check_output([native,'export',src,'direction_clone','vive_range']))
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if sanitize else []
    sp.run([os.getenv('CC','cc'),'-O2','-std=c11',*flags,'-I',tmp,'-I',CORE/'runtime',
            HERE/'range_host.c','-o',tmp/'cursor'],check=True)
    sp.run([os.getenv('RUSTC','rustc'),'--edition=2024','-O',HERE/'range_oracle.rs','-o',tmp/'stock'],check=True)
    cases=[(n,mode,prune,b,b,flags,reverse,prefix,0)
           for n in (0,1,5,17,65,257) for mode,prune,b,(flags,reverse),prefix in product(
               (0,1),(0,1),sorted({0,n//2,3*n,MASK}),((0,0),(0,1),(1,0),(5,0),(2,1),(10,1)),(0,1,4,33,300))]
    inputs=''.join(' '.join(map(str,c))+'\n' for c in cases)
    observed=sp.check_output([tmp/'cursor'],input=''.join(' '.join(map(str,(*c,-1)))+'\n' for c in cases),text=True).splitlines()
    rust=sp.check_output([tmp/'stock','clone'],input=inputs,text=True).splitlines()
    refs=0
    for i,(c,out,stock) in enumerate(zip(cases,observed,rust,strict=True)):
        n,_,prune,b,_,flags,reverse,prefix,_=c
        seq=keys(n,prune)
        if flags&1:seq=[k for k in seq if (k>b if flags&4 else k>=b)]
        if flags&2:seq=[k for k in seq if (k<b if flags&8 else k<=b)]
        if reverse:seq=seq[::-1]
        h=7
        for key in seq[prefix:]:h=fold(h,key,False)
        assert out==f'1 {h}' and stock==f'ok {h}',(c,out,stock,h)
        if i%547==0:
            ref=json.loads(sp.check_output([native,'reference',src,'direction_clone',*map(str,c),'--fuel','8000000']))
            assert ref==dict(status='ok',result=h);refs+=1
    print(f'{len(cases)} independent map cursor histories, {refs} Reference')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    with tempfile.TemporaryDirectory() as d:check(Path(d),p.parse_args().sanitize)
