"""Instrument separate native binaries to observe capacities, refill volume and owner release order."""
import argparse
import csv
import os
from pathlib import Path
import re
import subprocess

from measure import HERE, CORE, digest

def expected(n,mode,arm):
    first=back=0
    fcap=bcap=min(n,16)
    moves=refills=0
    if arm=="ring":
        fcap=1<<(fcap-1).bit_length() if fcap else 0
        bcap=0
    def pop():
        nonlocal first,back,fcap,refills,moves
        if arm=="ring":
            first-=1
        else:
            if not first:
                refills+=1; moves+=back
                fcap=max(fcap,back)
                first,back=back,0
            first-=1
    for i in range(n):
        if arm=="ring":
            if first==fcap: fcap=max(1,fcap*2)
            first+=1
        else:
            if back==bcap: bcap=max(1,bcap*2)
            back+=1
        pushed=i+1
        count=(256 if mode==1 and pushed%256==0 else
               1 if mode==2 and pushed>1024 else
               n//4 if mode==3 and pushed==n//2 else 0)
        for _ in range(count): pop()
    if mode!=3:
        while first+back: pop()
    return fcap,bcap,first+back,refills,moves

def instrument(source,arm):
    # At both exits of the workload the same complete queue is handed to
    # q_close. Modes 0–2 already popped all items; mode 3 retains the tail.
    capture=('front_cap=s3.f0.cap; back_cap=s3.f1.cap; live_count=s3.f0.len+s3.f1.len; '
             if arm=="vive" else 'front_cap=s3.f0.cap; back_cap=0; live_count=s3.f0.len; ')
    text,count=re.subn(r'(L\d+: )(if \(vv_rt_p_\d+\(&s3\)\) goto L\d+; goto L\d+;)',
                       r'\g<1>'+capture+r'\g<2>',source)
    assert count==2
    if arm=="vive":
        old='if (vv_buffer_reserve(&s3, s5, sizeof('
        assert text.count(old)==1
        text=text.replace(old,'++refills; relocated+=s5; '+old)
    return text

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('products',type=Path,help='checked build output of measure.py')
    p.add_argument('audit',type=Path)
    args=p.parse_args()
    args.audit.mkdir(parents=True)
    with (args.audit/'capacities.tsv').open('x') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(('case','n','mode','arm','front_or_ring_capacity','back_capacity','live_at_close','refills','relocated','owners_released'))
        for kind in ('fifo_words','fifo_owners'):
            for arm in ('vive','ring'):
                build=args.products/kind; source=build/(kind+'.c' if arm=='vive' else 'ring.c')
                path=args.audit/(kind+'-'+arm+'.c')
                mainfn=f'''
int main(int argc, char **argv) {{
    uint64_t h=0,n=strtoull(argv[1],0,10),m=strtoull(argv[2],0,10);
    if (!vive_{kind}(n,m,&h)) return 1;
    printf("%" PRIu64 " %zu %zu %zu %zu %zu %zu\\n", h, front_cap, back_cap, live_count, refills, relocated, released);
}}
'''
                path.write_text('#include "capacity_trace.h"\n'+instrument(source.read_text(),arm)+mainfn)
                exe=path.with_suffix('')
                subprocess.run([os.environ.get('CC','clang'),'-O2','-I',CORE/'runtime','-I',HERE,path,'-o',exe],check=True)
                for n in (0,1,15,16,17,255,256,1024,4096,65536):
                    for mode in range(4):
                        actual=list(map(int,subprocess.check_output([exe,str(n),str(mode)],text=True).split()))
                        owners=n if kind=='fifo_owners' else 0
                        assert actual==[digest(kind,n,mode),*expected(n,mode,arm),owners],(kind,n,mode,arm,actual,expected(n,mode,arm))
                        w.writerow((kind,n,mode,arm,*actual[1:]))
    print("160 native capacity/refill/release traces matched")
if __name__=='__main__': main()
