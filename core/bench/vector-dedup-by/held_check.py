"""Carry a non-disposable duplicate across another decision and release of the original vector."""
from itertools import product
from pathlib import Path
import json,os,subprocess as sp,sys
here=Path(__file__).resolve().parent;core=here.parents[1]
out,issuer=map(Path,sys.argv[1:]);out.mkdir();bins=issuer/'.lake/build/bin';src=here/'held.vive'
(out/'checked.stdout').write_bytes(sp.check_output([bins/'vive','check',src]))
(out/'unit.c').write_bytes(sp.check_output([bins/'nativeC','export',src,'held_trace','vive_shift']))
sp.run([os.environ.get('CC','clang-18'),'-O2','-std=c11','-fsanitize=address,undefined','-fno-sanitize-recover=all',
        '-I',core/'runtime','-I',out,here.parent/'vector-shifts/audit.c','-o',out/'native'],check=True)
cases=list(product((0,2**64-1),(0,17),(0,19),range(3),(-1,0,1,2,3,4)))
tape=''.join(' '.join(map(str,c))+'\n' for c in cases);(out/'cases.tsv').write_text(tape)
raw=sp.check_output([out/'native'],input=tape,text=True);(out/'native.tsv').write_text(raw);refs=[]
for (a,b,c,mode,deny),row in zip(cases,raw.splitlines(),strict=True):
    ok=deny not in range(4)
    if ok:
        order=[c,1,a,b] if mode==1 else [2,c,a,b]
        value=7
        for x in order: value=(value*33+x)%(2**64)
        drops=[(3,c),(1,a),(2,b)]
    else:
        value=0
        drops=[(1,a),(2,b),(3,c)][:max(0,deny-1)][::-1]
    assert row.split()==[str(int(ok)),str(value),str(4 if ok else deny+1),
                          *[f'{i},16,{tag}' for i,tag in drops]],(a,b,c,mode,deny,row,drops)
    flags=[] if deny<0 else ['--deny-allocation',str(deny)]
    ans=json.loads(sp.check_output([bins/'nativeC','reference',src,'held_trace',*map(str,(a,b,c,mode)),*flags]))
    assert ans==dict(status='ok' if ok else 'err',result=value if ok else None)
    refs.append(dict(case=[a,b,c,mode,deny],result=ans))
(out/'reference.json').write_text(json.dumps(refs)+'\n')
print(len(cases),'mandatory duplicate histories and Reference outcomes')
