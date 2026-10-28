"""Settle a mandatory popped value after restoring and refilling its original vector."""
from itertools import product
from pathlib import Path
import json,os,subprocess as sp,sys
here=Path(__file__).resolve().parent;core=here.parents[1]
out,issuer=map(Path,sys.argv[1:]);out.mkdir();bins=issuer/'.lake/build/bin';src=here/'held.vive'
(out/'checked.stdout').write_bytes(sp.check_output([bins/'vive','check',src]))
(out/'unit.c').write_bytes(sp.check_output([bins/'nativeC','export',src,'held_trace','vive_shift']))
sp.run([os.environ['CC'],'-O2','-std=c11','-fsanitize=address,undefined','-fno-sanitize-recover=all','-I',core/'runtime','-I',out,here.parent/'vector-shifts/audit.c','-o',out/'native'],check=True)
cases=[(a,b,mode,0,deny) for a,b,mode,deny in product((0,1,2**64-1),(0,1,2**64-1),(0,1),(-1,0,1,2,3))]
tape=''.join(' '.join(map(str,c))+'\n' for c in cases);(out/'cases.tsv').write_text(tape)
raw=sp.check_output([out/'native'],input=tape,text=True);(out/'native.tsv').write_text(raw);refs=[]
for (a,b,mode,unused,deny),row in zip(cases,raw.splitlines(),strict=True):
    ok=deny not in range(3);value=((7*33+b)*33+a)%(2**64)
    drops=[(2,b),(1,a)] if ok else [(1,a)] if deny==2 else []
    assert row.split()==[str(int(ok)),str(value if ok else 0),str(3 if ok else deny+1),*[f'{i},16,{tag}' for i,tag in drops]],(a,b,mode,deny,row)
    flags=[] if deny<0 else ['--deny-allocation',str(deny)]
    result=json.loads(sp.check_output([bins/'nativeC','reference',src,'held_trace',str(a),str(b),str(mode),'0',*flags]))
    assert result==dict(status='ok' if ok else 'err',result=value if ok else None)
    refs.append(dict(case=[a,b,mode,0,deny],answer=result))
(out/'reference.json').write_text(json.dumps(refs)+'\n')
print(len(cases),'mandatory tail/restoration/refill histories and Reference outcomes')
