"""Follow both mandatory values through removal, refill, settlement and allocator refusal."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
core = here.parents[1]
bin_dir = core/'.lake/build/bin'
out = Path(sys.argv[1])
out.mkdir()
source = here/'held.vive'
(out/'checked.stdout').write_bytes(sp.check_output([bin_dir/'vive','check',source]))
(out/'unit.c').write_bytes(sp.check_output([bin_dir/'nativeC','export',source,'held_trace','vive_shift']))
sp.run([os.environ['CC'],'-O2','-std=c11','-fsanitize=address,undefined','-fno-sanitize-recover=all',
        '-I',core/'runtime','-I',out,here.parent/'vector-shifts/audit.c','-o',out/'held'],check=True)
cases = [(a,b,0,0,d) for a,b in product((0,1,2**64-1),repeat=2) for d in (-1,0,1,2,3)]
tape = ''.join(' '.join(map(str,c))+'\n' for c in cases)
(out/'cases.tsv').write_text(tape)
rows = sp.check_output([out/'held'],input=tape,text=True)
(out/'native.tsv').write_text(rows)
refs = []
for (a,b,_,_,deny),row in zip(cases,rows.splitlines(),strict=True):
    ok = deny not in range(3)
    value = ((7*33+b)*33+a) % 2**64
    drops = [(2,b),(1,a)] if ok else [(1,a)] if deny==2 else []
    expected = [str(int(ok)),str(value if ok else 0),str(3 if ok else deny+1),*[f'{i},16,{tag}' for i,tag in drops]]
    assert row.split()==expected,(a,b,deny,row,expected)
    flags = [] if deny<0 else ['--deny-allocation',str(deny)]
    reference=json.loads(sp.check_output([bin_dir/'nativeC','reference',source,'held_trace',str(a),str(b),'0','0',*flags]))
    assert reference==dict(status='ok' if ok else 'err',result=value if ok else None),(a,b,deny,reference)
    refs.append(dict(first=a,second=b,deny=deny,result=reference))
(out/'reference.json').write_text(json.dumps(refs)+'\n')
print(len(cases),'mandatory removed-outlives-refill histories and Reference outcomes')
