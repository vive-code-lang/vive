"""Compare both String::split_off results, capacities and physical failure paths."""
from pathlib import Path
import json
import sys
from check import HERE,MAX
from text_history import compare

def histories():
    text={b'',b'\x80',b'\xe2\x82',b'\xf0\x90\x80'}
    for size in (1,2,7,8,9,15,16,17,31,32,33,64,65,129):
        for tail in ('','é','中','🙂','é中🙂','\0'):
            text.add(b'A'*size+tail.encode())
    for start in range(8):
        for repeat in (1,2,9):
            text.add(b'x'*start+('aé中🙂\0'*repeat).encode())
    rows=[]
    for src in sorted(text):
        for cut in [*range(len(src)+2),MAX]:
            for extra in (0,3,17):
                rows.append((extra,0,cut,MAX,src))
    return rows

def qualify(issuer,out):
    hook='private proc split_checkpoint in val phase:word val tail:word ok = err =\n  return ok\nend'
    foreign='private foreign trusted nounwind proc split_checkpoint c split_checkpoint in phase:word tail:word ok = err ='
    q,frames=compare(issuer,out,'split',histories(),(hook,foreign,HERE/'split_observer.c'))
    q.update(accepted=sum(f[0]==0 for f in frames),rejected=sum(f[0]!=0 for f in frames),
             nonempty_independent_suffixes=sum(int.from_bytes(f[16:24],'little')>0 for f in frames))
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)

if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
