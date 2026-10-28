"""Read Callgrind instruction totals and named inclusive callee edges from a single process."""
import re

def read(profile, callees=()):
    lines=profile.read_text().splitlines()
    assert 'events: Ir' in lines
    total=int(next(l.split()[1] for l in lines if l.startswith('totals: ')))
    pid=int(next(l.split()[1] for l in lines if l.startswith('pid: ')))
    labels={}
    for l in lines:
        m=re.match(r'^c?fn=\((\d+)\) (.+)',l)
        if m:labels[m[1]]=m[2]
    selected={n:[0,0] for n in callees};callee=''
    for i,l in enumerate(lines):
        if l.startswith('cfn='):
            m=re.match(r'^cfn=\((\d+)\)',l);callee=labels[m[1]] if m else l[4:]
        elif l.startswith('calls=') and callee in selected:
            selected[callee][0]+=int(l[6:].split()[0])
            selected[callee][1]+=int(lines[i+1].split()[-1])
    assert all(count==1 for count,ir in selected.values()) and sum(v[1] for v in selected.values())<=total
    return pid,total,{name:v[1] for name,v in selected.items()}
