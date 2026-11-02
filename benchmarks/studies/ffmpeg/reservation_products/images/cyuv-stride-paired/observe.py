"""Preserve the original interleaved blocks, including both same-function pointer controls."""
from pathlib import Path
from statistics import median
import json
import subprocess
import sys

command = sys.argv[1:]
reps,blocks = int(command[5]),int(command[6])
expected = Path(command[8]).stat().st_size
arms = ('parent','parent-B','ship','ship-B','cpp','native-c')
rows = []
for line in subprocess.check_output(command,text=True).splitlines():
    block,arm,ns,count,verified,size = map(int,line.split())
    if count!=reps or verified!=3 or size!=expected:
        raise ValueError('a registered policy block changed the frame history')
    rows.append(dict(block=block,arm=arms[arm],ns=ns,frames=count,verified_frames=verified))
by_block = [{r['arm']:r['ns'] for r in rows if r['block']==i} for i in range(blocks)]
if len(rows)!=blocks*len(arms) or any(set(r)!=set(arms) for r in by_block):
    raise ValueError('one or more paired policy observations are missing')
ratios = {a+'/'+b:median(r[a]/r[b] for r in by_block) for a,b in (('ship','parent'),('ship-B','parent-B'),
          ('parent-B','parent'),('ship-B','ship'),('ship','cpp'),('ship','native-c'))}
pooled = median((r['ship']+r['ship-B'])/(r['parent']+r['parent-B']) for r in by_block)
print(json.dumps(dict(blocks=blocks,policies=len(arms),operation_ns=sum(r['ns'] for r in rows),
                      pixel_bytes=expected,pooled_ship_parent=pooled,ratios=ratios,policy_samples=rows)))
