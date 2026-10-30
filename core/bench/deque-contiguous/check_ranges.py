"""Exercise general occupied-range rotation, including every refusal before a move."""
import json
import os
from itertools import product
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent/'linked-extract'
sys.path.insert(0, str(SHARED))
from replay import run, tape, unpack


def check(issuer, out):
    out.mkdir()
    src = HERE/'occupied.vive'
    bins = issuer/'.lake/build/bin'
    run([bins/'vive','check',src])
    (out/'unit.c').write_text(run([bins/'nativeC','export',src,'occupied_case','vive_occupied_case']))
    clients = []
    for name, flags in [('release',['-O3']), ('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe = out/name
        run([os.environ['CC'],*flags,'-std=c11','-DVIVE_OWNER_TRACE_CAPACITY=128','-Dvive_extract_case=vive_occupied_case',
             '-I',issuer/'runtime','-I',out,SHARED/'native.c','-o',exe])
        clients.append(exe)
    stats = dict(accepted=0, refused=0, original_owners=0)
    refs = []
    with (out/'ranges.tsv').open('w') as log:
        for cap in (0,1,3,5,8):
            masks = range(1<<cap) if cap <= 5 else (0, 1, 0x55, 0xef, 0xff)
            indices = list(range(cap+2)) + [(1<<64)-1]
            for mask in masks:
                cases = [(cap,mask,*indices3) for indices3 in product(indices,repeat=3)]
                wire = tape([(*c,-1) for c in cases])
                normal, fatal = [run([client],wire).splitlines() for client in clients]
                assert normal == fatal
                before = [i+1 if mask & (1<<i) else 0 for i in range(cap)]
                original_ids = None
                for j,(case,line) in enumerate(zip(cases,normal,strict=True)):
                    _,_,lo,mid,hi = case
                    frame,drops = unpack(line)
                    ok = lo<=mid<=hi<=cap and all(before[lo:hi])
                    after = before[:lo]+before[mid:hi]+before[lo:mid]+before[hi:] if ok else before
                    words = [int(ok), mask.bit_count(), *after]
                    assert frame[1:] == [1,*words], (case,frame,words)
                    now = {tag:attempt for attempt,tag in drops}
                    if original_ids is None: original_ids=now
                    assert original_ids==now and [v for _,v in drops]==[v for v in after if v]
                    stats['accepted' if ok else 'refused'] += 1
                    stats['original_owners'] += len(drops)
                    if j%149==0 and cap<=5:
                        refs.append((*case,999,1,len(words),*words))
                    print(*case, *frame, drops,file=log)
    ref=out/'reference.tsv'
    ref.write_text(tape(refs))
    reply=run(['lean','--run',SHARED/'Reference.lean',src,ref,'occupied_case'])
    stats['reference']=int(reply.split()[0])
    for tool, args in [('vive',['check',HERE/'borrowed.vive']), ('nativeC',['export',HERE/'borrowed.vive','wrong','held'])]:
        p=subprocess.run([bins/tool,*args],text=True,capture_output=True)
        assert p.returncode==1 and 'live read span or reference' in p.stderr,(tool,p.stderr)
        (out/(tool+'-borrowed.stderr')).write_text(p.stderr)
    stats['source']=run(['git','-C',HERE,'rev-parse','HEAD']).strip()
    stats['issuer']=run(['git','-C',issuer,'rev-parse','HEAD']).strip()
    (out/'qualification.json').write_text(json.dumps(stats,indent=2)+'\n')
    print(stats,flush=True)


if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
