"""Compare both String::split_off results, capacities and physical failure paths."""
from pathlib import Path
import json
import os
import sys
from check import HERE,MAX,run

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

def wire(rows):
    return ''.join(' '.join(map(str,row[:4]))+' '+(row[4].hex() or '-')+'\n' for row in rows)

def qualify(issuer,out):
    out.mkdir()
    bins=issuer/'.lake/build/bin';src=HERE/'split.vive'
    version=run([os.environ['RUSTC'],'--version']).stdout.strip()
    assert version.startswith('rustc 1.88.0 ')
    check=run([bins/'vive','check',src]).stdout.strip()
    run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'split.rs','-o',out/'stock'])
    normal=histories()
    first=run([out/'stock'],wire(normal)).stdout.splitlines()
    denied=[]
    for i,(row,line) in enumerate(zip(normal,first,strict=True)):
        if i%11==0 or (row[2] in (0,len(row[4])) and i%3==0):
            denied.extend((*row[:3],attempt,row[4]) for attempt in range(int(line.split()[1])))
    rows=normal+denied;tape=wire(rows);(out/'cases.txt').write_text(tape)
    gold=run([out/'stock'],tape).stdout
    (out/'rust.txt').write_text(gold)
    for label,flags,observe in [('release',['-O3'],False),('observed',['-O3'],True),
                               ('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'],True)]:
        dst=out/label;dst.mkdir();target=src;extra=[]
        if observe:
            target=dst/'split.vive'
            source=src.read_text().replace('../../std/utf8_view.vive',os.path.relpath(HERE/'../../std/utf8_view.vive',dst))
            hook='private proc split_checkpoint in val phase:word val tail:word ok = err =\n  return ok\nend'
            target.write_text(source.replace(hook,'private foreign trusted nounwind proc split_checkpoint c split_checkpoint in phase:word tail:word ok = err ='))
            extra=['--trust-foreign-module',target]
        (dst/'unit.c').write_text(run([bins/'nativeC','export',target,'string_history','vive_text_history',*extra]).stdout)
        exe=dst/'run'
        run([os.environ['CC'],*flags,'-std=c11','-I',issuer/'runtime','-I',dst,HERE/'split_observer.c','-o',exe])
        result=run([exe],tape).stdout;(dst/'frames.txt').write_text(result)
        for i,(want,got) in enumerate(zip(gold.splitlines(),result.splitlines(),strict=True)):
            assert want==got,(label,i,rows[i],want[:180],got[:180])
    accepted=rejected=distinct=ref_count=0
    with (out/'reference.tsv').open('w') as f:
        for i,(row,line) in enumerate(zip(rows,gold.splitlines(),strict=True)):
            cols=line.split();ok,attempts=map(int,cols[:2])
            frame=bytes.fromhex(cols[2]) if ok else b''
            if ok:
                accepted+=int(frame[0]==0);rejected+=int(frame[0]!=0)
                distinct+=int(int.from_bytes(frame[16:24],'little')>0)
            if i%189==0 or (i>=len(normal) and i%103==0):
                print(*row[:4],ok,attempts,len(row[4]),*row[4],*frame,file=f);ref_count+=1
    ref=run(['lean','--run',HERE.parent/'utf8-owned-bytes/Reference.lean',src,out/'reference.tsv']).stdout.strip()
    assert ref==f'{ref_count} complete owned text frames'
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).stdout.strip(),
           checked=check,rust=version,ordinary=len(normal),physical_denials=len(denied),accepted=accepted,
           rejected=rejected,setup_refusals=len(rows)-accepted-rejected,nonempty_independent_suffixes=distinct,reference=ref)
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)

if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
