"""Run complete typed string histories against Rust, native code and Reference."""
import os
from check import HERE,run

def wire(rows):
    return ''.join(' '.join(map(str,row[:4]))+' '+(row[4].hex() or '-')+'\n' for row in rows)

def compare(issuer,out,subject,normal,observer=None,source_name=None):
    out.mkdir()
    bins=issuer/'.lake/build/bin';src=HERE/((source_name or subject)+'.vive')
    version=run([os.environ['RUSTC'],'--version']).stdout.strip()
    assert version.startswith('rustc 1.88.0 ')
    check=run([bins/'vive','check',src]).stdout.strip()
    run([os.environ['RUSTC'],'--edition=2021','-O',HERE/(subject+'.rs'),'-o',out/'stock'])
    first=run([out/'stock'],wire(normal)).stdout.splitlines()
    denied=[]
    for i,(row,line) in enumerate(zip(normal,first,strict=True)):
        if i%11==0 or (row[2] in (0,len(row[4])) and i%3==0):
            denied.extend((*row[:3],attempt,row[4]) for attempt in range(int(line.split()[1])))
    rows=normal+denied;tape=wire(rows);(out/'cases.txt').write_text(tape)
    gold=run([out/'stock'],tape).stdout
    (out/'rust.txt').write_text(gold)
    arms=[('release',['-O3'],False)]
    if observer:
        arms.append(('observed',['-O3'],True))
    arms.append(('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'],observer is not None))
    native=HERE.parent/'utf8-owned-bytes/native.c' if observer is None else observer[2]
    for label,flags,observe in arms:
        dst=out/label;dst.mkdir();target=src;extra=[]
        if observe:
            target=dst/src.name
            source=src.read_text().replace('../../std/utf8_view.vive',os.path.relpath(HERE/'../../std/utf8_view.vive',dst))
            target.write_text(source.replace(observer[0],observer[1]))
            extra=['--trust-foreign-module',target]
        (dst/'unit.c').write_text(run([bins/'nativeC','export',target,'string_history','vive_text_history',*extra]).stdout)
        exe=dst/'run'
        run([os.environ['CC'],*flags,'-std=c11','-I',issuer/'runtime','-I',dst,native,'-o',exe])
        result=run([exe],tape).stdout;(dst/'frames.txt').write_text(result)
        for i,(want,got) in enumerate(zip(gold.splitlines(),result.splitlines(),strict=True)):
            assert want==got,(label,i,rows[i],want[:180],got[:180])
    emitted=[];ref_count=0
    with (out/'reference.tsv').open('w') as f:
        for i,(row,line) in enumerate(zip(rows,gold.splitlines(),strict=True)):
            cols=line.split();ok,attempts=map(int,cols[:2])
            frame=bytes.fromhex(cols[2]) if ok else b''
            if ok:emitted.append(frame)
            if i%189==0 or (i>=len(normal) and i%103==0):
                print(*row[:4],ok,attempts,len(row[4]),*row[4],*frame,file=f);ref_count+=1
    ref=run(['lean','--run',HERE.parent/'utf8-owned-bytes/Reference.lean',src,out/'reference.tsv']).stdout.strip()
    assert ref==f'{ref_count} complete owned text frames'
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).stdout.strip(),
           checked=check,rust=version,ordinary=len(normal),physical_denials=len(denied),
           setup_refusals=len(rows)-len(emitted),reference=ref)
    return q,emitted
