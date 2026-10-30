"""Compare nested logical byte windows on initialized word storage with Rust slices."""
from pathlib import Path
import json
import os
import subprocess
import sys

from check import HERE, MAX, run


def cases():
    rows=set()
    for n in (0,8,16,32,64):
        raw=bytes((197*i+73)&255 for i in range(n))
        for logical in sorted({0,n,n+1,max(0,n-1),max(0,n-7)}):
            for first in range(min(n+1,8)):
                for child in range(min(n+1,8)):
                    size=max(0,logical-first)
                    child_size=max(0,size-child)
                    for index in sorted({0,1,7,8,max(0,child_size-8),max(0,child_size-1),child_size,child_size+1}):
                        for width in range(10):
                            rows.add((logical,first,size,child,child_size,index,width,raw))
        for first in (0,1,n,n+1,MAX):
            for size in (0,1,8,n,n+1,MAX):
                rows.add((n,first,size,0,0,0,0,raw))
                rows.add((n,0,n,first,size,0,1,raw))
                rows.add((n,0,n,0,n,first,size,raw))
        rows.add((MAX,0,0,0,0,0,0,raw))
    for raw in (b'\0'*32,b'\xff'*32,bytes(range(32))):
        for logical in range(33):
            for first in range(8):
                for width in (1,7,8,9):
                    rows.add((logical,first,max(0,logical-first),0,max(0,logical-first),0,width,raw))
    return sorted(rows)


def qualify(issuer,out):
    out.mkdir();bins=issuer/'.lake/build/bin';src=HERE/'word_window.vive';rust=os.environ['RUSTC']
    checked=run([bins/'vive','check',src]).stdout.strip()
    run([rust,'--edition=2021','-O',HERE/'word_window.rs','-o',out/'stock'])
    rows=cases()
    tape=''.join(' '.join(map(str,r[:-1]))+' '+(r[-1].hex() or '-')+'\n' for r in rows)
    (out/'cases.txt').write_text(tape)
    gold=run([out/'stock'],tape).stdout;(out/'rust.txt').write_text(gold)
    (out/'unit.c').write_text(run([bins/'nativeC','export',src,'projected','vive_projected']).stdout)
    for name,flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=out/name
        run([os.environ['CC'],*flags,'-std=c11','-I',issuer/'runtime','-I',out,HERE/'word_window.c','-o',exe])
        result=run([exe],tape).stdout;(out/(name+'.txt')).write_text(result)
        for n,(expected,actual) in enumerate(zip(gold.splitlines(),result.splitlines(),strict=True)):
            assert expected==actual,(name,rows[n],expected,actual)
    ref_count=0
    with (out/'reference.tsv').open('w') as file:
        for n,(row,line) in enumerate(zip(rows,gold.splitlines(),strict=True)):
            if n%353==0:
                print(*row[:-1],line,*row[-1],file=file);ref_count+=1
    ref=run(['lean','--run',HERE/'WordWindow.lean',src,out/'reference.tsv']).stdout.strip()
    assert ref==f'{ref_count} checked packed byte windows',ref
    diagnostics={}
    for name,entry,expected in [('window-wrong-view','wrong_view','different view'),
                                ('window-live-root','early_drop','live')]:
        src=HERE/(name+'.vive');diagnostics[name]={}
        for route,cmd in [('check',[bins/'vive','check',src]),('reference',[bins/'nativeC','reference',src,entry]),
                          ('export',[bins/'nativeC','export',src,entry,'vive_bad'])]:
            proc=subprocess.run(cmd,capture_output=True,text=True)
            assert proc.returncode==1 and expected in proc.stderr,(name,route,proc.stderr)
            diagnostics[name][route]=proc.stderr.strip()
    accepted=sum(s.startswith('1 ') for s in gold.splitlines())
    summary=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),
                 issuer=run(['git','-C',issuer,'rev-parse','HEAD']).stdout.strip(),
                 rust=run([rust,'--version']).stdout.strip(),checked=checked,histories=len(rows),accepted=accepted,
                 refused=len(rows)-accepted,reference=ref,negative=diagnostics)
    (out/'qualification.json').write_text(json.dumps(summary,indent=2)+'\n');print(summary)

if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
