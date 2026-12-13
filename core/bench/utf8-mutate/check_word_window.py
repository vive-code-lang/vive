"""Compare nested logical byte windows on initialized word storage with Rust slices."""
from pathlib import Path
import json
import os
import subprocess
import sys

from check import HERE, MAX, run, run_lean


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


def search_cases():
    rows=set()
    for n in (0,8,64,256,512,1024):
        raw=bytes((197*i+73)&255 for i in range(n))
        for wanted in range(256):
            for reverse in (0,1):
                rows.add((n,0,n,0,n,wanted,reverse,raw))
                if n>=64:
                    first=wanted%8; child=(wanted//8)%8; logical=n-(wanted//64)
                    size=logical-first
                    rows.add((logical,first,size,child,size-child,wanted,reverse,raw))
        for sample in (raw,b'\x00\x01\xff\x00\x01\x00\xfe\x01'*(n//8),b'\xff'*n):
            for bound in (0,1,7,8,9,31,32,63,64,127,128,255,256,257,n):
                for needle in (0,1,73,127,128,254,255,256,MAX):
                    for direction in (0,1):
                        rows.add((n,0,n,0,bound,needle,direction,sample))
    return sorted(rows)


def pair_cases():
    rows=set()
    # Cover every two-byte pattern on a fixed input, including zero lanes.
    raw=bytes.fromhex('ff000100ff000102')
    for probe in range(65536):
        rows.add((8,0,8,0,8,probe,probe&1,raw))
    for n in (0,8,32,256,1024):
        raw=bytes((197*i+73)&255 for i in range(n))
        repeated=(b'\x00\x01\xff\x00\x01\x00\xfe\x01'*(n//8))
        for data in (raw,repeated,b'\0'*n):
            for start in range(min(8,n+1)):
                for span in (0,1,2,7,8,9,15,16,31,32,127,255,256,n-start):
                    probes={0,1,256,255,65280,65535,65536,MAX}
                    for i in (start,start+7,start+15,n//2,n-2):
                        if 0<=i<n-1:probes.add(int.from_bytes(data[i:i+2],'big'))
                    for probe in probes:
                        for reverse in (0,1):
                            rows.add((n,0,n,start,span,probe,reverse,data))
    return sorted(rows)


def qualify(issuer,out,mode='read'):
    entry,source,corpus={'read':('projected','word_window.vive',cases),
                         'find':('projected_find','word_find.vive',search_cases),
                         'pair':('projected_pair','word_find.vive',pair_cases)}[mode]
    src=HERE/source
    out.mkdir();bins=issuer/'.lake/build/bin';rust=os.environ['RUSTC']
    checked=run([bins/'vive','check',src]).stdout.strip()
    run([rust,'--edition=2021','-O',HERE/'word_window.rs','-o',out/'stock'])
    rows=corpus()
    tape=''.join(' '.join(map(str,r[:-1]))+' '+(r[-1].hex() or '-')+'\n' for r in rows)
    (out/'cases.txt').write_text(tape)
    gold=run([out/'stock',mode],tape).stdout;(out/'rust.txt').write_text(gold)
    (out/'unit.c').write_text(run([bins/'nativeC','export',src,entry,'vive_projected']).stdout)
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
    ref=run_lean(issuer, HERE/'WordWindow.lean', src, out/'reference.tsv', entry).splitlines()[-1]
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
    qualify(Path(sys.argv[1]),Path(sys.argv[2]),*sys.argv[3:])
