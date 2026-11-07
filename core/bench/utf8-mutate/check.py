"""Check scalar encoding, string capacity, appending borrowed ranges and failure ownership."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from host_oracle import reference as replay_reference

HERE=Path(__file__).resolve().parent
MAX=2**64-1

def run(argv, inputs=None):
    result=subprocess.run(argv,text=True,input=inputs,capture_output=True)
    if result.returncode:
        raise RuntimeError((list(map(str,argv)),result.returncode,result.stdout[-400:],result.stderr[-1800:]))
    return result

def indexed_cases():
    result = set()
    for text in ("", "a", "01234567", "¢", "中", "🙂", "a¢中🙂b", "🙂¢a中" * 3,
                 "a" * 31 + "🙂" + "z" * 18, "中" * 33):
        raw = text.encode()
        n = len(raw)
        boundaries = [i for i in range(n + 1) if i == n or raw[i] & 0xc0 != 0x80]
        for extra in (0, 3, 17):
            for keep in {n, boundaries[len(boundaries)//2]}:
                positions = set(range(keep + 2)) if n < 12 else {0,1,2,3,7,8,15,keep//2,keep-1,keep,keep+1}
                positions.discard(-1)
                positions.add(MAX)
                for lo in positions:
                    for arg in (0,0x7f,0x80,0x7ff,0x800,0xd7ff,0xd800,0xe000,0x10000,0x10ffff,MAX):
                        result.add((extra,keep,5,arg,lo,0,MAX,raw))
                    result.add((extra,keep,6,0,lo,0,MAX,raw))
                    for hi in {0,lo,min(MAX,lo+1),keep,keep+1}:
                        result.add((extra,keep,7,0,lo,hi,MAX,raw))
    for raw in (b"\xff", b"\xed\xa0\x80", b"\xf0\x9f"):
        result.add((0,len(raw),5,0x41,0,0,MAX,raw))
    return result

def cases():
    result=set()
    for cap,fill in product((0,1,3,7,8,9,16,31),(0,1,4,7,8,9,15,16,17)):
        for scalar in (0,0x41,0x7f,0x80,0x7ff,0x800,0xd7ff,0xd800,0xdfff,0xe000,0xffff,0x10000,0x10ffff,0x110000,MAX):
            result.add((cap,fill,0,scalar,0,0,MAX,b''))
        for mode,add in product((1,2),(0,1,3,7,8,9,15,16,17,31,63,1<<63,MAX)):
            result.add((cap,fill,mode,add,0,0,MAX,b''))
    for cap,fill,src in product((0,7,16),(0,1,7,8,15),(b'',b'abc',bytes(range(1,48)),('A¢B🙂星éCDE'*3).encode(),b'\xe2\x82',b'\xff')):
        n=len(src)
        starts={0,1,2,7,8,15,n//2,n,n+1,MAX}
        for lo in starts:
            ends={0,lo,(lo+1)&MAX,(lo+7)&MAX,(lo+8)&MAX,(lo+16)&MAX,n,n+1,MAX}
            for hi in ends:result.add((cap,fill,3,0,lo,hi,MAX,src))
    for cap in (1<<63,MAX):result.add((cap,0,0,0,0,0,MAX,b''))
    ascii_source=bytes(33+i%90 for i in range(97))
    mixed_source=('A¢中🙂πB'*11).encode()
    for cap,fill in ((0,9),(23,23),(48,33),(72,64)):
        for keep in (*range(8),8,12,16,17,23,32,fill,fill+1):
            for lo in range(8):
                for width in (0,1,7,8,9,15,16,17,24,31,33,49,65):
                    result.add((cap,fill,4,keep,lo,lo+width,MAX,ascii_source))
                    if width in (1,8,17,33):
                        result.add((cap,fill,4,keep,lo,lo+width,MAX,mixed_source))
    result.update(indexed_cases())
    return sorted(result)

def wire(rows):
    return ''.join(' '.join(map(str,row[:7]))+' '+(row[-1].hex() or '-')+'\n' for row in rows)

def qualify(issuer,out):
    out.mkdir();bins=issuer/'.lake/build/bin'
    cc,rust=os.environ['CC'],os.environ['RUSTC'];source=HERE/'workload.vive'
    version=run([rust,'--version']).stdout.strip();assert version.startswith('rustc 1.88.0 ')
    checked=run([bins/'vive','check',source]).stdout.strip()
    run([rust,'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'])
    oracle=out/'scalar-oracle.bin';run([out/'stock',oracle]);assert oracle.stat().st_size==5*1114115
    scalar_dir=out/'scalars';scalar_dir.mkdir()
    (scalar_dir/'scalar-unit.c').write_text(run([bins/'nativeC','export',source,'scalar_case','vive_scalar']).stdout)
    scalar_results={}
    for label,flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=scalar_dir/label
        run([cc,*flags,'-DSCALAR_CORPUS','-std=c11','-I',issuer/'runtime','-I',scalar_dir,HERE/'native.c','-o',exe])
        scalar_results[label]=run([exe,oracle]).stdout.strip()
    assert scalar_results['release']==scalar_results['fatal']=='1114115 code points and oversized words, 1112064 scalars'
    normal=cases();initial=run([out/'stock'],wire(normal)).stdout.splitlines()
    denied=[]
    for i,(row,gold) in enumerate(zip(normal,initial,strict=True)):
        if i%9==0 or (row[4] in (1,7,15) and i%13==0):
            denied.extend((*row[:6],idx,row[7]) for idx in range(int(gold.split()[1])))
    histories=normal+denied;tape=wire(histories);(out/'histories.txt').write_text(tape)
    expected=run([out/'stock'],tape).stdout;(out/'rust.txt').write_text(expected)
    snapshots={}
    hook='private proc checkpoint in val phase:word val tag:word ok = err =\n  return ok\nend'
    for label,observed,flags in [('release',False,['-O3']),('observed',True,['-O3']),('fatal',True,['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        loc=out/label;loc.mkdir();src=source;extra=[]
        if observed:
            src=loc/'workload.vive'
            rel=os.path.relpath(HERE/'../../std/utf8_view.vive',loc)
            src.write_text(source.read_text().replace('../../std/utf8_view.vive',rel).replace(hook,'private foreign trusted nounwind proc checkpoint c mutation_checkpoint in phase:word tag:word ok = err ='))
            extra=['--trust-foreign-module',src]
        (loc/'history-unit.c').write_text(run([bins/'nativeC','export',src,'mutate','vive_mutate',*extra]).stdout)
        exe=loc/'run'
        run([cc,*flags,*(['-DOBSERVE_APPEND'] if observed else []),'-std=c11','-I',issuer/'runtime','-I',loc,HERE/'native.c','-o',exe])
        native=run([exe],tape);(loc/'frames.txt').write_text(native.stdout);(loc/'observer.txt').write_text(native.stderr)
        for i,(want,got) in enumerate(zip(expected.splitlines(),native.stdout.splitlines(),strict=True)):
            assert want==got,(i,histories[i],label,want[:250],got[:250])
        if observed:
            held,kept,grown=map(int,native.stderr.split())
            snapshots[label]=dict(refusals=held,kept=kept,grew=grown)
    assert snapshots['observed']==snapshots['fatal']
    tags=Counter();reuse=Counter();setup=0;refs=0
    with (out/'reference.tsv').open('w') as f:
        for i,(row,line) in enumerate(zip(histories,expected.splitlines(),strict=True)):
            fields=line.split();ok,attempts=map(int,fields[:2]);frame=bytes.fromhex(fields[2]) if ok else b''
            if ok:
                tag=int.from_bytes(frame[:8],'little');tags[tag]+=1
                if row[2]==4 and tag==0:
                    _,fill,_,cut,lo,hi,_,_=row
                    start=min(fill,cut);n=hi-lo
                    prefix=min(n,(-start)%8);words=(n-prefix)//8
                    if words:
                        old=min(words,(fill+7)//8-(start+prefix)//8)
                        path='overwrite' if old==words else ('extend' if old==0 else 'both')
                        alignment='aligned' if (lo+prefix)%8==0 else 'shifted'
                        reuse[alignment+'-'+path]+=1
            else:setup+=1
            if i%139==0 or (i>=len(normal) and i%53==0):
                print(*row[:7],ok,attempts,len(row[7]),*row[7],*frame,file=f);refs+=1
    reference=replay_reference(issuer, HERE/'Reference.lean', source, out/'reference.tsv')
    assert reference==f'{refs} complete mutation frames'
    controls={}
    for file,entry,reason in [('self-append','self_append','live read span or reference'),('forge','forged','private')]:
        f=HERE/(file+'.vive')
        for tool,argv in [('check',[bins/'vive','check',f]),('reference',[bins/'nativeC','reference',f,entry]),('export',[bins/'nativeC','export',f,entry,'bad'])]:
            result=subprocess.run(argv,capture_output=True,text=True)
            assert result.returncode==1 and reason in result.stderr,(tool,file,result.stderr)
            controls[file+'/'+tool]=result.stderr.strip()
    report=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).stdout.strip(),
                checked=checked,rust=version,scalar_cases=1114115,valid_scalars=1112064,scalar_results=scalar_results,ordinary=len(normal),
                physical_denials=len(denied),setup_refusals=setup,outcome_tags=dict(tags),snapshot=snapshots['observed'],reference=reference,controls=controls,
                truncate_then_append=sum(row[2]==4 for row in normal),successful_middle_copies=dict(reuse))
    (out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n');print(report)
if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
