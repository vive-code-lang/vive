"""Compare all removed and installed heap owners against Rust 1.88 Vec::splice."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
SHARED=HERE.parent/'linked-extract'
sys.path.insert(0,str(SHARED))
from replay import run, tape, unpack


def qualify(issuer,out):
    out.mkdir();bins=issuer/'.lake/build/bin';src=HERE/'owners.vive'
    checked=run([bins/'vive','check',src]).strip()
    (out/'unit.c').write_text(run([bins/'nativeC','export',src,'splice_case','vive_splice']))
    products=[]
    for name,flags in [('optimized',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=out/name
        run([os.environ['CC'],*flags,'-std=c11','-DVIVE_OWNER_TRACE_CAPACITY=128','-Dvive_extract_case=vive_splice',
             '-I',issuer/'runtime','-I',out,SHARED/'native.c','-o',exe]);products.append(exe)
    rust=run([os.environ['RUSTC'],'--version']).strip();assert rust.startswith('rustc 1.88.0 ')
    stock=out/'stock';run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'stock.rs','-o',stock])

    def native(rows):
        data=tape(rows);normal,fatal=[run([p],data) for p in products];assert normal==fatal
        return [unpack(line) for line in normal.splitlines()]

    shapes=[(n,m) for n in (0,1,2,5,8,13,16) for m in (0,1,3,7,12)]
    baseline=native([(n,m,n+1,0,0,-1) for n,m in shapes]);bases=dict(zip(shapes,baseline,strict=True))
    cases=[]
    for n,m in shapes:
        bounds={(0,n),(0,0),(n,n),(n//2,n//2),(n//3,n-n//3),(1,0),(0,n+1),(n+1,n+1)}
        for lo,hi in sorted(bounds):
            cases.extend((n,m,lo,hi,steps) for steps in (0,1,2,0x55,0xaa,0x9999,0x66666666))
    stats=dict(histories=0,invalid_ranges=0,original_owners=0,removed_owners=0,unread_at_finish=0,
               growth_cases=0,growth_refusals=0,setup_refusals=0)
    references=[];growth=[]
    with (out/'histories.tsv').open('w') as raw:
        for begin in range(0,len(cases),96):
            batch=cases[begin:begin+96];results=native([(*c,-1) for c in batch]);stock_rows=run([stock],tape(batch)).splitlines()
            for j,(case,(frame,events),line) in enumerate(zip(batch,results,stock_rows,strict=True),begin):
                n,m,lo,hi,steps=case;base,owners=bases[n,m];attempts,success,*image=frame
                assert success and image==list(map(int,line.split())),(case,frame,line)
                assert sorted(events)==sorted(owners) and len(owners)==n+m,(case,events,owners)
                empty=next(v for v in image if v>>16 in (2,3));invalid=lo>hi or hi>n
                assert (empty>>16==3)==invalid
                expected_growth=int(not invalid and m>hi-lo)
                assert attempts==base[0]+expected_growth,(case,attempts,base)
                stats['histories']+=1;stats['invalid_ranges']+=invalid;stats['original_owners']+=len(owners)
                stats['removed_owners']+=sum(v>>16 in (1,5) for v in image)
                stats['unread_at_finish']+=not invalid and (empty&65535)>0
                stats['growth_cases']+=expected_growth
                if expected_growth:growth.append((*case,base[0]))
                print(*case,-1,*frame,events,file=raw)
                if j%21==0:references.append((*case,999,1,len(image),*image))
        for case,(frame,events) in zip(growth,native(growth),strict=True):
            n,m,*_=case;before,original=bases[n,m]
            assert frame[0]==before[0]+1 and frame[1:]==before[1:] and events==original,(case,frame,before)
            stats['growth_refusals']+=1;print(*case,*frame,events,file=raw)
            if n==5 and m==3 and case[-2] in (1,2):references.append((*case,1,len(frame)-2,*frame[2:]))
        for n,m in [(0,1),(1,0),(2,3),(8,7)]:
            base,original=bases[n,m];case=(n,m,0,n,0x9999)
            for i,(frame,events) in enumerate(native([(*case,i) for i in range(base[0])])):
                assert frame==[i+1,0] and sorted(events)==sorted(e for e in original if e[0]<i),(i,case,events)
                stats['setup_refusals']+=1;references.append((*case,i,0,0))
    reference=out/'reference.tsv';reference.write_text(tape(references));answer=run(['lean','--run',SHARED/'Reference.lean',src,reference,'splice_case'])
    stats['reference']=int(answer.split()[0]);assert stats['reference']==len(references)
    auto_source=HERE/'auto_close.vive'
    (out/'auto.c').write_text(run([bins/'nativeC','export',auto_source,'auto_close','vive_auto_close']))
    image=list(map(int,run([stock,'--auto-close'],'4 3 1 3 1\n').split()))
    expected=7
    for event in image:
        if event>>16==4:expected=(expected*33+(event&65535))%2**64
    original=run([bins/'nativeC','reference',auto_source,'auto_close'])
    assert json.loads(original)=={'status':'ok','result':expected}
    for name,flags in [('optimized',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=out/('auto-'+name);run([os.environ['CC'],*flags,'-std=c11','-I',out,'-I',issuer/'runtime',HERE/'auto_host.c','-o',exe])
        trace=run([exe]);(out/('auto-'+name+'.stdout')).write_text(trace)
        ok,digest,_,*events=trace.split();assert (int(ok),int(digest))==(1,expected)
        released=[int(item.split(',')[-1]) for item in events]
        assert released==[2,3,4,103,102,101,1]
    stats['automatic_early_close_releases']=released
    for entry in ['implicit','discard']:
        source=HERE/'rejected'/(entry+'.vive')
        for name,args in [('vive',['check',source]),('nativeC',['export',source,entry,'rejected'])]:
            job=subprocess.run([bins/name,*args],text=True,capture_output=True)
            assert job.returncode==1 and 'no implicit disposer' in job.stderr,(entry,name,job.stderr)
            (out/(entry+'-'+name+'.stderr')).write_text(job.stderr)
    stats.update(checker=checked,rust=rust,source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),
                 issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip())
    (out/'qualification.json').write_text(json.dumps(stats,indent=2)+'\n');print(stats,flush=True)


if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
