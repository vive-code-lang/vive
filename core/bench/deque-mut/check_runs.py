"""Compare checked paired-run edits to Rust's two actual mutable slices."""
import json
from pathlib import Path
import subprocess
import sys
from support import receivers, run, tape, unpack, SHARED

HERE = Path(__file__).resolve().parent
WHOLE = (1<<64)-1


def check(issuer, out):
    out.mkdir()
    source = HERE/'visits.vive'
    native,stock,checked,rust = receivers(issuer,out,source,'runs_case','vive_runs',HERE/'runs.rs')
    shapes=[(n,layout) for n in (0,1,2,5,8,13,16,31) for layout in range(3)]
    counts=dict(histories=0,originals=0,in_place=0,replacements=0,invalid_access=0,replacement_denials=0,setup_denials=0)
    refs=[]
    def oracle(rows):
        return [unpack(s) for s in run([stock],tape(rows)).splitlines()]

    with (out/'histories.tsv').open('w') as log:
        for n,layout in shapes:
            base=(n,layout,WHOLE,WHOLE,0)
            [(frame, original)] = native([(*base,-1)])
            root_attempts,ok,one,two,*_ = frame
            assert ok and len(original)==n
            lengths=(one&65535,two&65535)
            original_ids={tag:attempt for attempt,tag in original}
            indices=[sorted({0,1,max(0,v-1),v,v+1,n,WHOLE}) for v in lengths]
            cases=[(n,layout,a,b,mode) for a in indices[0] for b in indices[1] for mode in range(4)]
            expected=oracle([(*c,WHOLE) for c in cases])
            actual=native([(*c,-1) for c in cases])
            denied=[]

            def verify(case,reject,observation,counterpart):
                frame,drops=observation
                trace,events=counterpart
                calls,*words=trace
                assert frame==[root_attempts+calls,1,*words],(case,reject,frame,words)
                ids=[(original_ids[g] if g<=n else root_attempts+g-n-1,value) for g,value in events]
                assert drops==ids,(case,reject,drops,ids)
                print(*case,reject,*frame,drops,file=log)
                return calls,words

            for j,(case,obs,expected_row) in enumerate(zip(cases,actual,expected,strict=True)):
                calls,words=verify(case,-1,obs,expected_row)
                counts['histories']+=1;counts['originals']+=n
                counts['replacements']+=calls
                counts['in_place']+=sum(w>>16==3 for w in words)-calls
                counts['invalid_access']+=sum(w>>16==4 for w in words)
                if j%71==0 and n<=16:
                    refs.append((*case,999,1,len(words),*words))
                if j%13==0 or case[2:4] == (0,0):
                    denied.extend((case,idx) for idx in range(calls))
            expected=oracle([(*case,idx) for case,idx in denied])
            actual=native([(*case,root_attempts+idx) for case,idx in denied])
            for sample,((case,idx),obs,stock_row) in enumerate(zip(denied,actual,expected,strict=True)):
                _,words=verify(case,root_attempts+idx,obs,stock_row)
                assert sum(w>>16==5 for w in words)==1
                counts['replacement_denials']+=1
                if sample%19==0 and n<=16:
                    refs.append((*case,root_attempts+idx,1,len(words),*words))
            if n in (0,1,5,16):
                setup=native([(*base,i) for i in range(root_attempts)])
                for i,(frame,drops) in enumerate(setup):
                    assert frame==[i+1,0] and sorted(drops)==sorted(d for d in original if d[0]<i)
                    counts['setup_denials']+=1
                    if i in (0,root_attempts-1):refs.append((*base,i,0,0))
    ref=out/'reference.tsv';ref.write_text(tape(refs))
    reply=run(['lean','--run',SHARED/'Reference.lean',source,ref,'runs_case'])
    counts['reference']=int(reply.split()[0])
    diag={}
    bins=issuer/'.lake/build/bin'
    for name,reason in [('forge-pair','is private to its module'),('unpack-visit','is private to its module'),
                        ('drop-pair','has no implicit disposer'),('reopen-pair','is not definitely live')]:
        src=HERE/'rejected'/(name+'.vive')
        for tool,cmd in [('vive',['check',src]),('nativeC',['export',src,'wrong','rejected'])]:
            job=subprocess.run([bins/tool,*cmd],text=True,capture_output=True)
            assert job.returncode==1 and reason in job.stderr,(name,tool,job.stderr)
            diag[name+'/'+tool]=job.stderr.strip()
    counts.update(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
                  rust=rust,checked=checked,rejections=diag)
    (out/'qualification.json').write_text(json.dumps(counts,indent=2)+'\n')
    print(counts,flush=True)


if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
