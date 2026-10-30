"""Count complete heap/iterator lifecycles with both original two-word payloads."""
from pathlib import Path
import os,json,re,subprocess as sp,sys
from check_iterator import HERE, run


def profile(issuer,out):
    out.mkdir()
    rust,cc=os.environ['RUSTC'],os.environ['CC']
    version=run([rust,'--version']).strip()
    assert version.startswith('rustc 1.88.0 ')
    run([rust,'--edition=2021','-O',HERE/'iterator.rs','-o',out/'oracle'])
    run([rust,'--edition=2021','--crate-type=staticlib','-C','opt-level=3',
         '-C','target-cpu=x86-64-v3',HERE/'iterator.rs','-o',out/'stock.a'])
    unit=out/'unit.c'
    unit.write_text(run([issuer/'.lake/build/bin/nativeC','export',HERE/'probe.vive','heap_iter_trace','vive_heap_iter']))
    flags=['-std=c11','-O3','-march=x86-64-v3','-I',issuer/'runtime']
    run([cc,*flags,HERE/'iterator_cost.c',unit,'-o',out/'vive'])
    run([cc,*flags,'-DHEAP_STOCK',HERE/'iterator_cost.c',out/'stock.a','-lpthread','-ldl','-lm','-o',out/'rust'])
    mixed=0xE4E4E4E4E4E4E4E4
    rows=[]
    for label,n,plan,fork,rank in [
            ('empty',0,mixed,0,3),('singleton',1,mixed,1,2),('small',9,mixed,4,11),
            ('forward',63,0,3,60),('back',127,(1<<64)-1,7,126),
            ('mixed',127,mixed,3,183),('post-exhaustion',127,mixed,180,250),
            ('large-mixed',255,mixed,68,425)]:
        inputs=[n,plan,fork,rank];gold=run([out/'oracle'],' '.join(map(str,inputs))+'\n').strip()
        row=dict(case=label,inputs=inputs,frame=gold)
        for arm in ('vive','rust'):
            name=label+'-'+arm;p=out/(name+'.callgrind')
            j=sp.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(p),
                      out/arm,*map(str,inputs)],text=True,capture_output=True,check=True)
            (out/(name+'.stdout')).write_text(j.stdout);(out/(name+'.stderr')).write_text(j.stderr)
            ir=int(re.search(r'^totals:\s*(\d+)',p.read_text(),re.M).group(1))
            assert j.stdout.strip()==gold and ir==int(re.search(r'Collected\s*:\s*([\d,]+)',j.stderr).group(1).replace(',',''))
            row[arm]=ir
        rows.append(row)
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
           rust=version,scope='Guest instructions for construction, insertion of two-word owning payloads, shared iteration, clone, the selected value and remaining length, and destruction. Both timed arms use ordinary allocation and exclude the independent Rust pointer checks.',rows=rows)
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(len(rows),q['source'])


if __name__=='__main__': profile(*map(Path,sys.argv[1:]))
