"""Compare direct incremental construction, split, refill and in-order consumption to Rust."""
import argparse,itertools,json,os
from pathlib import Path
from check_words import HERE,CORE,run


def qualify(out,issuer):
    out.mkdir();src=HERE/'online_words.vive';native=issuer/'.lake/build/bin/nativeC';cc=os.environ['CC'];rust=os.environ['RUSTC'];ver=run([rust,'--version']).strip();assert ver.startswith('rustc 1.88.0 ')
    unit=out/'tree.c';unit.write_text(run([native,'export',src,'recursive_word_map','vive_online','--trust-foreign-module',src]))
    lib=out/'stock.a';run([rust,'--edition=2021','--crate-type=staticlib','-Copt-level=3','-Cpanic=abort','-Ctarget-cpu=x86-64-v3',HERE/'online_recursive_stock.rs','-o',lib]);stock=out/'stock'
    flags=['-std=c11','-DONLINE','-I',issuer/'runtime'];run([cc,*flags,'-O3','-march=x86-64-v3','-DPROFILE',HERE/'word_host.c',lib,'-ldl','-lm','-pthread','-o',stock])
    cases=[]
    for n in (0,1,7,15,16,17,31,32,33,65,127,128,129,257,4096,65536):
        shapes=[0,1]+([2] if n%31!=0 or not n else [])+([3] if n and not n&(n-1) else [])
        cuts=sorted({0,1,13,15,16,17,n//2,n,n+1,2*n,2*n+2}) if n<65536 else (0,n//2,n,n+1,2*n+2)
        cases.extend((n,q,shape,127,mode) for q,shape,mode in itertools.product(cuts,shapes,range(3)))
    tape=''.join(' '.join(map(str,r))+'\n' for r in cases);(out/'cases.tsv').write_text(tape);gold=run([stock],tape);(out/'stock.tsv').write_text(gold)
    for tag,opts in [('release',['-O3','-march=x86-64-v3','-DPROFILE']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=out/tag;run([cc,*opts,*flags,unit,HERE/'word_host.c','-o',exe]);actual=run([exe],tape);(out/(tag+'.tsv')).write_text(actual)
        if actual!=gold: raise AssertionError((tag,next((c,a,b) for c,a,b in zip(cases,actual.splitlines(),gold.splitlines(),strict=True) if a!=b)))
    result=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),rust=ver,cases=len(cases),large=sum(r[0]==65536 for r in cases),refill=sum(r[4]!=0 for r in cases),scattered=sum(r[2]==3 for r in cases))
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--issuer',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    a=p.parse_args();qualify(a.out,a.issuer)
