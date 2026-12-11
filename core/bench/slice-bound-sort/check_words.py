"""Compare both typed comparators on each half with Rust, the Reference machine and fatal Clang."""
import argparse,json,os,subprocess
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
sys.path.insert(0, str(CORE.parent))
from core.bench.host_oracle import check_history
from core.tests.integration.reference_cases import Call


def check_sorts(issuer, source, out, rows, *, denied_tape=None):
    def call(entry, *fields):
        *args, ok, digest = fields
        deny = int(args.pop()) if denied_tape else -1
        return Call(entry, tuple(args), int(digest) if int(ok) else None, fuel=3_500_000,
                    deny=deny, attempts=deny + 1 if denied_tape else None)

    count = check_history(issuer, source, out, ((r, call(*r)) for r in rows),
                          filename=denied_tape or "reference.tsv")
    return f"{count} scoped sorts"

def run(args,tape=None):
    p=subprocess.run(args,input=tape,text=True,capture_output=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stderr[-1600:]))
    return p.stdout

def qualify(issuer,out):
    out.mkdir();src=HERE/'probe.vive';bind=issuer/'.lake/build/bin';cc=os.environ['CC'];rust=os.environ['RUSTC']
    ver=run([rust,'--version']).strip();assert ver.startswith('rustc 1.88.0 ')
    cases=[(n,cut,side,shape) for n in (0,1,2,7,15,16,17,31,32,33,97,128,257,4096,65536) for cut in sorted({0,1,n//2,n,n+1}) for side in (0,1) for shape in range(5)]
    data=''.join(' '.join(map(str,r))+'\n' for r in cases);(out/'cases.tsv').write_text(data);refs=[]
    for direction in ('ascending','descending'):
        entry='words_'+direction;unit=out/(entry+'.c');unit.write_text(run([bind/'nativeC','export',src,entry,'vive_sort_case']))
        lib=out/(entry+'.a');features=['--cfg','descending'] if direction=='descending' else []
        run([rust,'--edition=2021','--crate-type=staticlib','-Copt-level=3','-Ctarget-cpu=x86-64-v3','-Cpanic=abort',*features,HERE/'stock.rs','-o',lib]);stock=out/(entry+'-stock')
        run([cc,'-std=c11','-O3','-march=x86-64-v3','-DPROFILE',HERE/'word_host.c',lib,'-lm','-ldl','-pthread','-o',stock]);gold=run([stock],data);(out/(entry+'-stock.tsv')).write_text(gold)
        for name,opts in [('release',['-O3','-march=x86-64-v3','-DPROFILE']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
            exe=out/(entry+'-'+name);run([cc,'-std=c11',*opts,'-I',issuer/'runtime',unit,HERE/'word_host.c','-o',exe]);result=run([exe],data)
            if result!=gold:raise AssertionError(next((case,a,b) for case,a,b in zip(cases,result.splitlines(),gold.splitlines(),strict=True) if a!=b))
            (out/(exe.name+'.tsv')).write_text(result)
        for row,answer in zip(cases,gold.splitlines(),strict=True):
            if row[0] in (0,2,7,17) and row[1] in (row[0]//2,row[0]+1):refs.append((entry,*row,*answer.split()))
    observed = check_sorts(issuer, src, out, refs)
    rejected={}
    for bad in sorted((HERE/'rejected').glob('*.vive')):
        proc=subprocess.run([bind/'vive','check',bad],text=True,capture_output=True);assert proc.returncode==1,(bad,proc.stdout,proc.stderr)
        rejected[bad.name]=proc.stderr.strip();(out/(bad.stem+'.stderr')).write_text(proc.stderr)
    result=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),rust=ver,cases=2*len(cases),large=2*sum(r[0]==65536 for r in cases),reference=observed,rejections=rejected)
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n');print(result,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--issuer',type=Path,required=True);p.add_argument('--out',type=Path,required=True);args=p.parse_args();qualify(args.issuer,args.out)
