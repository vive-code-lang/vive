"""Interleave actual generic map instances and compare their original policies with Rust."""
import argparse,itertools,json,os,re
from pathlib import Path
from check import CORE,HERE,run


def qualify(out,issuer):
    out.mkdir();src=HERE/'dual.vive';tools=issuer/'.lake/build/bin';unit=out/'dual.c';unit.write_text(run([tools/'nativeC','export',src,'simultaneous_history','vive_history']))
    rust=os.environ['RUSTC'];ver=run([rust,'--version']).strip();assert ver.startswith('rustc 1.88.0 ')
    stock=out/'stock';run([rust,'--edition=2021','-Copt-level=3',HERE/'stock.rs','-o',stock]);cases=list(itertools.product((0,1,7,33,129),(17,23),(17,23),(0,7,64)))
    tape=''.join(' '.join(map(str,x))+'\n' for x in cases);gold=run([stock,'dual'],tape);(out/'stock.tsv').write_text(gold)
    flags=['-std=c11','-I',issuer/'runtime'];cc=os.environ['CC']
    for flavor,opts in [('release',['-O3','-march=x86-64-v3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=out/flavor;run([cc,*opts,*flags,unit,HERE/'history.c','-o',exe]);actual=run([exe],tape);assert actual==gold;(out/(flavor+'.tsv')).write_text(actual)
    obj=out/'dual.o';run([cc,'-O3','-march=x86-64-v3',*flags,'-c',unit,'-o',obj]);asm=run(['objdump','-dr',obj]);assert not re.search(r'\bcallq?\s+\*',asm);(out/'dual.asm').write_text(asm)
    ref=[('simultaneous_history',*row,int(g)) for row,g in zip(cases,gold.split(),strict=True) if row[0] in (0,7) and row[3] in (0,7)];t=out/'reference.tsv';t.write_text(''.join(' '.join(map(str,row))+'\n' for row in ref));observed=run(['lean','--run',HERE/'Reference.lean',src,t]).strip()
    result=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),cases=len(cases),reference=observed,indirect_calls=0,rust=ver)
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--issuer',required=True,type=Path);p.add_argument('--out',required=True,type=Path)
    a=p.parse_args();qualify(a.out,a.issuer)
