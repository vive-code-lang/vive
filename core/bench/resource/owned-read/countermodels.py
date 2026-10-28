import json
from pathlib import Path
import subprocess
from replay import BIN, CLANG, CORE, GCC, HERE, WORK, MAX, expected, run
from exclusions import one

def main():
    src=(WORK/'driver.vive').read_text()
    entries=[
        ('ignore-generation', 'eq n received else wrong', 'eq n n else wrong', 5, 7, 1),
        ('reuse-generation', 'add n n 1', 'add n n 0', 1, MAX-1, 3),
        ('wrap-at-maximum', 'lt n 18446744073709551615 else retired', 'le n 18446744073709551615 else retired', 6, MAX, 2),
        ('accept-duplicate-ack', '  drop notice\n  return err', '  drop notice\n  return ok', 4, 7, 1),
        ('wrong-target-write', 'set written value', 'set written 24', 2, 7, 0),
    ]
    observations=[]
    for name,old,new,m,g,field in entries:
        root=WORK/'mutants'/name
        root.mkdir(parents=True,exist_ok=True)
        src_file=root/'mutant.vive'
        src_file.write_text(one(src,old,new))
        accepted=run([BIN/'vive','check',src_file]).strip()
        (root/'generated.c').write_text(run([BIN/'nativeC','export',src_file,'probe','vive_owned_read']))
        (root/'host.c').write_text((HERE/'host.c').read_text())
        ref=json.loads(run([BIN/'nativeC','reference',src_file,'observe',m,g,field]))
        wanted=expected(m,g,False)[1+field]
        assert ref['status']=='ok' and wanted!=ref['result'],(name,wanted,ref)
        physical=[]
        for number,cc in enumerate((GCC,CLANG)):
            exe=root/('compiler-'+str(number))
            run([cc,'-std=c11','-O3','-I',CORE/'runtime',root/'host.c','-o',exe])
            row=list(map(int,run([exe],input=f'{m} {g} 0\n').split()))
            assert row[3]==1 and row[4+field]==ref['result'],(name,cc,row,ref)
            physical.append({'cc':cc,'row':row})
        observations.append(dict(name=name,old=old,new=new,mode=m,generation=g,field=field,
                                 expected=wanted,checked=accepted,reference=ref,native=physical))
    (WORK/'countermodels.json').write_text(json.dumps(observations,indent=2)+'\n')
    print(len(observations),'independent admitted library-policy countermodels discriminated by reference and both native compilers')
if __name__=='__main__':
    main()
