"""Check growth preserves occupied indices, owner contents and failure custody."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
BIN = CORE/'.lake/build/bin'
MAX = 2**64 - 1


def main():
    cc = os.environ.get('CC','gcc')
    source = HERE/'grow.vive'
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        (tmp/'unit.c').write_bytes(subprocess.check_output([BIN/'nativeC','export',source,'grow','vive_grow']))
        subprocess.run([cc,'-O2','-std=c11','-fsanitize=address,undefined','-fno-omit-frame-pointer',
                        '-I',CORE/'runtime','-I',tmp,HERE/'growth.c','-o',tmp/'check'],check=True)
        for n in (0,1,2,8,9,10,25,91,MAX):
            for deny in (-1,4,5):
                need_slots=9<n<MAX
                need_words=2<n<MAX
                sok=n!=MAX and (not need_slots or deny!=4)
                wok=n!=MAX and (not need_words or deny!=4+need_slots)
                total=int(sok)+2*int(wok)
                for x in (max(9,n) if sok else 9,2,max(2,n) if wok else 2,42,77,23):
                    total=(total*33+x)&MAX
                refargs=[] if deny==-1 else ['--deny-allocation',str(deny)]
                ref=json.loads(subprocess.check_output([BIN/'nativeC','reference',source,'grow',str(n),*refargs]))
                assert ref==dict(status='ok',result=total),(n,deny,ref,total)
                subprocess.run([tmp/'check',str(n),str(deny),str(total)],check=True)
        for op,decl,borrow in [('owner.grow','data:owner','ref.local r data'),('slots.reserve','data:slots<owner>','slots.borrow r data 3 else done')]:
            bad=tmp/'bad.vive'; bad.write_text(f'import storage\nproc bad in {decl} ok = err =\n locals r:ref<owner>\n {borrow}\n {op} data 64 else close\nclose:\n drop r\ndone:\n return ok\nend\n')
            p=subprocess.run([BIN/'vive','check',bad],capture_output=True,text=True)
            assert p.returncode==1 and 'live read span or reference' in p.stderr,p.stderr
        print('27 growth traces match, with forced relocation, overlapping flag moves, refusals and active-loan rejection')


if __name__=='__main__': main()
