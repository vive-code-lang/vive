"""Build the checked FITS row controls from the restored packet and run their observers."""
import argparse, os, re, subprocess
from pathlib import Path
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('capture',type=Path);parser.add_argument('compiler',type=Path);parser.add_argument('out',type=Path)
    a=parser.parse_args();src=a.capture.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    family=src/'project/ports/ffmpeg/fits';core=src/'project/core';ambient=core/'std/ambient_f64.vive';objects=[]
    for mode in ['fixed','record','flat','eager','guarded']:
        d=out/mode;d.mkdir(exist_ok=True)
        if mode=='fixed':path=family/'fixed.vive';grant=family/'pixels.vive'
        else:
            path=d/'row.vive';grant=path
            raw=(src/mode/'row.vive').read_text()
            path.write_text(re.sub(r'^import .*ambient_f64.vive$', 'import '+os.path.relpath(ambient,d),raw,flags=re.MULTILINE))
        name='fits_s16_'+mode;c=d/'row.c';b=d/'row.o'
        c.write_bytes(subprocess.check_output([a.compiler.resolve(),'export',path,name,'vive_'+name,'--trust-foreign-module',grant,'--trust-foreign-module',ambient],cwd=core))
        subprocess.run(['clang-18','-std=c11','-O3','-fno-math-errno','-ffp-contract=off','-I',core/'runtime','-include',family/'numeric.h','-c',c,'-o',b],check=True);objects.append(b)
    for name,used in [('witness.c',objects[:4]),('guarded/witness.c',objects)]:
        exe=out/('all' if len(used)==5 else 'three')
        subprocess.run(['clang-18','-std=c11','-O2','-ffp-model=strict',src/name,*used,'-lm','-o',exe],check=True)
        subprocess.run([exe,src/'signed16-be.pixels'],check=True)
if __name__=='__main__':main()
