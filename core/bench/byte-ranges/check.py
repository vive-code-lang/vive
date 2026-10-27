"""Exercise overlap, invalid ranges, and both edges of protected pages."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=CORE/'.lake/build/bin/nativeC')
    p.add_argument('--sanitize',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder)
        units=[]
        for proc in ('move_checked','fill_checked'):
            unit=tmp/(proc+'.c')
            unit.write_bytes(subprocess.check_output([args.native_c.resolve(),'export',HERE/'ranges.vive',proc,'vive_'+proc]))
            units.append(unit)
        flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if args.sanitize else []
        exe=tmp/'ranges'
        subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-I',CORE/'runtime',*units,HERE/'host.c','-o',exe],check=True)
        print(subprocess.check_output([exe],text=True).strip())
