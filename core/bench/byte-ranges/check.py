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
    p.add_argument('--scans',action='store_true',help='check sequential scans and partial writes')
    args=p.parse_args()
    names=('observe_up','observe_down','observe_bounded','copy_or_propagate') if args.scans else ('byte_copy_range','move_checked','fill_checked','byte_is_periodic','byte_is_filled')
    program=HERE/('scan.vive' if args.scans else 'ranges.vive')
    driver=HERE/('scan_host.c' if args.scans else 'host.c')
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder)
        units=[]
        for proc in names:
            unit=tmp/(proc+'.c')
            unit.write_bytes(subprocess.check_output([args.native_c.resolve(),'export',program,proc,'vive_'+proc]))
            units.append(unit)
        if args.scans:
            raw=tmp/'raw.c'
            raw.write_bytes(subprocess.check_output(
                ['lake','env','lean','--run',HERE/'RawTransfer.lean',program],cwd=CORE))
            (tmp/'own_layout.h').write_text('#include "vive_core.h"\n')
            units.append(raw)
        flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if args.sanitize else []
        exe=tmp/'ranges'
        subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-I',CORE/'runtime',*units,driver,'-o',exe],check=True)
        print(subprocess.check_output([exe],text=True).strip())
