"""Round-trip complete packed strings at byte-aligned and unaligned subranges."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'roundtrip'
        subprocess.run([CORE/'.lake/build/bin/nativeC', 'export-many', HERE/'probe.vive', d,
                        'packed_roundtrip', 'vive_roundtrip', 'packed_patch', 'vive_patch'], check=True)
        flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if args.sanitize else []
        subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-I',CORE/'runtime',
                        *Path(d).glob('*.c'), HERE/'write_host.c','-o',exe],check=True)
        print(subprocess.check_output([exe],text=True),end='')
