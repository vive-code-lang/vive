"""Check bounded occupancy words against independent scalar guard-page and emitted clients."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--sanitize',action='store_true');args=p.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder);native=CORE/'.lake/build/bin/nativeC';unit=tmp/'mask.c'
        unit.write_bytes(subprocess.check_output([native,'export',HERE/'mask.vive','mask_probe','vive_mask']))
        flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if args.sanitize else []
        exe=tmp/'mask'
        subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-I',CORE/'runtime',unit,HERE/'mask_edges.c','-o',exe],check=True)
        subprocess.run([exe],check=True)
        leaf=tmp/'conflict.vive'
        leaf.write_text('import storage\nprivate foreign trusted nounwind proc raw c vv_slots_mask in v:word o?:word ok v o err v\n'
                        'proc main in v:word o?:word ok = o err =\n  call raw v o ?\n  return ok\nend\n')
        refused=subprocess.run([native,'export',leaf,'main','vive_word','--trust-foreign-module',leaf],text=True,capture_output=True)
        assert refused.returncode==1 and refused.stdout=='' and "'vv_slots_mask' conflicts" in refused.stderr,refused
        print('runtime mask symbol rejected before emitting C')
