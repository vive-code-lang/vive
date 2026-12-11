"""Compare structural search ranges with Python bisection and track every input allocation."""
import argparse
from bisect import bisect_left,bisect_right
import itertools
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BINS=CORE/'.lake/build/bin'
SOURCE=HERE/'probe.vive'
MAX=2**64-1

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import check_owner_calls


def cases():
    for n in (0,1,2,4,7,13,17):
        bounds=sorted({0,1,n//2,n,max(0,n-1),n+1,MAX})
        for a,b,q,m in itertools.product(bounds,bounds,range(n+3),range(2)):
            yield n,a,b,q,m,-1
    for a,b,q,m,deny in itertools.product((0,3),(3,6,10),(0,3,7),range(2),range(10)):
        yield 7,a,b,q,m,deny


def expected(case, denied):
    n, a, b, q, mode = case
    sequence=[2*(i//3) for i in range(n)]
    # Every nonempty vector obtains its backing first. An independent query
    # is created after all resident keys even if the requested bounds fail.
    calls=int(n>0)+n+int(mode==0)
    refused=0<=denied<calls
    if refused:
        calls=denied+1
    constructed=min(n,max(0,denied-int(n>0))) if refused else n
    events=[(int(n>0)+i,16,sequence[i]) for i in reversed(range(constructed))]
    if not refused and not mode:
        events.insert(0,(int(n>0)+n,16,q))
    if refused or a>b or b>n or (mode and q>=n):
        return 0,0,calls,events
    key=sequence[q] if mode else q
    lo,hi=bisect_left(sequence,key,a,b),bisect_right(sequence,key,a,b)
    found=int(lo<b and sequence[lo]==key)
    h=((lo*257+hi)*257+lo)*2+found
    return 1,h,calls,events


def main(sanitize):
    runs=list(cases())
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder)
        (tmp/'unit.c').write_bytes(subprocess.check_output([BINS/'nativeC','export',SOURCE,'probe','vive_probe']))
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        exe=tmp/'probe'
        subprocess.run([os.environ.get('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,
                        HERE/'audit.c','-o',exe],check=True)
        reference = check_owner_calls(CORE, SOURCE, "probe", exe, runs, expected)
    print(f'{len(runs)} bounds, alias and allocation histories match bisection and original owners; '
          f'{reference} reference cases passed')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
