"""Compare the native arms, shared continuation and ordinary refusals with the Core machine."""
import argparse
import ctypes as C
from itertools import product
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
WORD = C.c_uint64
MAX = 2**64-1


def main(cc):
    source = HERE/'branches.vive'
    names = ('joined','returning','split','combined')
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        units = []
        for name in names:
            unit = work/(name+'.c')
            with unit.open('wb') as output:
                subprocess.run([CORE/'.lake/build/bin/nativeC','export',source,name,'vive_'+name],
                               cwd=CORE,stdout=output,check=True)
            units.append(unit)
        lib = work/'branches.so'
        subprocess.run([cc,'-std=c11','-O3','-shared','-fPIC','-I',CORE/'runtime',*units,'-o',lib],check=True)
        library = C.CDLL(str(lib))
        cases = []
        for name in names:
            entry = getattr(library,'vive_'+name)
            entry.restype = C.c_bool
            entry.argtypes = [WORD]*(3 if name == 'joined' else 2)+[C.POINTER(WORD)]
            for left,right in product((0,1,2**32,2**63,MAX),repeat=2):
                for bypass in ((0,1) if name == 'joined' else (0,)):
                    inputs = [left,right]
                    if name == 'joined':
                        inputs.append(bypass)
                        expected = (7 if not bypass and left < right else 2**63+7)^left
                    elif name == 'returning':
                        expected = 19 if left <= right else 91
                    elif name == 'combined':
                        expected = 222 if left < 42 and right in (0,1) else 111
                    else:
                        expected = 5 if left == right else None
                    output = WORD(4129)
                    assert entry(*inputs,C.byref(output)) == (expected is not None)
                    assert output.value == (4129 if expected is None else expected)
                    cases.append(' '.join([name,'err' if expected is None else str(expected),*map(str,inputs)]))
        rows = work/'cases.txt'
        rows.write_text('\n'.join(cases)+'\n')
        subprocess.run(['lake','env','lean','--run',HERE/'Reference.lean',source,rows],cwd=CORE,check=True)
        print(len(cases),'native outcomes matched')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cc',default='cc')
    main(parser.parse_args().cc)
