"""Replay a stored B-tree result and a live resource across a Source guard."""
from pathlib import Path
import argparse
import ctypes as c
import json
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
TOOLS = CORE/'.lake/build/bin'
U = c.c_uint64


def run(*cmd):
    return subprocess.check_output([str(a) for a in cmd], text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default=shutil.which('lake'))
    lake = parser.parse_args().lake
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        query = ['--core-query','compiled','--lake',lake]
        schema = json.loads(run(ROOT/'surface/vive','core-api',HERE/'provider.vive','--select','issue',*query))
        types = {t['name']:t for t in schema['nominals']}
        assert set(types) == {'Ticket','Delivery'}
        assert not types['Delivery']['constructible']
        for route in ('inline','shared'):
            for source,entry,arity,rows in [
                ('client','score',1,[(0,0,(1,)),(2,3,(0,)),(255,255,(256,))]),
                ('owners','receive',2,[(0,10,(0,11)),(1,42,(0,42)),(2,29,(0,7)),(1,255,None)])]:
                generated = work/f'{source}-{route}.vive'
                run(ROOT/'surface/vive','emit-core-export',HERE/(source+'.vive'),'--entry',entry,'--calls',route,
                    '--core-library',HERE/'provider.vive','--output',generated,*query)
                # The scalar Reference CLI observes a single result. Keep the complete
                # export ABI in the native path, including both caller-owned sentinels.
                wrapper = work/'observe.vive'
                if arity == 2:
                    wrapper.write_text(f'import {generated.name}\nproc observe in a:word b:word out?:word ok = out err =\n'
                                       '  locals tag:word val:word\n  call surface_export a b tag val ?\n'
                                       '  mul out tag 256\n  add out out val\n  return ok\nend\n')
                module = work/f'{source}-{route}.c'
                module.write_text(run(TOOLS/'nativeC','export',generated,'surface_export','vive_result'))
                lib = module.with_suffix('.so')
                subprocess.run([os.environ.get('CC','clang'),'-std=c11','-O2','-shared','-fPIC','-I',CORE/'runtime',module,'-o',lib],check=True)
                fn = c.CDLL(str(lib)).vive_result
                fn.argtypes, fn.restype = [U,U]+[c.POINTER(U)]*arity, c.c_bool
                for a,b,want in rows:
                    ref = json.loads(run(TOOLS/'vive','run',generated if arity==1 else wrapper,
                                         'surface_export' if arity==1 else 'observe',a,b))
                    outputs = [U(0xfeed) for _ in range(arity)]
                    ok = fn(a,b,*map(c.byref,outputs))
                    assert ok == (want is not None), (route,source,a,b)
                    if want is None:
                        assert ref['status'] == 'err' and all(x.value == 0xfeed for x in outputs)
                    else:
                        assert ref['status'] == 'ok' and ref['result'] == (want[0] if arity==1 else 256*want[0]+want[1])
                        assert tuple(x.value for x in outputs) == want
    print('Surface stored variants and selected declaration dependencies passed on Reference and native C.')


if __name__ == '__main__':
    main()
