"""A frequently bypassed loop should select a different legal route on both backends."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile


CORE = Path(__file__).resolve().parents[2]
BIN = CORE/'.lake/build/bin'
SOURCE = CORE/'bench/optimizer/byte-loops/loops.vive'
WORD = ctypes.c_uint64


def emit(command, env):
    return subprocess.check_output(command, env=env, text=True)


def plans(target, env):
    report = json.loads(emit([BIN/'vive','loops',SOURCE,'sum_range','--target',target,'--json'],env))
    return report['profiles'][0]['plan']['offers']


def main(directory):
    plain = {k:v for k,v in os.environ.items() if k!='VIVE_LOOP_PROFILE'}
    path = directory/'profile.json'
    measured = {**plain,'VIVE_LOOP_PROFILE':str(path)}
    rows = []
    for target in ('c','rust'):
        picked = next(o for o in plans(target,plain) if o['disposition']=='selected')
        counts = dict(entries=64, attempts=64, committedGroups=0, rejectedGroups=0, replaySteps=0, scalarSteps=64)
        rows.append(dict(procedure='sum_range',target=target,sites=[{
            **{k:picked[k] for k in ('entry','kind','index')}, 'counts':counts}]))
    path.write_text(json.dumps(rows))
    for row in rows:
        priced = next(o for o in plans(row['target'],measured) if o['cost']['observedWork'] is not None)
        assert priced['disposition']=='cost' and priced['cost']['score']<0

    rust = emit([BIN/'nativeRust','export',SOURCE,'sum_range'],measured)
    driver = '''
fn main() {
    let x: Vec<u8> = (0..16).collect();
    for start in 0..20 { for stop in 0..20 {
        let expected = if start >= stop { Some(0) } else {
            x.get(start..stop).map(|s|s.iter().map(|&v| u64::from(v)).sum())
        };
        assert_eq!(evaluate(&x,start as u64,stop as u64),expected);
    }}
}
'''
    (directory/'sum.rs').write_text(rust+driver)
    subprocess.run([os.environ.get('RUSTC','rustc'),'-Awarnings','-O',directory/'sum.rs','-o',directory/'rust'],check=True)
    subprocess.run([directory/'rust'],check=True)

    c = emit([BIN/'nativeC','export',SOURCE,'sum_range','vive_sum'],measured)
    (directory/'sum.c').write_text(c)
    lib = directory/'sum.so'
    subprocess.run([os.environ.get('CC','clang'),'-O3','-fPIC','-shared','-I',CORE/'runtime',directory/'sum.c','-o',lib],check=True)
    fn = ctypes.CDLL(str(lib)).vive_sum
    fn.argtypes = [ctypes.POINTER(ctypes.c_ubyte),ctypes.c_size_t,WORD,WORD,ctypes.POINTER(WORD)]
    fn.restype = ctypes.c_bool
    data = (ctypes.c_ubyte*16)(*range(16))
    for start in range(20):
        for stop in range(20):
            output = WORD(12345)
            ok = fn(data,16,start,stop,ctypes.byref(output))
            expected = sum(range(start,stop)) if start>=stop or stop<=16 else None
            assert (ok,output.value)==(expected is not None,expected if expected is not None else 12345)
    print('800 profiled C and Rust range outcomes matched')


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
