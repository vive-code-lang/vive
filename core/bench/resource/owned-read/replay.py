import itertools
import json
import os
from pathlib import Path
import subprocess
import shutil

HERE = Path(__file__).resolve().parent
WORK = Path(os.environ['VIVE_OWNED_READ_RESULTS'])
CORE = Path(os.environ.get('VIVE_CORE', HERE.parents[2])).resolve()
GCC = os.environ.get('VIVE_GCC', 'gcc')
CLANG = os.environ.get('VIVE_CLANG', 'clang')
BIN = CORE / '.lake/build/bin'
os.environ['VIVE_STDLIB'] = str(CORE / 'std')
MAX = 2**64-1
CASES = list(itertools.product(range(8), (0, 1, 2**32, MAX-1, MAX), (0, 1)))
def run(args, **kwargs):
    p = subprocess.run(list(map(str, args)), cwd=WORK, capture_output=True, text=True, **kwargs)
    if p.returncode:
        raise RuntimeError((args, p.returncode, p.stdout[-1500:], p.stderr[-1500:]))
    return p.stdout

def expected(mode, generation, deny):
    if deny:
        return [0, 29, 29, 29, 29, 1, 0, 0, 0]
    value = 11 if mode == 0 else 77 if mode in (3, 6) else 23
    mark = int(mode in (3, 4, 5, 6, 7))
    advanced = int(mode != 0 and generation < MAX)
    next_generation = generation if not mode else generation+1 if advanced else 0
    return [1, value, mark, advanced, next_generation, 1, 1, 1, value]

def main():
    source = WORK / 'driver.vive'
    source.write_text((HERE/'protocol.vive').read_text() + (HERE/'harness.vive.inc').read_text())
    shutil.copyfile(HERE/'host.c', WORK/'host.c')
    (WORK/'driver-check.log').write_text(run([BIN/'vive','check',source]))
    (WORK/'declarations.json').write_text(run([BIN/'declarations',source]))
    (WORK/'generated.c').write_text(run([BIN/'nativeC','export',source,'probe','vive_owned_read']))
    vectors = ''.join(f'{m} {g} {d}\n' for m, g, d in CASES)
    (WORK/'inputs.tsv').write_text(vectors)
    for profile, cc, flags in [('gcc-opt',GCC,['-O3','-flto']),
                             ('clang-opt',CLANG,['-O3','-flto','-fuse-ld=gold']),
                             ('gcc-sanitized',GCC,['-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all','-no-pie']),
                             ('clang-sanitized',os.environ.get('VIVE_CLANG_SAN', CLANG),['-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all','-no-pie'])]:
        exe = WORK/profile
        run([cc,'-std=c11',*flags,'-I',CORE/'runtime',WORK/'host.c','-o',exe])
        raw = run([exe], input=vectors)
        (WORK/(profile+'.tsv')).write_text(raw)
        rows = [list(map(int,line.split())) for line in raw.splitlines()]
        assert len(rows)==len(CASES)
        for inputs,row in zip(CASES, rows):
            assert row==[*inputs,*expected(*inputs)], (profile,inputs,row)
    refrows = []
    for mode,gen,deny in CASES:
        # Each denial is a single refusal with unchanged public outputs.
        pieces = (0,) if deny else range(4)
        for i in pieces:
            opts = ['--deny-allocation','0'] if deny else []
            value = json.loads(run([BIN/'nativeC','reference',source,'observe',mode,gen,i,*opts]))
            result = None if deny else expected(mode,gen,deny)[i+1]
            assert value == {'status':'err' if deny else 'ok','result':result}, (mode,gen,i,value,result)
            refrows.append({'mode':mode,'gen':gen,'deny':deny,'component':i,**value})
    (WORK/'reference.jsonl').write_text(''.join(json.dumps(x)+'\n' for x in refrows))
    print(len(CASES), 'calls per physical profile;',len(refrows),'reference observations; 4 physical profiles.')
if __name__ == '__main__':
    main()
