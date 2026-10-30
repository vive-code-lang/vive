"""Compare original owners and exact remaining lengths from cloned Rust and Vive heaps."""
from pathlib import Path
from itertools import product
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PATTERNS = (0, (1 << 64) - 1, 0xAAAAAAAAAAAAAAAA, 0x5555555555555555,
            0xE4E4E4E4E4E4E4E4, 0x1B1B1B1B1B1B1B1B)


def run(args, data=None):
    p = subprocess.run(list(map(str, args)), input=data, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError((args, p.stderr[-1200:], p.stdout[-250:]))
    return p.stdout


def grade(issuer, out):
    out.mkdir()
    source = HERE/'probe.vive'
    bins = issuer/'.lake/build/bin'
    checked = run([bins/'vive', 'check', source]).strip()
    rust = os.environ['RUSTC']
    version = run([rust, '--version']).strip()
    assert version.startswith('rustc 1.88.0 ')
    run([rust, '--edition=2021', '-O', HERE/'iterator.rs', '-o', out/'stock'])
    (out/'unit.c').write_text(run([bins/'nativeC', 'export', source, 'heap_iter_trace', 'vive_storage']))
    for name, flags in [('release', ['-O3']), ('fatal', ['-O2', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        run([os.environ['CC'], '-std=c11', *flags, '-DVIVE_OWNER_TRACE_CAPACITY=512', '-I', out,
             '-I', issuer/'runtime', HERE/'audit.c', '-o', out/name])
    ordinary = set()
    for n in (0,1,2,7,8,9,31,63,127,255):
        ranks = sorted({0,1,2,3,n//2,n,max(0,n-1),n+1,2*n+1})
        for plan, fork, rank in product(PATTERNS, {0,1,n//2,n,n+1}, ranks):
            ordinary.add((n,plan,fork,rank))
    ordinary = sorted(ordinary)
    def tape(rows):
        return ''.join(' '.join(map(str, row))+'\n' for row in rows)
    stock = run([out/'stock'], tape(ordinary)).splitlines()
    assert len(stock) == len(ordinary)
    (out/'rust.tsv').write_text('\n'.join(stock)+'\n')
    gold = dict(zip(ordinary, map(int, stock), strict=True))
    denied = set()
    for i, case in enumerate(ordinary):
        n = case[0]
        if i % 101 == 0:
            denied.update((*case, hit) for hit in range(n+int(n>0)))
    rows = [(*case,-1) for case in ordinary]+sorted(denied)
    raw = tape(rows)
    (out/'cases.txt').write_text(raw)
    outputs = {}
    for target in ('release','fatal'):
        text = run([out/target],raw)
        (out/(target+'.tsv')).write_text(text)
        outputs[target] = text.splitlines()
    assert outputs['release'] == outputs['fatal'] and len(outputs['release']) == len(rows)
    reference = 0
    with (out/'reference.tsv').open('w') as refs:
        for i,(row,line) in enumerate(zip(rows,outputs['release'],strict=True)):
            n,_,_,_,deny = row
            ok, word, calls, *events = line.split()
            assert int(ok)==(deny<0)
            assert int(word)==(gold[row[:-1]] if deny<0 else 0)
            assert int(calls)==(n+int(n>0) if deny<0 else deny+1)
            acquired = n if deny<0 else max(0,deny-1)
            want = sorted((j+1,16,(37*j+19)&255) for j in range(acquired))
            assert sorted(tuple(map(int,event.split(','))) for event in events)==want
            if i%67==0 or (n<3 and row[1]==0 and row[2]==0 and deny<0):
                flags = ['--deny-allocation',str(deny)] if deny>=0 else []
                result = json.loads(run([bins/'nativeC','reference',source,'heap_iter_trace',
                    *row[:-1],*flags,'--fuel','8000000']))
                assert result=={'status':'ok' if deny<0 else 'err','result':int(word) if deny<0 else None},(row,result)
                print(*row,ok,word,file=refs)
                reference += 1
    bad = HERE/'iterator-owner.vive'
    refusals={}
    for role,cmd in [('check',[bins/'vive','check',bad]),('reference',[bins/'nativeC','reference',bad,'wrong']),
                     ('export',[bins/'nativeC','export',bad,'wrong','vive_wrong_heap'])]:
        p=subprocess.run(cmd,text=True,capture_output=True);detail=(p.stderr or p.stdout).strip()
        assert p.returncode==1 and 'different view' in detail,(role,detail)
        refusals[role]=detail
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
           checked=checked,rust=version,ordinary=len(ordinary),denials=len(denied),reference=reference,wrong_owner=refusals,
           observed='The only native allocation attempts are heap backing and its owned elements. Iteration and cloning add none.')
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)


if __name__=='__main__': grade(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
