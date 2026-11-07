"""Exercise B-tree ordering without structural equality or implicit disposal."""
import argparse
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
SOURCE = HERE/'keys.vive'
MASK = (1 << 64) - 1


def expected(kind, n, q):
    tree = {k: k + 100 for k in range(n)}
    words, released = [], []

    def finish(rank, tag):
        words.extend((rank, tag & MASK))
        released.append(tag & MASK)

    if kind == 'set':
        if q in tree:
            finish(q, q + 1000)
        else:
            tree[q] = q + 1000
        words.append(tree[q])
    elif q in tree:
        tag = tree.pop(q)
        words.append(tag)
        finish(q, tag)
        words.append(q + 10000)
    finish(q, q + 9000)
    for rank in sorted(tree):
        finish(rank, tree[rank])
        if kind == 'map':
            words.append(rank + 10000)
    digest = 7
    for word in words:
        digest = (digest * 33 + word) & MASK
    return digest, released


def run(exe, cases, *args):
    data = ''.join(' '.join(map(str, case))+'\n' for case in cases)
    return sp.check_output([exe,*args],input=data,text=True).splitlines()


def suite(kind, tmp, flags):
    native = CORE/'.lake/build/bin/nativeC'
    root = f'scheduled_{kind}'
    (tmp/'unit.c').write_bytes(sp.check_output([native,'export',SOURCE,root,'vive_scheduled']))
    cc = os.getenv('CC','cc')
    def build(name, *options):
        exe = tmp/name
        sp.run([cc,'-std=c11','-O2',*flags,*options,'-I',tmp,'-I',CORE/'runtime',
                HERE/'host.c','-o',exe],check=True)
        return exe
    ordinary, traced = build(kind), build(kind+'-trace','-DTRACE')
    cases = [(n,q) for n in (0,1,3,8,9,10,17,18,32,65,127)
             for q in sorted({0,1,n//2,max(n-1,0),n,n+1,MASK})]
    stock = run(tmp/'stock',cases,kind)
    normal = run(ordinary,[(n,q,-1) for n,q in cases])
    for index,((n,q),s,v) in enumerate(zip(cases,stock,normal,strict=True)):
        want,_ = expected(kind,n,q)
        assert int(s) == want and v == f'1 {want}', (kind,n,q,s,v)
        if index % 7 == 0:
            ref = sp.check_output([native,'reference',SOURCE,root,str(n),str(q)])
            assert json.loads(ref) == dict(status='ok',result=want)
    denials = 0
    for n in (0,1,9,18):
        for q in sorted({0,n//2,n+1}):
            baseline = run(traced,[(n,q,-1)])[0].split()
            want, releases = expected(kind,n,q)
            assert baseline[:2] == ['1',str(want)]
            events = [tuple(map(int,event.split(','))) for event in baseline[3:]]
            assert [e[2] for e in events] == releases and all(e[1]==8 for e in events)
            attempts = int(baseline[2])
            outcomes = run(traced,[(n,q,i) for i in range(attempts+1)])
            for i,line in enumerate(outcomes):
                ok,value,_,*events = line.split()
                ids = [int(e.split(',')[0]) for e in events]
                assert len(ids)==len(set(ids)) and i not in ids
                if i == attempts:
                    assert line.split()==baseline
                else:
                    assert (ok,value)==('0','0'), (kind,n,q,i,line)
            denials += len(outcomes)
    return len(cases), denials


def refusals(tmp):
    base = f'import {os.path.relpath(SOURCE,tmp)}\n'
    entry = ('proc bad in tree:BTreeMap<Scheduled,word> candidate:Scheduled occupied?:BTreeOccupied<Scheduled,word> '
             'value?:word vacant?:BTreeVacant<Scheduled,word> ok occupied value err vacant\n'
             '  call btree_entry<Scheduled,word> tree candidate occupied value vacant -> hit miss\n'
             'hit:\n  return ok\nmiss:\n  return err\nend\n')
    for name,body,reason in [
        ('dispose','proc bad in value:Scheduled ok - err -\n  drop value\n  return ok\nend\n','no implicit disposer'),
        ('remove-value', 'proc bad in tree:BTreeMap<Scheduled,word> q:ref<Scheduled> v?:word ok = v err =\n'
                         '  call btree_remove<Scheduled,word> tree q v ?\n  return ok\nend\n', 'implicit disposer'),
        ('occupied-entry',entry,'implicit disposer'),
        ('hash','proc bad in value:ref<Scheduled> h?:word ok = h err =\n  ref.hash h value\n  return ok\nend\n','key bound'),
    ]:
        file=tmp/(name+'.vive')
        file.write_text(base+body)
        p=sp.run([CORE/'.lake/build/bin/vive','check',file],capture_output=True,text=True)
        assert p.returncode==1 and reason in p.stderr,(name,p.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    args = parser.parse_args()
    flags = ['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if args.sanitize else []
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        sp.run([os.getenv('RUSTC','rustc'),'--edition=2024','-O',HERE/'stock.rs','-o',tmp/'stock'],check=True)
        for kind in ('map','set'):
            trials, denials = suite(kind,tmp,flags)
            print(f'{kind}: {trials} native/stock/sorted histories, {denials} allocation-denial and control histories')
        refusals(tmp)


if __name__ == '__main__':
    main()
