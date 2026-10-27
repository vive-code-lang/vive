"""Compare equal-key replacement, original owner disposal and vacant-insert refusal."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

from recover_check import BIN, CORE, HERE, MASK, SOURCE, native


def history(n, query, rounds, reverse, refused=False):
    tree = {i: i + 100 for i in range(n)}
    h, tags = 7, []
    def mix(x):
        nonlocal h
        h = (h * 33 + x) & MASK
    def finish(rank, tag):
        mix(rank)
        mix(tag)
        tags.append(tag)
    for turn in range(rounds):
        if refused and turn == 0:
            mix(2)
        old = tree.get(query)
        mix(int(old is not None))
        if old is not None:
            finish(query, old)
        tree[query] = 9000 + turn
    for rank, tag in sorted(tree.items()):
        finish(rank, tag)
    return h, tags


def rejected_results(tmp):
    module = os.path.relpath(CORE/'std/btree_set.vive', tmp)
    prefix = f'import {module}\nresource Job order rank:word data:owner\n'
    cases = (
        ('drop-returned','proc wrong in item:BTreeSetReturned<Job> ok - err -\n  drop item\n  return ok\nend', 'has no implicit disposer'),
        ('forge-returned','proc wrong in flag:word key:Job out?:BTreeSetReturned<Job> ok out err flag key\n  pack out flag key\n  return ok\nend', 'private'),
        ('borrowed-set', 'proc wrong in set:BTreeSet<Job> key:Job returned?:BTreeSetReturned<Job> ok set err set returned\n  locals view:ref<BTreeSet<Job>>\n  ref.local view set\n  call btree_set_replace<Job> set key returned -> added retained\nadded:\n  drop view\n  return ok\nretained:\n  drop view\n  return err\nend', 'has a live read span or reference'),
    )
    for name, body, diagnostic in cases:
        path=tmp/f'{name}.vive';path.write_text(prefix+body+'\n')
        result=sp.run([BIN/'vive','check',path],text=True,capture_output=True)
        assert result.returncode and diagnostic in result.stderr, (name,result.stderr)
    return len(cases)


def resource_values(tmp, cc, flags):
    source = sp.check_output([BIN/'nativeC','export',SOURCE,'replace_resource_map','vive_entry_probe'])
    (tmp/'unit.c').write_bytes(source)
    exe = tmp/'map-traced'
    sp.run([cc,'-std=c11','-O2',*flags,'-DTRACE','-I',tmp,'-I',CORE/'runtime',HERE/'recover_host.c','-o',exe],check=True)
    cases = [(rank, q, value, 0) for rank in (0,1,31,MASK) for q in (rank,(rank+1)&MASK)
             for value in (0,101,202,MASK)]
    raw = ''.join(' '.join(map(str,c))+'\n' for c in cases)
    stock = sp.check_output([tmp/'rust','map'],input=raw,text=True).splitlines()
    total = refs = 0
    for i, (case, expected) in enumerate(zip(cases,stock,strict=True)):
        want, *tags = map(int,expected.split())
        rank,q,tag,_ = case
        assert tags == ([101,202,tag] if rank==q else [202,101,tag])
        rows=native(exe,[(*case,d) for d in range(-1,7)])
        for denied,row in zip(range(-1,7),rows,strict=True):
            ok,h,count,*events=row.split()
            released=[tuple(map(int,e.split(','))) for e in events]
            assert len({a for a,_,_ in released})==len(released)
            if denied in (-1,6):
                assert (ok,int(h),int(count))==('1',want,6)
                assert [x[2] for x in released]==tags
                assert [x[0] for x in released]==([3,5,4] if rank==q else [5,3,4])
            else:
                assert (ok,h,int(count))==('0','0',denied+1)
                assert all(a<denied for a,_,_ in released)
            total+=1
        if i%5==0:
            result=json.loads(sp.check_output([BIN/'nativeC','reference',SOURCE,'replace_resource_map',
                                              *map(str,case),'--fuel','1500000']))
            assert result==dict(status='ok',result=want)
            refs+=1
    print(f'{len(cases)} stock resource-key/value map histories, {refs} Reference, {total} allocator histories')


def check(tmp, sanitize):
    cc = os.getenv('CC', 'cc')
    flags = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all'] if sanitize else []
    (tmp/'unit.c').write_bytes(sp.check_output([BIN/'nativeC', 'export', SOURCE, 'scheduled_replace', 'vive_entry_probe']))
    for label, extra in [('ordinary', []), ('traced', ['-DTRACE'])]:
        sp.run([cc, '-std=c11', '-O2', *flags, *extra, '-I', tmp, '-I', CORE/'runtime',
                HERE/'recover_host.c', '-o', tmp/label], check=True)
    sp.run([os.getenv('RUSTC', 'rustc'), '--edition=2021', '-O', HERE/'replace.rs', '-o', tmp/'rust'], check=True)
    cases = [(n,q,r,d) for n in (0,1,3,4,5,8,9,10,16,17,33,65,257)
             for q,r,d in product(sorted({0,n//2,max(0,n-1),n,n+1,MASK}), (0,1,2,4), range(4))]
    rows = native(tmp/'ordinary', [(*case,-1) for case in cases])
    raw = ''.join(' '.join(map(str,c))+'\n' for c in cases)
    rust = sp.check_output([tmp/'rust'], input=raw, text=True).splitlines()
    references = 0
    for i, (case, row, stock) in enumerate(zip(cases, rows, rust, strict=True)):
        h, tags = history(*case)
        assert row == f'1 {h}' and list(map(int, stock.split())) == [h, *tags], (case, row, stock)
        if i % 39 == 0:
            value = json.loads(sp.check_output([BIN/'nativeC','reference',SOURCE,'scheduled_replace',*map(str,case),'--fuel','5000000']))
            assert value == dict(status='ok',result=h)
            references += 1
    trials = rescues = 0
    for n in (0,1,4,5,8,9,16):
        for q, rounds, reverse in product(sorted({n//2,n,n+1}), (1,2,4), range(4)):
            case = (n,q,rounds,reverse)
            base = native(tmp/'traced',[(*case,-1)])[0].split()
            num = int(base[2]); normal, expected = history(*case)
            rescued, _ = history(*case, refused=True)
            rows = native(tmp/'traced', [(*case,i) for i in range(num+1)])
            for i, line in enumerate(rows):
                ok,h,attempts,*events = line.split()
                released = [tuple(map(int,e.split(','))) for e in events]
                assert len({a for a,_,_ in released}) == len(released)
                assert all(a != i and size == 8 for a,size,tag in released)
                if ok == '1':
                    assert [tag for _,_,tag in released] == expected
                    if i < num:
                        assert q >= n and int(h) == rescued, (case,i,num,line)
                        rescues += 1
                    else:
                        assert line.split() == base and int(h) == normal
                else:
                    assert h == '0' and i < num
                trials += 1
    assert rescues
    resource_values(tmp,cc,flags)
    rejected = rejected_results(tmp)
    print(f'{len(cases)} stock Rust replace histories, {references} Reference, {trials} allocation histories, {rescues} candidate retries, {rejected} checker refusals')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize', action='store_true')
    with tempfile.TemporaryDirectory() as out:
        check(Path(out), p.parse_args().sanitize)
