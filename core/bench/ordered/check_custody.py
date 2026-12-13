"""Trace original owner allocations across duplicates, growth, cursor refusal and removal."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
NATIVE = CORE / '.lake/build/bin/nativeC'
SOURCE = HERE / 'custody.vive'
MASK = 2**64 - 1


def expected(mode, denied, entry=False):
    calls = 0
    events = []
    residents = {}
    h = 0

    def alloc():
        nonlocal calls
        i = calls
        calls += 1
        return i if i != denied else None

    def make(rank, id_):
        key = alloc()
        if key is None:
            return None
        data = alloc()
        if data is None:
            events.append((key, 8, rank))
            return None
        return (key, rank, data, id_)

    def settle(pair):
        nonlocal h
        key, rank, data, id_ = pair
        events.extend(((data, 16, id_), (key, 8, rank)))
        for v in (rank, id_, id_ ^ 90):
            h = (h * 33 + v) & MASK

    def finish(ok):
        for rank in sorted(residents, reverse=True):
            settle(residents[rank])
        return (ok, h if ok else 0, calls, events)

    for _ in range(3):
        if alloc() is None:
            return finish(False)
    for rank in range(4):
        pair = make(rank, 10+rank)
        if pair is None:
            return finish(False)
        residents[rank] = pair
    if entry:
        rank = 2 if mode == 0 else 4
        pair = make(rank, 90)
        if pair is None:
            return finish(False)
        h = rank + 1
        if mode == 0:
            incoming_key, _, new_data, new_id = pair
            stored, _, old_data, old_id = residents[rank]
            events.extend(((incoming_key, 8, rank), (old_data, 16, old_id)))
            for v in (old_id, old_id ^ 90):
                h = (h * 33 + v) & MASK
            residents[rank] = (stored, rank, new_data, new_id)
        elif mode == 1:
            settle(pair)
        else:
            if mode != 3:
                for _ in range(3):
                    if alloc() is None:
                        h = (h*33+7) & MASK
                        if mode == 4:
                            settle(pair)
                            return finish(True)
                        assert alloc() is not None
            residents[rank] = pair
        return finish(True)
    pair = make(2 if mode else 4, 14)
    if pair is None:
        return finish(False)
    if mode:
        h = 3
        settle(pair)
    else:
        h = 1
        for _ in range(3):
            if alloc() is None:
                h = 2
                assert alloc() is not None
        residents[4] = pair
    if alloc() is None:
        h = (h*33+7) & MASK
        assert alloc() is not None
    query = alloc()
    if query is None:
        return finish(False)
    events.append((query, 8, 1))
    settle(residents.pop(1))
    settle(residents.pop(0))
    return finish(True)


def main(sanitize):
    with tempfile.TemporaryDirectory() as t:
        tmp = Path(t).resolve()
        flags = ['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        for entry, modes in [('custody',2), ('entry_custody',5)]:
            cases = list(product(range(modes),range(-1,20)))
            (tmp/'unit.c').write_bytes(subprocess.check_output([NATIVE,'export',SOURCE,entry,'vive_custody']))
            exe = tmp/entry
            subprocess.run([os.environ.get('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,
                            HERE/'custody_audit.c','-o',exe],check=True)
            inputs = ''.join(f'{mode} {denied}\n' for mode, denied in cases)
            rows = subprocess.check_output([exe],input=inputs,text=True).splitlines()
            for (mode, denied), row in zip(cases,rows,strict=True):
                ok, result, calls, events = expected(mode, denied, entry == 'entry_custody')
                fields = row.split()
                observed = [tuple(map(int,field.split(','))) for field in fields[3:]]
                assert (list(map(int,fields[:3])),observed)==([int(ok),result,calls],events),(entry,mode,denied,row,events)
                denial = ['--deny-allocation',str(denied)] if denied >= 0 else []
                ref = json.loads(subprocess.check_output([NATIVE,'reference',SOURCE,entry,str(mode),*denial]))
                assert ref == {'status':'ok' if ok else 'err','result':result if ok else None},(entry,mode,denied,ref)
        lines = {
            'vacant_discard': ('proc bad in ticket:BTreeVacant<owner,OrderedPending> ok - err -\n'
                               '  drop ticket\n  return ok\nend\n', 'no implicit disposer'),
            'entry_loan': ('proc bad in e:BTreeOccupied<owner,word> value:word tree?:BTreeMap<owner,word> ok = err =\n'
                           '  locals r:ref<BTreeOccupied<owner,word>> k:ref<owner>\n  ref.local r e\n'
                           '  call btree_occupied_close<owner,word> e value tree else bad\n'
                           '  call btree_occupied_key<owner,word> r k else bad\n  fault\nbad:\n  fault\nend\n',
                           'live read span or reference'),
            'discard': ('proc bad in tree:BTreeMap<owner,OrderedPending> ok - err -\n  drop tree\n  return ok\nend\n',
                        'no implicit disposer'),
            'reuse': ('proc bad in tree:BTreeMap<owner,OrderedPending> ok tree err tree\n'
                      '  locals cur:BTreeCursor<owner,OrderedPending> n:word\n'
                      '  call btree_cursor_start<owner,OrderedPending> tree cur else refused\n'
                      '  call btree_len<owner,OrderedPending> tree n else refused\n'
                      'refused:\n  return err\nend\n', 'is not definitely live'),
        }
        for name,(body,diagnostic) in lines.items():
            bad = tmp/f'{name}.vive'
            bad.write_text(f'import "{os.path.relpath(SOURCE,tmp)}" (OrderedPending)\n'
                           'import std.btree (BTreeCursor, BTreeMap, BTreeOccupied, BTreeVacant, '
                           'btree_cursor_start, btree_len, btree_occupied_close, btree_occupied_key)\n' + body)
            result = subprocess.run([CORE/'.lake/build/bin/vive','check',bad],text=True,capture_output=True)
            assert result.returncode == 1 and diagnostic in result.stderr, (name,result.stderr)
    print('42 cursor and 105 entry histories match Python and reference, with original key/value addresses, all three growth refusals, retry and cancellation')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
