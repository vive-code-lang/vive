"""Check entry tickets and explicit settlement of original map resources against an independent map."""
import argparse
import json
from importlib import import_module
from itertools import product
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
check = import_module('bench.deque-gap.check').check
digest = import_module('bench.derived-keys.check').digest
MASK = (1 << 64) - 1


def expected(n, target, mode, retry, deny):
    table = {}
    h, cap, attempts = 7, 0, 0
    events = []

    def allocate():
        nonlocal attempts
        current = attempts
        attempts += 1
        return current != deny

    def fold(x):
        nonlocal h
        h = (h * 33 + x) & MASK

    def settle(item):
        events.append(item)
        fold(item[2])
        fold(item[2] ^ 90)

    def place(rank, ident):
        nonlocal cap
        if not allocate():
            return False
        item = (attempts - 1, 16, ident)
        fold(rank)
        if rank in table:
            settle(table[rank])
        elif len(table) == cap * 3 // 4:
            if not allocate():
                fold(91)
                if not retry:
                    settle(item)
                    return True
                assert allocate()
            cap = max(8, 2 * cap)
        table[rank] = item
        return True

    built = all(place(i, i + 10) for i in range(n))
    if built:
        if mode == 2:
            built = place(target, 1000)
        elif target in table:
            fold(3)
            if mode:
                settle(table.pop(target))
        else:
            fold(5)
        if built and table:
            fold(13)
    for rank in sorted(table):
        settle(table[rank])
    return True, h, attempts, events


def cases():
    for n in (0,1,2,3,5,6,7,8,11,12,13,17):
        targets = sorted({0,1,3,6,n // 2,max(0,n - 1),n,n + 1})
        for target, mode, retry, deny in product(targets, range(3), range(2), range(-1, n + 6)):
            yield n, target, mode, retry, deny


def identity(tmp, sanitize):
    build_probe = import_module('bench.borrowed-hash.check').build
    source = HERE / 'identity.vive'
    exe = build_probe(tmp, source, 'key_identity', sanitize)
    cases = list(product((0,1,42,MASK), range(3), range(-1,5)))
    data = ''.join(f'{rank} {mode} {deny}\n' for rank, mode, deny in cases)
    results = subprocess.check_output([exe], input=data, text=True).splitlines()
    for (rank, mode, deny), line in zip(cases, results, strict=True):
        total = (3, 2, 4)[mode]
        ok = not 0 <= deny < total
        attempts = total if ok else deny + 1
        if mode == 1:
            order, h = [1], rank
        elif mode == 0:
            order, h = [2,1], (rank * 33 + 13) & MASK
        else:
            order, h = [2,3,1], ((rank * 33 + 13) * 33 + 17) & MASK
        if not ok:
            order = [i for i in order if i < deny]
        a, h_actual, count, *receipts = line.split()
        assert (int(a),int(h_actual),int(count)) == (ok,h if ok else 0,attempts)
        assert [tuple(map(int,v.split(','))) for v in receipts] == [(i,16,rank) for i in order]
        flags = ['--deny-allocation',str(deny)] if deny >= 0 else []
        ref = json.loads(subprocess.check_output([CORE / '.lake/build/bin/nativeC', 'reference',
                         source, 'key_identity', str(rank), str(mode), *flags]))
        assert ref == {'status':'ok' if ok else 'err','result':h if ok else None}
    return len(cases)


def reject(tmp):
    source = tmp / 'reject.vive'
    library = 'std.owned_map_core (HashMap, MapVacant, map_vacant_insert, map_vacant_key)'
    invalid = [
        ('resource Pending tag:word\nproc bad in m:HashMap<word,Pending> ok - err -\n  drop m\n'
         '  return ok\nend', 'no implicit disposer'),
        ('proc bad in entry:MapVacant<word,word> value:word ok - err -\n'
         '  locals view:ref<MapVacant<word,word>> key:ref<word> map:HashMap<word,word> observed:word\n'
         '  ref.local view entry\n  call map_vacant_key<word,word> view key else miss\n'
         '  drop view\n  call map_vacant_insert<word,word> entry value map else refused\n'
         '  ref.word observed key\n  fault\nrefused:\n  fault\n'
         'miss:\n  fault\nend', 'live read span or reference'),
    ]
    for body, reason in invalid:
        source.write_text(f'import {library}\n' + body + '\n')
        r = subprocess.run([CORE / '.lake/build/bin/vive', 'check', source], capture_output=True, text=True)
        assert r.returncode and reason in r.stderr + r.stdout, r


def main(sanitize):
    assert digest([0,0]) == digest([1,1099511628275])
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory).resolve()
        reject(tmp)
        n, refs = check(HERE / 'pending.vive', 'entry_trace', cases(), expected, sanitize, tmp)
        keys = identity(tmp, sanitize)
    print(f'{n} resource and {keys} original-key histories, {refs + keys} reference runs and two rejected clients passed')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize', action='store_true')
    main(p.parse_args().sanitize)
