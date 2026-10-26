"""Trace original owner allocations across duplicates, growth, cursor refusal and removal."""
import argparse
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


def expected(mode, denied):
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
    cases = [(mode, denied) for mode in (0, 1) for denied in range(-1, 20)]
    with tempfile.TemporaryDirectory() as t:
        tmp = Path(t)
        (tmp/'unit.c').write_bytes(subprocess.check_output([NATIVE,'export',SOURCE,'custody','vive_custody']))
        flags = ['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        exe = tmp/'custody'
        subprocess.run([os.environ.get('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,
                        HERE/'custody_audit.c','-o',exe],check=True)
        inputs = ''.join(f'{mode} {denied}\n' for mode, denied in cases)
        rows = subprocess.check_output([exe],input=inputs,text=True).splitlines()
        assert len(rows) == len(cases)
        for (mode, denied), row in zip(cases, rows):
            ok, result, calls, events = expected(mode, denied)
            fields = row.split()
            observed = [tuple(map(int,field.split(','))) for field in fields[3:]]
            assert (list(map(int,fields[:3])), observed) == ([int(ok),result,calls], events), (mode,denied,fields,events)
            flags = ['--deny-allocation',str(denied)] if denied >= 0 else []
            ref = json.loads(subprocess.check_output([NATIVE,'reference',SOURCE,'custody',str(mode),*flags]))
            assert ref == {'status':'ok' if ok else 'err', 'result':result if ok else None}, (mode,denied,ref)
        lines = {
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
            bad.write_text(f'import storage\nimport {os.path.relpath(SOURCE,tmp)}\n'+body)
            result = subprocess.run([CORE/'.lake/build/bin/vive','check',bad],text=True,capture_output=True)
            assert result.returncode == 1 and diagnostic in result.stderr, (name,result.stderr)
    print('42 original-allocation traces agree with Python and reference, including all three growth refusals, cursor refusal and independent duplicate settlement')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
