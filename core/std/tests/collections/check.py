"""Run model-derived collection traces on both the checked machine and generated native code."""
import json
import os
import random
import subprocess
import tempfile
from pathlib import Path

CORE = Path(__file__).resolve().parents[3]
BACKEND = CORE / '.lake/build/bin/nativeC'
RUNTIME = CORE / 'runtime'
MAX = (1 << 64) - 1
BRAND = {'vec': 'Vector', 'seq': 'Deque', 'map': 'Map', 'set': 'Set'}


def run(*args):
    proc = subprocess.run(args, cwd=CORE, text=True, capture_output=True)
    if proc.returncode:
        raise RuntimeError(f'{args}: {proc.stderr or proc.stdout}')
    return proc.stdout


class Trace:
    """Make each operation check its return edge and (when applicable) its value."""
    def __init__(self, root, library, init, capacity=None):
        family = init.split('_')[0]
        self.drop = family + '_drop'
        self.body = [
            f'import {os.path.relpath(CORE / "std" / (library + ".vive"), root)}',
            f'proc main in %{BRAND[family]}.empty ok - err -',
        ]
        if capacity is not None:
            self.body.append(f'  set {"index" if family in ("seq", "vec") else "key"} {capacity}')
        self.body.append(f'  call {init} else init_failed')
        self.steps = 0

    def call(self, op, *, expect=True, result=None, **args):
        self.steps += 1
        label = f'op_{self.steps}'
        for slot, word in args.items():
            self.body.append(f'  set {slot} {word}')
        if expect:
            self.body.append(f'  call {op} else bad')
            if result is not None:
                self.body.append(f'  eq value {result} -> {label} bad')
                self.body.append(label + ':')
        else:
            self.body += [f'  call {op} -> bad {label}', label + ':']

    def source(self):
        return '\n'.join(self.body + [
            f'  call {self.drop} else drop_failed', '  return ok', 'drop_failed:', '  return err',
            'bad:', '  cleanup', '  return err', 'init_failed:', '  cleanup', '  return err', 'end', '',
        ])


def sequence(root, vector=False, refuse=False):
    t = Trace(root, 'vector' if vector else 'sequence', 'vec_init' if vector else 'seq_init')
    model = []
    push_back, pop_back = ('vec_push', 'vec_pop') if vector else ('seq_push_back', 'seq_pop_back')
    prefix = 'vec' if vector else 'seq'
    def push(word, front=False, ok=True):
        t.call('seq_push_front' if front else push_back, value=word, expect=ok)
        if ok:
            model.insert(0 if front else len(model), word)
    def pop(front=False):
        op = 'seq_pop_front' if front else pop_back
        if model:
            t.call(op, result=model.pop(0 if front else -1))
        else:
            t.call(op, expect=False)
    pop()
    if not vector:
        pop(True)
    for i in range(8):
        push([0, MAX, 2, 3, 4, 5, 6, 7][i])
    if not vector:
        for i in range(3):
            pop(True)
            push(100+i)
    if refuse:
        push(42, front=not vector, ok=False)
    else:
        push(42, front=not vector)
        for i in range(25):
            push((MAX-i) if i % 2 else i, front=not vector and i % 3 == 0)
    t.call(prefix+'_len', result=len(model))
    for i, value in enumerate(model):
        t.call(prefix+'_get', index=i, result=value)
    for i in (len(model), MAX):
        t.call(prefix+'_get', index=i, expect=False)
        t.call(prefix+'_set', index=i, value=MAX, expect=False)
    rng = random.Random(23)
    for _ in range(12):
        i = rng.randrange(len(model))
        word = rng.getrandbits(64)
        t.call(prefix+'_set', index=i, value=word)
        model[i] = word
    while model:
        pop(front=not vector and len(model) % 2 == 0)
    pop()
    push(MAX)
    pop()
    return t.source()


def mix(x):
    x = ((x ^ (x >> 30)) * 13787848793156543929) & MAX
    x = ((x ^ (x >> 27)) * 10723151780598845931) & MAX
    return x ^ (x >> 31)


def mapping(root, refuse=False):
    t = Trace(root, 'hash_map', 'map_init')
    m = {}
    def put(k, v, ok=True):
        t.call('map_put', key=k, value=v, expect=ok)
        if ok:
            m[k] = v
    def get(k):
        t.call('map_get', key=k, expect=k in m, result=m.get(k))
    def erase(k):
        t.call('map_erase', key=k, expect=k in m, result=m.pop(k, None))
    # These mixed keys share low bits even after the map grows.
    a,b,c,d = [k for k in range(1, 200) if mix(k) & 7 == 7][:4]
    for k in (0, a, b, c, d, MAX):
        put(k, MAX if k == 0 else (k * 123) & MAX)
    for k in (a, c, b):
        erase(k)
        for left in m:
            get(left)
        put(k, k)
    put(0, 0)
    put(MAX, MAX)
    put(12345, 19, not refuse)
    if not refuse:
        rng = random.Random(32)
        for i in range(45):
            k = rng.randrange(1, 45)
            put(k, rng.getrandbits(64))
            if i % 4 == 0:
                erase(rng.randrange(1, 45))
    get(0)
    get(MAX)
    get(12345)
    get(100000)
    erase(100000)
    t.call('map_len', result=len(m))
    for k in list(m):
        erase(k)
    erase(0)
    t.call('map_len', result=0)
    put(0, MAX)
    get(0)
    return t.source()


def membership(root):
    t = Trace(root, 'hash_set', 'set_init')
    for k in [0, 1, 1, MAX, 3, 4, 9, 17, 65]:
        t.call('set_insert', key=k)
    t.call('set_len', result=8)
    for k in [0, MAX, 17]:
        t.call('set_contains', key=k, result=1)
        t.call('set_erase', key=k, result=1)
        t.call('set_contains', key=k, expect=False)
    t.call('set_len', result=5)
    return t.source()


def capacity(root, lib, name, n):
    t = Trace(root, lib, name+'_with_capacity', capacity=n)
    t.call(name+'_len', result=0)
    if n != MAX:
        for i in range(n):
            if name in ('vec', 'seq'):
                t.call('vec_push' if name == 'vec' else 'seq_push_front', value=i)
            elif name == 'map':
                t.call('map_put', key=i, value=i+1)
            else:
                t.call('set_insert', key=i)
        t.call(name+'_len', result=n)
    return t.source()


def group_churn(root):
    # Group seven fills, then displaces entries across the wrap into groups zero and one.
    t = Trace(root, 'hash_map', 'map_with_capacity', capacity=40)
    keys = [k for k in range(1, 500) if mix(k) & 7 == 7][:28]
    model = dict.fromkeys(keys[:22])
    for k in model:
        model[k] = MAX-k
        t.call('map_put', key=k, value=model[k])
    for k in (keys[1], keys[9], keys[4], keys[16]):
        t.call('map_erase', key=k, result=model.pop(k))
    for k in keys[22:]:
        model[k] = k
        t.call('map_put', key=k, value=k)
    for k in list(model)[::-1]:
        t.call('map_get', key=k, result=model[k])
        t.call('map_erase', key=k, result=model.pop(k))
        t.call('map_get', key=k, expect=False)
    t.call('map_len', result=0)
    return t.source()


def full_probe_cycle(root):
    t = Trace(root, 'hash_map', 'map_with_capacity', capacity=12)
    even = [k for k in range(1, 100) if mix(k) & 1 == 0][:9]
    odd = [k for k in range(1, 100) if mix(k) & 1 == 1][:9]
    for k in even:
        t.call('map_put', key=k, value=k)
    for k in even[:7]:
        t.call('map_erase', key=k, result=k)
    for k in odd[:8]:
        t.call('map_put', key=k, value=k)
    # Both groups have a positive overflow count, even though both have room.
    t.call('map_get', key=odd[8], expect=False)
    t.call('map_put', key=odd[8], value=MAX)
    t.call('map_get', key=odd[8], result=MAX)
    for k in (even[8], odd[7]):
        t.call('map_erase', key=k, result=k)
    return t.source()


def bit_counts(root):
    lines = ['import '+os.path.relpath(CORE/'std/bit_count.vive', root),
             'proc main in x y ok - err -', '  set x 0', '  ctz y x', '  eq y 64 else bad']
    for shift in range(64):
        lines += [f'  shl x 1 {shift+64}', '  ctz y x', f'  eq y {shift} else bad',
                  f'  shr y x {shift+128}', '  eq y 1 else bad']
    for value in (0, 0xffffffff, MAX, 0xffffffff00000000, 0xabcdef0180000081):
        for entry, mask in (('bits_count_ones', MAX), ('bits_count_ones32', 0xffffffff)):
            lines += ['  drop y', f'  call {entry} {value} y else bad',
                      f'  eq y {(value & mask).bit_count()} else bad']
    return '\n'.join(lines+['  cleanup', '  return ok', 'bad:', '  cleanup', '  return err', 'end', ''])


def check_rejected(root):
    src = root/'after-drop.vive'
    imports = '\n'.join('import '+os.path.relpath(CORE/'std'/f'{lib}.vive', root)
                        for lib in ('vector', 'sequence'))
    src.write_text(imports+'\nproc main in %Vector.empty ok - err -\n'
                   '  call vec_init else failed_init\n  call vec_drop else failed_init\n'
                   '  call vec_pop -> done done\ndone:\n  cleanup\n  return ok\n'
                   'failed_init:\n  return err\nend\n')
    result = subprocess.run([BACKEND, src], cwd=CORE, capture_output=True, text=True)
    assert result.returncode == 1 and not result.stdout and 'call vec_pop' in result.stderr, result.stderr


def check(root, name, source, flags=(), status='ok'):
    path = root / (name + '.vive')
    path.write_text(source)
    c = root / (name + '.c')
    c.write_text(run(BACKEND, "--observe", path))
    exe = root / name
    run(os.environ.get('CC', 'clang'), '-std=c11', '-O2', '-pthread', '-DVIVE_OBSERVE=1', '-I', RUNTIME,
        c, RUNTIME / 'runtime.c', '-o', exe)
    machine = json.loads(run(BACKEND, 'reference', path, '--observe', *flags))
    native = json.loads(run(exe, *flags))
    assert native == machine, name
    assert native['status'] == status, (name, native)
    for row in native['rows']:
        assert row['receipts'] == list(reversed(range(row['next']))), (name, row)
        assert not row['saved'], (name, row)
    return sum(r['next'] for r in native['rows'])


def main():
    run('lake', 'build', 'nativeC')
    with tempfile.TemporaryDirectory(prefix='vive-collections-') as tmp:
        root = Path(tmp).resolve()
        for name, fn, denial in [('vector', lambda root, denied: sequence(root, True, denied), ('0', '1')),
                                 ('deque', lambda root, denied: sequence(root, False, denied), ('0', '1')),
                                 ('map', mapping, ('17', '0'))]:
            births = check(root, name, fn(root, False))
            assert births > 1 if name == 'map' else births == 1
            assert check(root, name+'-refusal', fn(root, True), ('--deny', *denial)) == 1
            assert check(root, name+'-init-refusal', fn(root, False), ('--allocation-fails',), 'err') == 0
            print(name + ': model trace, failed growth and failed initialization passed', flush=True)
        assert check(root, 'set', membership(root)) > 1
        assert check(root, 'group-churn', group_churn(root)) == 1
        assert check(root, 'full-probe-cycle', full_probe_cycle(root)) == 1
        assert check(root, 'bit-counts', bit_counts(root)) == 0
        for name in ('orders', 'indices', 'map_update', 'buckets'):
            check(root, name, Path(__file__).with_name(name + '.vive').read_text())
        for name, probe in [('radix', 'verify_sort'), ('scratch', 'verify')]:
            source = Path(__file__).with_name(name + '.vive').read_text()
            check(root, name, source + f'  {probe}(0)?\n')
            check(root, name + '-refused', source + f'  {probe}(1)?\n', ('--allocation-fails',))
        check_rejected(root)
        for lib, name in [('vector', 'vec'), ('sequence', 'seq'), ('hash_map', 'map'), ('hash_set', 'set')]:
            flags = ('--deny', '0', '1') if name in ('vec', 'seq') else ('--deny', '17', '0')
            assert check(root, name+'-capacity', capacity(root, lib, name, 25), flags) == 1
            assert check(root, name+'-oversize', capacity(root, lib, name, MAX), status='err') == 0
        print('capacity constructors: 25 inserts without growth and oversize refusal passed', flush=True)
        for name, births in [('copy', 2), ('grow', 1), ('move-word', 0)]:
            assert check(root, name, (CORE/'bench/collections'/f'{name}.vive').read_text()) == births
        print('set, displaced-group churn, bounded misses, collection drops, use-after-drop rejection, word shifts and bit counts, '
              'growth, overlapping copies and scalar moves passed', flush=True)


if __name__ == '__main__':
    main()
