"""Compare clamped interleaves, bypasses, partial stores and returned owners with a Python model."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
MAX = 2**64 - 1

EXCHANGE = """proc exchange in src:owner dst:owner choose:word ok = err =
  locals tmp:owner odd:word
  move src tmp
  move dst src
  move tmp dst
  and odd choose 1
  eq odd 0 -> done refused
done:
  return ok
refused:
  return err
end

"""


def right_width(src, slot):
    return src.replace('select.lt stop', f'select.lt {slot}').replace('add stop middle stop', f'add stop middle {slot}')


def variants():
    base = (HERE / 'weave.vive').read_text()
    yield 'base', base
    yield 'overwrite-first', right_width(base, 'first')
    yield 'short', base.replace('owner.new dst n', 'owner.new dst capacity')
    yield 'max', base.replace('left_width room left_width room', 'left_width room room left_width')
    yield 'bypass', base.replace('lt first n -> cuts empty', 'set room 0\n  lt first n -> dispatch empty\n'
                                 'dispatch:\n  eq left_width 1 -> pick cuts').replace('  select.lt middle', 'pick:\n  select.lt middle')
    yield 'swap', base.replace('proc weave', EXCHANGE + 'proc weave').replace('  set right middle',
        '  call exchange src dst poison -> setup setup\nsetup:\n  set right middle').replace('set poison 0', 'set poison left_width')


def weave_into(src, dst, first, mid, stop):
    left, right, out = first, mid, first
    while left < mid or right < stop:
        take_left = left < mid and (right >= stop or ((left - first) & MAX) <= ((right - mid) & MAX))
        index = left if take_left else right
        if index >= len(src) or out >= len(dst):
            return False
        dst[out] = src[index]
        left += take_left
        right += not take_left
        out += 1
    return True


def expected(variant, n, first, w, u, capacity):
    src = list(range(17, n + 17))
    dst = [0] * (capacity if variant == 'short' else n)
    ok, mid = True, first
    if first < n:
        room = 0 if variant == 'bypass' and w == 1 else n - first
        mid = (first + (max(w, room) if variant == 'max' else min(w, room))) & MAX
        stop = (mid + min(u, (n - mid) & MAX)) & MAX
        if variant == 'overwrite-first':
            first = stop - mid
        if variant == 'swap':
            src, dst = dst, src
        ok = weave_into(src, dst, first, mid, stop)
    result = (int(ok) * 33 + mid) & MAX
    for value in dst:
        result = (result * 33 + value) & MAX
    return result


def inputs():
    for n in (0, 1, 3, 7, 17):
        for first in {0, n // 2, n, MAX}:
            for w, u in ((0, 0), (1, 2), (2, 1), (n, n), (MAX, 1), (1, MAX), (MAX, MAX)):
                for cap in {0, n // 2, n, n + 1}:
                    yield n, first, w, u, cap
    rng = random.Random(71359)
    for _ in range(240):
        yield tuple(rng.choice((rng.randrange(22), MAX)) if j in (1, 2, 3) else rng.randrange(22)
                    for j in range(5))


def check_foreign_symbol(compiler, root):
    fixture = (HERE / 'weave.vive').read_text()
    # The second clamp leaves its selected width in a temporary.
    fixture = right_width(fixture, 'room')
    fixture = fixture.replace('proc weave', 'extern c proc observe = '
                              'HOST_SYMBOL in x:word ok = err =\nproc weave')
    fixture = fixture.replace('  set poison 0', '  set poison 0\n  call observe poison -> next next\nnext:')
    src = root / 'foreign.vive'

    def export(body, symbol):
        src.write_text(body.replace('HOST_SYMBOL', symbol))
        return subprocess.run([compiler, 'export', src, 'run', 'vive_weave', '--trust-foreign-module', src],
                              text=True, capture_output=True)

    ordinary = export(fixture, 'host_observe')
    ordinary.check_returncode()
    symbol, = re.findall(r'if \((vv_rt_p_\d+_full)\(', ordinary.stdout)
    colliding = export(fixture, symbol)
    assert colliding.returncode and f"foreign C symbol '{symbol}' is reserved" in colliding.stderr, colliding.stderr

    # A host name outside the runtime namespace works with both worker plans.
    symbol = symbol.replace("vv_rt_", "vv_", 1)
    export(fixture, symbol).check_returncode()

    short = fixture.replace('owner.new dst n', 'owner.new dst capacity')
    available = export(short, symbol)
    available.check_returncode()
    unit, lib = root / 'foreign.c', root / 'foreign.so'
    unit.write_text(available.stdout + f'\nunsigned seen;\nbool {symbol}(uint64_t x) {{ ++seen; return x == 0; }}\n')
    subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-fPIC', '-shared', '-I', CORE / 'runtime',
                    unit, '-o', lib], check=True)
    host = ctypes.CDLL(str(lib))
    word = ctypes.c_uint64
    host.vive_weave.argtypes = [word] * 5 + [ctypes.POINTER(word)]
    host.vive_weave.restype = ctypes.c_bool
    args, result = (7, 1, 3, 3, 4), word(MAX)
    assert host.vive_weave(*args, ctypes.byref(result))
    assert result.value == expected('short', *args) and ctypes.c_uint.in_dll(host, 'seen').value == 1


def check_programs(compiler, root, programs, oracle):
    count = raw = 0
    word = ctypes.c_uint64
    for variant, text in programs:
        src, c, so = (root / (variant + ext) for ext in ('.vive', '.c', '.so'))
        src.write_text(text)
        c.write_bytes(subprocess.check_output([compiler, 'export', src, 'run', 'vive_weave']))
        subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-shared', '-fPIC', '-I', CORE / 'runtime', c, '-o', so],
                       check=True)
        run = ctypes.CDLL(str(so)).vive_weave
        run.argtypes = [word] * 5 + [ctypes.POINTER(word)]
        run.restype = ctypes.c_bool
        for i, args in enumerate(inputs()):
            want = oracle(variant, *args)
            result = word(MAX)
            assert run(*args, ctypes.byref(result)) and result.value == want, (variant, args, want, result.value)
            count += 1
            if i % 17 == 0:
                report = json.loads(subprocess.check_output([compiler, 'reference', src, 'run', *map(str, args)]))
                assert report == {'status': 'ok', 'result': want}, (variant, args, report, want)
                raw += 1
    return count, raw


def check(compiler):
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        check_foreign_symbol(compiler, root)
        count, raw = check_programs(compiler, root, variants(), expected)
    print(f'{count} native calls and {raw} interpreter calls match the independent model; '
          'private worker placement preserves the host symbol')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compiler', type=Path, default=CORE / '.lake/build/bin/nativeC')
    check(p.parse_args().compiler.resolve())
