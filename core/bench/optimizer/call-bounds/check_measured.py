"""Check merge calls that measure an incoming owner or a nonzero-offset span."""
import argparse
from pathlib import Path
import tempfile

from check import MAX, check_programs

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]

ROOT = """proc run in n:word first:word left_width:word right_width:word bias:word result?:word ok = result err =
  locals backing:owner VIEW offset:word size:word i:word word:word
  and offset bias 3
  SIZE
  owner.new backing size else refused
  set i 0
fill:
  lt i size -> set_word start
set_word:
  VALUE
  owner.store backing i word else broken
  add i i 1
  jump fill
start:
  OPEN
  call measured INPUT first left_width right_width result -> success failed
success:
  CLOSE
  drop backing
  return ok
failed:
  CLOSE
  drop backing
refused:
  return err
broken:
  fault
end
"""

REPLACE = """private proc replace in dst:owner ok = err =
  locals fresh:owner
  owner.from fresh 0 else refused
  drop dst
  move fresh dst
  return ok
refused:
  return err
end

"""


def program(storage, replace, seed=17):
    base = (HERE / 'weave.vive').read_text()
    worker, caller = base.split('proc run in', 1)
    body = caller[caller.index('start:\n'):]
    body = body.replace('  drop src\n', '').replace('first_only:\n', '')
    measured = f"""private proc measured in src:{storage} first:word left_width:word right_width:word result?:word ok = result err =
  locals dst:owner n:word capacity:word i:word word:word middle:word stop:word room:word poison:word
  {storage}.len n src
  owner.new dst n else refused
"""
    if replace:
        measured += '  call replace dst -> start start\n'
    root = ROOT
    if storage == 'span':
        worker = worker.replace('src:owner', 'src:span').replace('owner.load word src', 'span.load word src')
        root = root.replace('VIEW', 'view:span').replace('SIZE', 'add size n offset').replace('VALUE', 'add word i 17')
        root = root.replace('OPEN', 'span.open view backing offset n else broken').replace('INPUT', 'view').replace('CLOSE', 'drop view')
    else:
        root = root.replace('VIEW ', '').replace('SIZE', 'set size n').replace('VALUE', 'add word i offset\n  add word word 17')
        root = root.replace('  OPEN\n', '').replace('INPUT', 'backing').replace('  CLOSE\n', '')
    return worker + (REPLACE if replace else '') + measured + body + '\n' + root.replace(' 17\n', f' {seed}\n')


def oracle(replace, n, first, w, u, bias):
    src = list(range(17 + (bias & 3), 17 + (bias & 3) + n))
    dst = [0] * (1 if replace else n)
    mid = first
    ok = True
    if first < n:
        mid = first + min(w, n - first)
        end = mid + min(u, n - mid)
        left, right = src[first:mid], src[mid:end]
        count = min(len(left), len(right))
        woven = [x for pair in zip(left, right) for x in pair] + left[count:] + right[count:]
        for i, word in enumerate(woven, first):
            if i >= len(dst):
                ok = False
                break
            dst[i] = word
    digest = (33 * int(ok) + mid) & MAX
    for value in dst:
        digest = (33 * digest + value) & MAX
    return digest


def check(compiler):
    programs = ((storage + ('-replaced' if replace else ''), program(storage, replace))
                for storage in ('owner', 'span') for replace in (False, True))
    with tempfile.TemporaryDirectory() as temp:
        total, raw = check_programs(compiler, Path(temp), programs,
                                    lambda name, *args: oracle(name.endswith('-replaced'), *args))
    print(f'{total} native and {raw} reference calls preserve measured and replaced owner/span outcomes')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compiler', type=Path, default=CORE / '.lake/build/bin/nativeC')
    check(p.parse_args().compiler.resolve())
