"""Resolve generic, mapped and foreign procedures across a cyclic pair of imports."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

CORE = Path(__file__).resolve().parents[2]
BIN = CORE / '.lake/build/bin'


def module(peer, name, value, private):
    visibility = '' if private else 'pub '
    return f"""import "{peer}.vive"
extern c proc raw = host_{name} in out?:word ok out err -

proc worker<T> in n:word token:T out?:word ok = out err =
  locals next:word
  eq n 0 else again
  set out {value}
  return ok
again:
  sub next n 1
  call worker<T> next token out ?
  return ok
end

{visibility}proc preference in out?:word ok out err -
  set out {value}
  return ok
end

table delta u8
  {value}
end

pub proc {name} in n:word token:word out?:word ok = out err =
  locals first:word second:word index:word
  call worker<word> n token first ?
  call preference second ?
  set index 0
  call delta index ?
  add out first second
  add out out index
  return ok
end

proc transform in x:word ok = err =
  add x x {value}
  return ok
end
pub map {name}_map u8 u8 transform

pub proc {name}_host in out?:word ok out err -
  call raw out ?
  return ok
end
"""


ROOT = """pub import "left.vive" (left, left_host, left_map)
pub import "right.vive" (right, right_host, right_map, preference)
pub proc sum in n:word out?:word ok = out err =
  locals token:word a:word b:word visible:word
  set token 0
  call left n token a ?
  call right n token b ?
  call preference visible ?
  add out a b
  add out out visible
  return ok
end
pub proc hosts in out?:word ok out err -
  locals a:word b:word
  call left_host a ?
  call right_host b ?
  add out a b
  return ok
end
"""

HOST = """#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool host_left(uint64_t *out) { *out = 100; return true; }
bool host_right(uint64_t *out) { *out = 5; return true; }
bool vive_sum(uint64_t, uint64_t *);
bool vive_hosts(uint64_t *);
bool vive_left_map(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *);
bool vive_right_map(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *);
int main(void) {
    uint64_t out = 0;
    uint8_t src = 1, a = 0, b = 0;
    return !(vive_sum(3,&out) && out == 34 && vive_hosts(&out) && out == 105 &&
             vive_left_map(&src,1,&a,1,&out) && a == 3 &&
             vive_right_map(&src,1,&b,1,&out) && b == 8);
}
"""


def check():
    with TemporaryDirectory(prefix='vive-private-procs-') as tmp:
        work = Path(tmp)
        left, right = (work / f'{name}.vive' for name in ('left', 'right'))
        left.write_text(module('right', 'left', 2, True))
        right.write_text(module('left', 'right', 7, False))
        root = work / 'root.vive'
        root.write_text(ROOT)

        def refused(argv, message):
            run = subprocess.run(argv, capture_output=True)
            assert run.returncode == 1 and message.encode() in run.stderr, run.stderr

        assert b'"result":34' in subprocess.check_output([BIN / 'vive', 'run', root, 'sum', '3'])
        exports = []
        for name in ('sum', 'hosts', 'left_map', 'right_map'):
            argv = [BIN / 'nativeC', 'export', root, name, f'vive_{name}']
            if name == 'hosts':
                for granted, missing in [(left, 'host_right'), (right, 'host_left')]:
                    refused([*argv, '--trust-foreign-module', granted], f"foreign symbol '{missing}' requires host trust")
                argv += ['--trust-foreign-module', left, '--trust-foreign-module', right]
            exported = work / (name + '.c')
            exported.write_bytes(subprocess.check_output(argv))
            exports.append(exported)
        host = work / 'host.c'
        host.write_text(HOST)
        exe = work / 'check'
        subprocess.run([os.getenv('CC', 'cc'), '-std=c11', '-I', CORE / 'runtime', *exports, host, '-o', exe], check=True)
        subprocess.run([exe], check=True)

        root.write_text(ROOT.replace('call preference visible ?', 'call worker<word> n token visible ?'))
        refused([BIN / 'vive', 'check', root], "procedure 'worker' is private to its module")
        root.write_text(ROOT.replace('call preference visible ?', 'call raw visible ?'))
        refused([BIN / 'vive', 'check', root], "procedure 'raw' is private to its module")
        root.write_text(ROOT + '\npub proc preference in out?:word ok out err -\n  set out 1\n  return ok\nend\n')
        refused([BIN / 'vive', 'check', root], "import selection 'preference' conflicts with a local declaration")
        root.write_text(ROOT)
        left.write_text(left.read_text() + '\nproc raw in out?:word ok out err -\n  set out 0\n  return ok\nend\n')
        refused([BIN / 'vive', 'check', root], "duplicate procedure 'raw'")

        # Equal public aliases can hide distinct private types.
        for provider in (left, right):
            provider.write_text("record Token derive copy forget\npub type Handle = Token\n"
                                "pub fn use(t:Handle):word => 1\n")
        root.write_text('import "left.vive", "right.vive"\n'
                        'pub fn test(t:left.Handle):word => right.use(t)?\n')
        refused([BIN / 'vive', 'check', root], f"expected {right}::Token, found {left}::Token")
    print('Scoped private calls, recursion, maps, native grants and duplicate-name rejections passed.')


if __name__ == '__main__':
    check()
