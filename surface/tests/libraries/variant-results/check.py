"""Replay B-tree replacement and a held ticket across checked arithmetic."""
from pathlib import Path
import ctypes as c
import json
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
NATIVE = CORE / '.lake/build/bin/nativeC'
U = c.c_uint64


def run(*cmd):
    return subprocess.check_output([str(a) for a in cmd], cwd=ROOT, text=True)


def main():
    schema = json.loads(run(ROOT / 'vive', 'api', HERE / 'provider.vive', '--entry', 'issue'))
    types = {t['name']: t for t in schema['nominals']}
    assert set(types) == {'Ticket', 'Delivery'}
    assert not types['Delivery']['constructible']
    with tempfile.TemporaryDirectory() as tmp:
        for source, entry, arity, rows in [
            ('client', 'score', 1, [(0, 0, [1]), (2, 3, [0]), (255, 255, [256])]),
            ('owners', 'unpack', 2, [(0, 10, [0, 11]), (1, 42, [0, 42]), (2, 29, [0, 7]), (1, 255, None)]),
        ]:
            path = HERE / (source + '.vive')
            for a, b, want in rows:
                ref = json.loads(run(ROOT / 'vive', 'run', path, entry, a, b))
                assert ref == {'status': 'err' if want is None else 'ok',
                               'result': want[0] if arity == 1 else want}, (entry, a, b, ref)
            module = Path(tmp) / (source + '.c')
            module.write_text(run(NATIVE, 'export', path, entry, 'vive_result'))
            for opt in ('-O0', '-O2'):
                lib = Path(tmp) / (source + opt + '.so')
                run(os.environ.get('CC', 'clang'), '-std=c11', opt, '-shared', '-fPIC',
                    '-I', CORE / 'runtime', module, '-o', lib)
                fn = c.CDLL(str(lib)).vive_result
                fn.argtypes, fn.restype = [U, U] + [c.POINTER(U)] * arity, c.c_bool
                for a, b, want in rows:
                    outputs = [U(0xfeed) for _ in range(arity)]
                    ok = fn(a, b, *map(c.byref, outputs))
                    assert ok == (want is not None), (entry, a, b, opt)
                    assert [x.value for x in outputs] == (want if ok else [0xfeed] * arity)
    print('Stored variants and selected declaration dependencies passed on Reference and native C.')


if __name__ == '__main__':
    main()
