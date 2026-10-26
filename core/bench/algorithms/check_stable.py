"""Verify stable tie order, original payloads and allocation refusal before permutation."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile

from measure import CORE, HERE, MASK, digest


def main(bins, sanitize):
    cc = os.environ.get('CC', 'clang')
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        src = HERE/'stable.vive'
        unit = subprocess.check_output([bins/'nativeC', 'export', src, 'stable_run', 'vive_stable'])
        (tmp/'unit.c').write_bytes(unit)
        flags = [cc, '-O2', '-std=c11', '-I', CORE/'runtime', '-I', tmp]
        subprocess.run([*flags, '-shared', '-fPIC', HERE/'stable_audit.c', '-o', tmp/'stable.so'], check=True)
        call = ctypes.CDLL(str(tmp/'stable.so')).stable_trace
        word = ctypes.c_uint64
        ptr = ctypes.POINTER(word)
        call.argtypes = [word, word, ctypes.c_size_t, ptr, ptr]
        call.restype = ctypes.c_bool
        def invoke(n, mode, deny=MASK):
            out = word(MASK)
            ids = (word*(n+1))(*([MASK]*(n+1)))
            success = call(n, mode, deny, ctypes.byref(out), ids)
            return success, out.value, [i for i in ids if i != MASK]
        def ref(n, mode, extra=()):
            return json.loads(subprocess.check_output([bins/'nativeC', 'reference', src, 'stable_run', str(n), str(mode),
                                                       '--fuel', '3000000', *extra]))
        for n in (*range(71), 127, 128, 129):
            for mode in range(4):
                def rank(i):
                    return ((i*2654435761 & MASK) >> 8 & 63, i >> 3, (n-i-1) >> 3, 0)[mode]
                order = list(reversed(sorted(range(n), key=rank)))
                assert invoke(n, mode) == (True, digest('stable',n,mode), order), (n,mode)
                if n in (0, 1, 5, 9, 17, 32):
                    assert ref(n,mode) == dict(status='ok',result=digest('stable',n,mode))
        n = 17
        for attempt in range(n+3):
            ok, d, ids = invoke(n, 0, attempt)
            expected = None
            if attempt <= n:  # part of the initial construction
                assert not ok and d == MASK and ids == list(reversed(range(max(0, attempt-1))))
            else:             # one of the two sort scratch arrays
                expected = 0
                for i in reversed(range(n)):
                    for value in (((i*2654435761)&MASK) >> 8 & 63, i, i ^ 90):
                        expected = (expected*33+value)&MASK
                assert ok and d == expected and ids == list(reversed(range(n)))
            assert ref(n,0,['--deny-allocation',str(attempt)]) == dict(status='ok' if ok else 'err',result=expected)
        assert invoke(n,1,n+1) == invoke(n,1)  # the sorted fast path needs no scratch
        if sanitize:
            exe = tmp/'sanitize'
            subprocess.run([*flags,'-DSTABLE_STANDALONE','-fsanitize=address,undefined','-fno-omit-frame-pointer',
                            HERE/'stable_audit.c','-o',exe],check=True)
            subprocess.run([exe],check=True)
        print('296 stable owning sorts match every payload identity and release order; all 20 allocation denials preserve custody')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin-dir', type=Path, default=CORE/'.lake/build/bin')
    parser.add_argument('--sanitize', action='store_true')
    args = parser.parse_args()
    main(args.bin_dir.resolve(),args.sanitize)
