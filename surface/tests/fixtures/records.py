"""Observe the scalar native entry shared by the retained record packets."""
import ctypes as c
import os
from pathlib import Path

from core.tests.integration.native_workers import load_workers

CORE = Path(__file__).resolve().parents[3] / 'core'


def check_snapshots(test, path, cases, sentinel):
    for mode in ('-O0', '-O2'):
        lib = load_workers(CORE, os.environ.get('CC', 'clang'), path.parent, path,
                           names=['run'], flags=('-std=c11', mode))
        fn = lib.vive_run
        fn.argtypes = [c.c_uint64, c.c_bool, c.POINTER(c.c_uint64)]
        fn.restype = c.c_bool
        for row in cases:
            with test.subTest(case=row['id'], mode=mode):
                out = c.c_uint64(sentinel)
                ok = fn(*row['inputs'], c.byref(out))
                test.assertEqual(ok, row['expected']['status'] == 'returned')
                test.assertEqual(out.value, row['expected']['physical_output'])
