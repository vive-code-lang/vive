"""Replay Shahzad's independent histories and negative cases through normal package entry points."""
import ctypes
import json

from check import ROOT, invoke, replay

ORACLE = ROOT/'surface/tests/package-interop/independent'
WORD = ctypes.c_uint64


def module(name, *, interface=None, core=(), surface=()):
    row = f'[[module]]\nname={json.dumps(name)}\n'
    if interface:
        row += 'interface='+json.dumps(interface)+'\n'
    return row+'core='+json.dumps(core)+'\nsurface='+json.dumps(surface)+'\n'


def observe(pkg, cache, native, name, inputs, expected, sentinels):
    ref = invoke(pkg, cache, 'run', '--entry', name, '--inputs', *map(str,inputs))
    words = expected if expected is not None else []
    assert ref == dict(status='ok' if expected is not None else 'err',
                       result=(words[0] if len(words)==1 else expected)), (name,inputs,ref)
    native.argtypes = [WORD]*len(inputs)+[ctypes.POINTER(WORD)]*len(sentinels)
    native.restype = ctypes.c_bool
    out = [WORD(987654321+i) for i in range(len(sentinels))]
    assert native(*inputs,*(ctypes.byref(x) for x in out)) == (expected is not None)
    assert [x.value for x in out] == sentinels,(name,inputs)


if __name__ == "__main__":
    replay(__file__)
