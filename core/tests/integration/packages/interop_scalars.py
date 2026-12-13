"""Encode variable-width fields in both byte orders through the public SDK."""
import ctypes

from check import ROOT, invoke, run


def scalars(tmp):
    project = ROOT / 'core/std/tests/scalars'
    cache = tmp / 'cache'
    lib = ctypes.CDLL(invoke(project, cache, 'build', '-o', tmp/'scalars.so')['output'])
    word = ctypes.c_uint64
    for order in ('big', 'little'):
        encode = getattr(lib, 'vive_' + order)
        encode.argtypes = [ctypes.c_void_p, ctypes.c_size_t, word, word, ctypes.POINTER(word)]
        encode.restype = ctypes.c_bool
        data = ctypes.create_string_buffer(9)
        result = word()
        for width in range(1, 9):
            data.raw = b'x' * 9
            value = 0xfedcba9876543210 >> (8 * (8-width))
            assert encode(data, 9, width, value, result) and result.value == width
            assert data.raw == value.to_bytes(width, order) + b'x' * (9-width)
        saved = data.raw
        assert encode(data, 9, 2, 65536, result) and result.value == 9
        assert encode(data, 1, 2, 65536, result) and result.value == 0
        assert not encode(data, 9, 0, 1, result)
        assert data.raw == saved

    def reference(entry, *args):
        return invoke(project, cache, 'run', '--entry', entry, '--inputs', *args)

    assert reference('lookup', 'span:3,4,4', '4')['result'] == 1
    assert reference('lookup', 'span:3,4,4', '9')['result'] == 3
    assert reference('subtotal', 'span:99,3,4,99', '1', '3')['result'] == 7
    assert reference('subtotal', 'span:3,4', '2', '1')['status'] == 'err'
    assert reference('flip', 'hex:010203')['mutableBytes'] == [[3, 2, 1]]


if __name__ == "__main__":
    run(scalars)
