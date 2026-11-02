"""Check native exports against Python byte ordering without timing."""
import argparse
import ctypes as c


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("libraries", nargs="+")
functions = [c.CDLL(path).vive_bench_key_compare for path in parser.parse_args().libraries]
for function in functions:
    function.argtypes = [c.c_void_p, c.c_size_t, c.c_void_p, c.c_size_t, c.POINTER(c.c_uint64)]
    function.restype = c.c_bool


def check(left, right, left_ptr=None, right_ptr=None):
    expected = 1 + (left > right) - (left < right)
    for function in functions:
        order = c.c_uint64(123)
        assert function(left_ptr or c.c_char_p(left or None), len(left),
                        right_ptr or c.c_char_p(right or None), len(right), c.byref(order))
        assert order.value == expected


base = bytes((i * 47 + 131) % 256 for i in range(80))
count = 0
for left_len in range(65):
    for right_len in range(65):
        check(base[:left_len], base[:right_len])
        count += 1
for n in range(1, 65):
    for i in range(n):
        low = base[:i] + b"\x7f" + b"\xff" * (n-i-1)
        high = base[:i] + b"\x80" + b"\0" * (n-i-1)
        check(low, high)
        check(high, low)
        count += 2

storage = c.create_string_buffer(base)
address = c.addressof(storage)
for left, right in [(1, 2), (2, 1), (3, 3), (7, 9), (9, 7)]:
    for n in [0, 1, 7, 8, 9, 15, 16, 17, 32, 40, 63]:
        check(base[left:left+n], base[right:right+n], address+left, address+right)
        count += 1
print(f"{count} byte-order cases matched {len(functions)} exports")
