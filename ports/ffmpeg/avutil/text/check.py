"""Compare both public tokenizer APIs against a pristine libavutil build."""
import argparse
import ctypes as C
import itertools
import random
from pathlib import Path


def api(path):
    lib = C.CDLL(str(path.resolve()))
    lib.av_get_token.argtypes = (C.POINTER(C.c_void_p), C.c_void_p)
    lib.av_get_token.restype = C.c_void_p
    lib.av_strtok.argtypes = (C.c_void_p, C.c_void_p, C.POINTER(C.c_void_p))
    lib.av_strtok.restype = C.c_void_p
    lib.av_free.argtypes = [C.c_void_p]
    lib.av_max_alloc.argtypes = [C.c_size_t]
    return lib


def get(lib, data, terms):
    source = C.create_string_buffer(data)
    address = C.addressof(source)
    cursor = C.c_void_p(address)
    token = lib.av_get_token(C.byref(cursor), terms)
    result = C.string_at(token) if token else None
    lib.av_free(token)
    return result, cursor.value - address, source.raw


def split(lib, data, terms):
    source = C.create_string_buffer(data)
    address = C.addressof(source)
    save = C.c_void_p()
    state = []
    for i in range(len(data) + 2):
        delim = terms[i % len(terms)]
        if isinstance(delim, int):
            delim = address + delim
        token = lib.av_strtok(None if i else address, delim, C.byref(save))
        state.append((token - address if token else None,
                      save.value - address if save.value else None, source.raw))
        if not token:
            return state
    raise ValueError('tokenizer did not finish')


def compare(stock, vive):
    rng = random.Random(1800)
    tokens = [bytes(sequence) for size in range(5) for sequence in
              itertools.product(b"a'\\ \r:|", repeat=size)]
    tokens += [bytes(rng.choice(b"ab'\\ \r\n\t:|\x80\xfd") for _ in range(rng.randrange(80)))
               for _ in range(400)]
    get_calls = 0
    for data, terms in itertools.product(tokens, (b':', b"'\\", b'', b'\r\n', b':\x80\xfd')):
        want, got = (get(lib, data, terms) for lib in (stock, vive))
        if want != got:
            raise ValueError(('av_get_token', data, terms, want, got))
        get_calls += 1
    for lib in (stock, vive):
        lib.av_max_alloc(1)
        try:
            if get(lib, b'abc def', b' ')[:2] != (None, 0):
                raise ValueError('failed initial token allocation modified the cursor')
        finally:
            lib.av_max_alloc(2147483647)
    split_calls = 0
    for data in tokens:
        choices = [(b':',), (b'', b' '), (b'\r\n|:', b"'\""), (0,), (len(data) // 2,)]
        for terms in choices:
            want, got = (split(lib, data, terms) for lib in (stock, vive))
            if want != got:
                raise ValueError(('av_strtok', data, terms, want, got))
            split_calls += 1
    print(f'{get_calls} quoted tokens, {split_calls} destructive token sequences, '
          'and initial allocation refusal match')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('stock', type=Path)
    cli.add_argument('checked', type=Path)
    args = cli.parse_args()
    compare(api(args.stock), api(args.checked))
