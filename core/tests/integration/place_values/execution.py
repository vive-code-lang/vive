"""Exercise fields, stored alternatives and byte windows in Reference and C."""
import ctypes as c
import sys

from check import COPIES, CORE, HERE, SOURCE

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.scalar_cases import Probe, check_probes

word = c.c_uint64
view = [c.c_void_p, c.c_size_t]
limit = 2**64 - 1


def fields():
    samples = (0, 1, 42, limit)
    yield Probe('projected', [word], word, [(x, 3) for x in samples])
    for name in ('whole_then_field', 'read_held_field'):
        yield Probe(name, [word], word, [(x, x) for x in samples])
    yield Probe('held', [word, word], word, [
        (tag, x, (x + tag) & limit) for x in samples for tag in (0, 1)])
    yield Probe('projected_discard', [word, word], word, [(42, 1, 43), (42, 0, None)])
    yield Probe('classified', [word], word, [(0, 0), (1, 2), (2, None)])
    yield Probe('staged', [word, word], word, [(9, 0, 2), (9, 1, None)])
    yield Probe('replace_offset', [word], word, [(0, 17), (9, 18), (1 << 63, 1 << 63)])
    yield Probe('release_chain', [word], word, [(9, 9)], native_only=((2048, 2048),))
    yield Probe('query_bin', [word], word, [(1, 17), (2, 1)])


def storage():
    policy = HERE / 'policy.vive'
    yield Probe('distinct', [word, word], word, [(1, 17, 1), (1, 18, 2), (limit, 15, 1)], policy)
    yield Probe('stored_keys', [word, word], word, [(1, 1, 1), (1, 17, 2)], policy)
    yield Probe('copy_rows', [word], word, [(10, 34)], COPIES)
    yield Probe('last_repeated', [word, word], word, [(5, limit, limit)], COPIES)


def rows():
    yield Probe('read_row', [word], word, [(1, 7), (2, 2), (0, None), (3, None), (limit, None)])
    yield Probe('selected_code', [word, word], word, [(0, 0, 13), (1, 0, 17), (1, 1, None), (2, 0, None)])
    yield Probe('saved_code', [word, word], word, [(19, 0, 19), (limit, 0, limit), (11, 1, None)])
    yield Probe('count_lent', [word, word], word, [(0, limit, 0), (4, 0, 4), (2, 1, None)])
    for name in ('choose_lent', 'read_lent', 'lend_copy', 'indexed_lent', 'yielded_copy'):
        yield Probe(name, [word, word], word, [(7, 0, 7), (limit, 1, 20), (20, 1, None), (40, 2, None)])
    yield Probe('projected_lent', [word, word], word, [(0, 1, 11), (0, 2, None), (42, 0, 42), (42, 1, 20)])
    yield Probe('checked_limit', [word, word], word, [(limit, 0, limit), (7, 1, 7), (20, 1, None), (7, 2, None)])
    for name in ('limited', 'limited_frame'):
        yield Probe(name, [word, word], word, [(7, 0, 7), (limit, 0, 20), (7, 1, 20)])
    yield Probe('marked_code', [word, word], word, [(19, 6, 13), (limit, 0, limit), (1, 7, None)])
    yield Probe('read_grid', [word] * 3, word, [
        (0, 0, 1, 88), (0, 1, 1, 5), (1, 1, 1, 88), (2, 1, 2, 7),
        (1, 0, 2, None), (0, 2, 1, None), (2, 0, 0, None), (2, 1, limit, None)])
    yield Probe('prefixes', [word, word], word, [
        (0, 1, 42), (3, 0, 13), (3, 1, 7), (4, 1, 13), (5, 0, None), (3, 2, None)])
    left, right = bytes([11, 0, 0, 0]), bytes([23, 0, 0, 0])
    yield Probe('read_selected', [*view, *view, word], word, [
        (left, right, 0, 11), (left, right, 1, 23), (b'', right, 1, 23),
        (b'', right, 0, 0), (left, right, 2, None), (left, right, limit, None)])
    # The referenceCases client takes byte windows but does not bind u8[].
    yield Probe('assembled', [*view, *view, word], word, [], native_only=(
        (left, right, 0, 23), (left, right, 1, 11),
        (left[:3], right, 0, None), (left, right[:3], 0, None), (left, right, 2, None)))


def windows():
    data = bytes(range(8))
    cases = []
    for length in range(9):
        for start in (0, 1, 4, 7, limit):
            expected = int.from_bytes(data[start:start + 4], 'little') if start + 4 <= length else None
            cases.append((data[:length], start, expected))
    yield Probe('read_field', [*view, word], word, cases)
    yield Probe('read_sized', [*view, word, word], word, [
        (data, 0, 4, 0x03020100), (data, 4, 4, 0x07060504),
        (data, 5, 4, None), (data, 0, 3, None), (data, 0, limit, None)])


if __name__ == '__main__':
    check_probes(SOURCE, [*fields(), *storage(), *rows(), *windows()])
