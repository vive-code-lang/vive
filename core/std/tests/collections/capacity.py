"""Check reservation and oversize refusal for vectors, deques, maps and sets."""
from check import DENY_SEQUENCE_GROWTH, DENY_TABLE_GROWTH, MAX, Trace, check, replay


def capacity(root, name, n):
    t = Trace(root, name, capacity=n)
    t.call(name + '_len', result=0)
    if n != MAX:
        for i in range(n):
            if name in ('vec', 'seq'):
                t.call('vec_push' if name == 'vec' else 'seq_push_front', value=i)
            elif name == 'map':
                t.call('map_put', key=i, value=i + 1)
            else:
                t.call('set_insert', key=i)
        t.call(name + '_len', result=n)
    return t.source()


def constructors(programs):
    root = programs.work
    for name in ('vec', 'seq', 'map', 'set'):
        flags = DENY_SEQUENCE_GROWTH if name in ('vec', 'seq') else DENY_TABLE_GROWTH
        assert check(programs, name + '-capacity', capacity(root, name, 25), flags) == 1
        assert check(programs, name + '-oversize', capacity(root, name, MAX), status='err') == 0
    print('Capacity constructors accepted 25 inserts without growth and refused oversize requests')


if __name__ == '__main__':
    replay(constructors)
