"""Check hash maps and sets across collisions, deletion, growth and refusal."""
import random

from check import DENY_TABLE_GROWTH, HERE, MAX, Trace, check, growth, replay


def mix(x):
    x = ((x ^ (x >> 30)) * 13787848793156543929) & MAX
    x = ((x ^ (x >> 27)) * 10723151780598845931) & MAX
    return x ^ (x >> 31)


def mapping(root, refuse=False):
    t = Trace(root, 'map')
    model = {}

    def put(k, v, ok=True):
        t.call('map_put', key=k, value=v, expect=ok)
        if ok:
            model[k] = v

    def get(k):
        t.call('map_get', key=k, expect=k in model, result=model.get(k))

    def erase(k):
        t.call('map_erase', key=k, expect=k in model, result=model.pop(k, None))

    # These mixed keys share low bits even after the map grows.
    a, b, c, d = [k for k in range(1, 200) if mix(k) & 7 == 7][:4]
    for k in (0, a, b, c, d, MAX):
        put(k, MAX if k == 0 else (k * 123) & MAX)
    for k in (a, c, b):
        erase(k)
        for left in model:
            get(left)
        put(k, k)
    put(0, 0)
    put(MAX, MAX)
    put(12345, 19, not refuse)
    if not refuse:
        rng = random.Random(32)
        for i in range(45):
            k = rng.randrange(1, 45)
            put(k, rng.getrandbits(64))
            if i % 4 == 0:
                erase(rng.randrange(1, 45))
    get(0)
    get(MAX)
    get(12345)
    get(100000)
    erase(100000)
    t.call('map_len', result=len(model))
    for k in list(model):
        erase(k)
    erase(0)
    t.call('map_len', result=0)
    put(0, MAX)
    get(0)
    return t.source()


def membership(root):
    t = Trace(root, 'set')
    for k in [0, 1, 1, MAX, 3, 4, 9, 17, 65]:
        t.call('set_insert', key=k)
    t.call('set_len', result=8)
    for k in [0, MAX, 17]:
        t.call('set_contains', key=k, result=1)
        t.call('set_erase', key=k, result=1)
        t.call('set_contains', key=k, expect=False)
    t.call('set_len', result=5)
    return t.source()


def group_churn(root):
    # Group seven fills, then displaces entries across the wrap into groups zero and one.
    t = Trace(root, 'map', capacity=40)
    keys = [k for k in range(1, 500) if mix(k) & 7 == 7][:28]
    model = {k: MAX - k for k in keys[:22]}
    for k, v in model.items():
        t.call('map_put', key=k, value=v)
    for k in (keys[1], keys[9], keys[4], keys[16]):
        t.call('map_erase', key=k, result=model.pop(k))
    for k in keys[22:]:
        model[k] = k
        t.call('map_put', key=k, value=k)
    for k in reversed(list(model)):
        t.call('map_get', key=k, result=model[k])
        t.call('map_erase', key=k, result=model.pop(k))
        t.call('map_get', key=k, expect=False)
    t.call('map_len', result=0)
    return t.source()


def full_probe_cycle(root):
    t = Trace(root, 'map', capacity=12)
    even = [k for k in range(1, 100) if mix(k) & 1 == 0][:9]
    odd = [k for k in range(1, 100) if mix(k) & 1 == 1][:9]
    for k in even:
        t.call('map_put', key=k, value=k)
    for k in even[:7]:
        t.call('map_erase', key=k, result=k)
    for k in odd[:8]:
        t.call('map_put', key=k, value=k)
    # Both groups have a positive overflow count, even though both have room.
    t.call('map_get', key=odd[8], expect=False)
    t.call('map_put', key=odd[8], value=MAX)
    t.call('map_get', key=odd[8], result=MAX)
    for k in (even[8], odd[7]):
        t.call('map_erase', key=k, result=k)
    return t.source()


def tables(programs):
    root = programs.work
    assert growth(programs, 'map', mapping(root), mapping(root, refuse=True), DENY_TABLE_GROWTH) > 1
    assert check(programs, 'set', membership(root)) > 1
    assert check(programs, 'group-churn', group_churn(root)) == 1
    assert check(programs, 'full-probe-cycle', full_probe_cycle(root)) == 1
    for name in ('map_update', 'buckets', 'insertion'):
        check(programs, name, (HERE / (name + '.vive')).read_text())
    print('Map and set traces, failed growth and initialization, displaced groups and bounded misses passed')


if __name__ == '__main__':
    replay(tables)
