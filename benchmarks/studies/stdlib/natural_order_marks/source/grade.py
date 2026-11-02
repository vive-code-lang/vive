"""Independent output checks from the original three natural-order fixture helpers."""


def resident_rank(n, shape, tag):
    i=tag-1
    return (i,n-i,(i*11939+17)%23,1,min(i,n-i))[shape]


def image(seed, tags):
    for tag in reversed(tags):
        seed = (seed*33+tag) % (1 << 64)
    return seed


def check_order(case, ids, ok):
    n, cut, side, shape, operation, rank = case
    original = list(range(1, n + 1))
    assert sorted(ids) == original
    first, last = (0, cut) if side == 0 else (cut, n)
    valid = cut <= n and (operation != 7 or rank < last - first)
    assert valid == ok
    if not valid:
        assert ids == original
        return
    assert ids[:first] == original[:first] and ids[last:] == original[last:]
    child = ids[first:last]
    key = lambda tag: resident_rank(n, shape, tag)
    ordered = sorted(original[first:last], key=key)
    if operation == 5:
        assert child == ordered
    elif operation == 6:
        assert list(map(key, child)) == list(map(key, ordered))
    else:
        pivot = key(child[rank])
        assert pivot == key(ordered[rank])
        assert all(key(tag) <= pivot for tag in child[:rank])
        assert all(key(tag) >= pivot for tag in child[rank + 1:])
