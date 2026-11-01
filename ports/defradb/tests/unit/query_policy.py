"""Independent expected outcomes for bounded and backward query pages."""
MAX = 2**64 - 1


def limit(frame):
    bounded, count, offset, row, returned = frame
    if bounded and returned >= count:
        return 0
    return 1 if ((row + 1) & MAX) <= offset else 2


def backward(frame):
    populated, state, indexed, count = frame
    if not populated:
        return 0 if indexed else 1
    if state == 1:
        return 3
    if state == 0:
        return 2 if count else 3
    return None
