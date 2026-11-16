"""Represent exact integers in public JSON delivered to JavaScript clients."""
SAFE_INTEGER = 2**53 - 1


def encode(value):
    if type(value) is int:
        return str(value) if not -SAFE_INTEGER <= value <= SAFE_INTEGER else value
    if isinstance(value, dict):
        return {key: encode(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [encode(item) for item in value]
    return value
