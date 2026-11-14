"""Exact public Surface JSON integers; internal/Core values remain Python ints."""
import re

from .model import fail

SAFE_INTEGER = 2**53 - 1
MAX_INTEGER = 2**64 - 1


def encode(value):
    if type(value) is int:
        return str(value) if not -SAFE_INTEGER <= value <= SAFE_INTEGER else value
    if isinstance(value, dict):
        return {key: encode(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [encode(item) for item in value]
    return value


def decode_inputs(values, token):
    result = []
    for value in values:
        if type(value) is bool or (type(value) is int and -SAFE_INTEGER <= value <= SAFE_INTEGER):
            result.append(value)
            continue
        if (isinstance(value, str) and len(value) <= 20 and
                re.fullmatch(r'-?[1-9][0-9]*', value)):
            number = int(value)
            if (SAFE_INTEGER < number <= MAX_INTEGER or
                    -(1 << 63) <= number < -SAFE_INTEGER):
                result.append(number)
                continue
        fail('S_INPUT', 'JSON inputs require safe integer numbers, Bool, or canonical large decimal strings', token)
    return result
