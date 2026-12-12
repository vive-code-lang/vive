"""Strict JSON decoding for saved provider receipts."""
import json


def unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError('duplicate JSON key')
    return obj


def invalid_constant(_):
    raise ValueError('nonfinite JSON constant')


def decode(raw, *, parse_float=float):
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=invalid_constant,
                      parse_float=parse_float)
