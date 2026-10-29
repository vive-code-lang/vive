"""Offline reversible JSON rows; no public context protocol or default facts."""
from math import isfinite

LEGEND = ('v=1 contains ordered columns and value. {"@":i,"rows":[...]} is an array of objects: '
          'zip every row with columns[i], recursively decoding cells. {"@":null,"pairs":[[key,value],...]} '
          'escapes an ordinary object containing @. Other arrays and objects retain their structure. '
          'Preserve key/list order, missing versus null and all unknown fields. No default facts.')


def primitive(value):
    if value is None or type(value) in (str, bool, int): return value
    if type(value) is float and isfinite(value): return value
    raise ValueError('expected a finite JSON value')


def pack(value):
    columns, indices = [], {}

    def visit(item):
        if type(item) is list:
            if len(item) >= 2 and all(type(row) is dict and '@' not in row for row in item):
                keys = tuple(item[0])
                if all(tuple(row) == keys for row in item):
                    if not all(type(key) is str for key in keys): raise ValueError('object keys must be strings')
                    if keys not in indices:
                        indices[keys] = len(columns); columns.append(list(keys))
                    return {'@': indices[keys], 'rows': [[visit(row[key]) for key in keys] for row in item]}
            return [visit(child) for child in item]
        if type(item) is dict:
            if not all(type(key) is str for key in item): raise ValueError('object keys must be strings')
            if '@' in item: return {'@': None, 'pairs': [[key, visit(child)] for key, child in item.items()]}
            return {key: visit(child) for key, child in item.items()}
        return primitive(item)

    encoded = visit(value)
    return {'v': 1, 'columns': columns, 'value': encoded}


def unpack(envelope):
    if type(envelope) is not dict or set(envelope) != {'v', 'columns', 'value'}:
        raise ValueError('expected complete row envelope')
    if type(envelope['v']) is not int or envelope['v'] != 1 or type(envelope['columns']) is not list:
        raise ValueError('unsupported row envelope')
    columns = envelope['columns']
    for keys in columns:
        if type(keys) is not list or not all(type(key) is str for key in keys) or len(set(keys)) != len(keys):
            raise ValueError('invalid ordered columns')

    def visit(item):
        if type(item) is list: return [visit(child) for child in item]
        if type(item) is dict:
            if not all(type(key) is str for key in item): raise ValueError('object keys must be strings')
            if '@' not in item: return {key: visit(child) for key, child in item.items()}
            index = item['@']
            if index is None:
                if set(item) != {'@', 'pairs'} or type(item['pairs']) is not list:
                    raise ValueError('invalid escaped object')
                result = {}
                for pair in item['pairs']:
                    if type(pair) is not list or len(pair) != 2 or type(pair[0]) is not str or pair[0] in result:
                        raise ValueError('invalid escaped pair')
                    result[pair[0]] = visit(pair[1])
                return result
            if type(index) is not int or not 0 <= index < len(columns) or set(item) != {'@', 'rows'} or type(item['rows']) is not list:
                raise ValueError('invalid row table')
            keys = columns[index]; result = []
            for row in item['rows']:
                if type(row) is not list or len(row) != len(keys): raise ValueError('row width differs from columns')
                result.append({key: visit(child) for key, child in zip(keys, row, strict=True)})
            return result
        return primitive(item)

    return visit(envelope['value'])
