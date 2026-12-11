"""Lossless pooling for word-call reports. Each study owns its schema and oracle."""
from copy import deepcopy
from dataclasses import dataclass
import json


@dataclass(frozen=True)
class ReceiptFormat:
    name: str
    fields: dict[str, tuple[str, ...]]

    def view(self, data):
        """Resolve row references for read-only use without copying the observations."""
        if 'format' not in data:
            return data
        result = dict(data)
        version = result.pop('format')
        assert version == self.name
        pools = result.pop('receipt_pools')
        for section, names in self.fields.items():
            result[section] = [dict(row) for row in data[section]]
            for row in result[section]:
                for name in names:
                    key = name + '_receipt'
                    if key in row:
                        index = row.pop(key)
                        assert type(index) is int and 0 <= index < len(pools[name])
                        row[name] = pools[name][index]
        return result

    def expand(self, data):
        """Give each row its own mutable copy, even when rows share a receipt."""
        return {key: [deepcopy(row) for row in value] if key in self.fields else deepcopy(value)
                for key, value in self.view(data).items()}

    def archive(self, data):
        pools = {name: [] for names in self.fields.values() for name in names}
        result = dict(data, format=self.name, receipt_pools=pools)
        keys = {name: {} for name in pools}
        for section, names in self.fields.items():
            result[section] = [dict(row) for row in data[section]]
            for row in result[section]:
                for name in names:
                    if name in row:
                        value = row.pop(name)
                        key = json.dumps(value, sort_keys=True, separators=(',', ':'))
                        if key not in keys[name]:
                            keys[name][key] = len(pools[name])
                            pools[name].append(value)
                        row[name + '_receipt'] = keys[name][key]
        assert self.view(result) == data
        return deepcopy(result)


def _lines(fields, indent='  '):
    for i, (name, value) in enumerate(fields.items()):
        prefix = indent + json.dumps(name) + ': '
        comma = ',' if i + 1 < len(fields) else ''
        if isinstance(value, list):
            yield prefix + '['
            for j, row in enumerate(value):
                suffix = ',' if j + 1 < len(value) else ''
                yield indent + '  ' + json.dumps(row, separators=(',', ':')) + suffix
            yield indent + ']' + comma
        elif name == 'receipt_pools':
            yield prefix + '{'
            yield from _lines(value, indent + '  ')
            yield indent + '}' + comma
        else:
            yield prefix + json.dumps(value) + comma


def write_receipts(path, encoded):
    """Write standard JSON with one row or pooled value per line."""
    path.write_text('\n'.join(['{', *_lines(encoded), '}']) + '\n')
    assert json.loads(path.read_text()) == encoded
