"""Copyable record boundaries over existing Core word formals.

The factored field offsets reuse logical record schemas instead of repeating
expanded paths. This is an entry layout, not a C application-record layout.
"""
from dataclasses import dataclass

from .model import OutcomeType, RecordType
from .readonly_views import is_readonly_type


def boundary_records(fn):
    # Only record-bearing outcomes retain normalized per-arm leaf layouts.
    return any(isinstance(kind, RecordType) or
               isinstance(kind, OutcomeType) and bool(kind.layouts)
               for kind in (fn.result, *(p.root().name for p in fn.parameter_types)))


def eligible(checked, fn):
    if not boundary_records(fn):
        return False
    kinds = (fn.result, *(p.root().name for p in fn.parameter_types))
    def scalar(kind):
        return isinstance(kind, str) and (kind == 'Bool' or kind in checked.domains)
    if isinstance(fn.result, OutcomeType) and fn.result.layouts:
        if any(not scalar(kind) for kind in kinds[1:]):
            return False  # Producer-only: compound inputs keep their old boundary.
    elif any(not (isinstance(kind, RecordType) or scalar(kind)) for kind in kinds):
        return False
    if (checked.library is not None or checked.externals or checked.resources or
            checked.host_schemas or hasattr(checked, 'operation_profile')):
        return False
    return not any(is_readonly_type(checked, p.root().name)
                   for other in checked.functions.values() for p in other.parameter_types)


@dataclass(frozen=True)
class EntryLayout:
    parameters: tuple  # (logical name, flattened input offset, width)
    result_words: int
    records: tuple  # (canonical name, (field name, relative offset, width) ...)

    @property
    def input_words(self):
        return sum(width for _, _, width in self.parameters)

    @property
    def input_formals(self):
        return tuple(f'v{self.result_words + i}' for i in range(self.input_words))

    @property
    def output_formals(self):
        return tuple(f'v{i}' for i in range(self.result_words))

    def api(self):
        return dict(carrier='word-leaves-v1',
                    parameters=[list(p) for p in self.parameters],
                    result_words=self.result_words,
                    input_formals=list(self.input_formals),
                    output_formals=list(self.output_formals))


def plan(checked, fn):
    if not eligible(checked, fn):
        return None
    parameters, pending, offset = [], [], 0
    for (token, _), value in zip(fn.params, fn.parameter_types):
        kind = value.root().name
        width = kind.width if isinstance(kind, RecordType) else 1
        parameters.append((token.text, offset, width)); offset += width
        if isinstance(kind, RecordType):
            pending.append(kind.name)
    result_words = fn.result.width if isinstance(fn.result, (RecordType, OutcomeType)) else 1
    if isinstance(fn.result, RecordType):
        pending.append(fn.result.name)
    elif isinstance(fn.result, OutcomeType):
        pending.extend(field for _, fields in fn.result.variants() for field in fields
                       if field in checked.records)
    records = {}
    while pending:
        name = pending.pop()
        if name in records:
            continue
        offset, fields = 0, []
        for field, kind in checked.records[name].fields:
            width = checked.records[kind].width if kind in checked.records else 1
            fields.append((field, offset, width)); offset += width
            if kind in checked.records:
                pending.append(kind)
        if offset != checked.records[name].width:
            raise ValueError('record field intervals differ from its checked leaf width')
        records[name] = tuple(fields)
    return EntryLayout(tuple(parameters), result_words, tuple(sorted(records.items())))
