"""Literal specialization preserves the complete private operation boundary.

Internal Core-word plan only: this admits no Surface spelling, constructor,
stored closure, host export or new numeric domain. Every hidden word is retained
by the provider on both ordinary exits and disposed of by the wrapper afterward.
"""
from dataclasses import dataclass

from .operation_calls import BoundOperation, Operation, Slot


@dataclass(frozen=True)
class BoundLiterals:
    boundary: BoundOperation
    call: BoundOperation
    initializers: tuple

    def advance(self, live, outcome):
        live = frozenset(live)
        scratch = frozenset(slot for slot, _ in self.initializers)
        if live & scratch:
            raise ValueError('literal scratch slots cannot be caller-owned inputs')
        # Test the public boundary first, including absent outputs and anchors.
        expected = self.boundary.advance(live, outcome)
        observed = self.call.advance(live | scratch, outcome) - scratch
        if observed != expected:
            raise ValueError('literal specialization changed an ordinary exit obligation')
        return observed


@dataclass(frozen=True)
class LiteralOperation:
    operation: Operation
    boundary: Operation
    literals: tuple

    def bind(self, actuals):
        boundary = self.boundary.bind(actuals)
        scratch = {name: Slot('__literal_'+name, 'word') for name, _ in self.literals}
        call = self.operation.bind({**actuals, **scratch})
        return BoundLiterals(boundary, call, tuple((scratch[name], value) for name, value in self.literals))


def specialize(operation, values):
    """Bind only retained word inputs; preserve formal order and both live sets."""
    fields = {field.name: field for field in operation.formals}
    if not set(values) <= set(fields):
        raise ValueError('unknown literal-bound role')
    for name, value in values.items():
        field = fields[name]
        if (field.core_type != 'word' or field.anchor is not None
                or not (field.entry and field.ok and field.err)):
            raise ValueError('literal binding requires a word input retained on both exits')
        if type(value) is not int or not 0 <= value < 2**64:
            raise ValueError('literal binding requires an exact unsigned Core word')
    boundary = Operation(operation.procedure,
        tuple(field for field in operation.formals if field.name not in values), operation.root)
    return LiteralOperation(operation, boundary,
        tuple((field.name, values[field.name]) for field in operation.formals if field.name in values))
