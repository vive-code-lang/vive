"""Eligibility for the first synchronous cleanup binding, not a custody checker.

Input is Core's checked public declaration query plus explicit library roles.
Every generated client still needs Core admission. No source syntax or foreign
execution authority is supplied here; error/domain policy remains separate.
"""
from dataclasses import dataclass


class BindingError(ValueError):
    def __init__(self, code, message):
        self.code = code
        super().__init__(message)


def reject(code, message):
    raise BindingError(code, message)


@dataclass(frozen=True)
class BoundCall:
    procedure: str
    formal_order: tuple
    owner: str
    error: str
    value: str | None
    inputs: tuple
    occupancy: tuple

    def actuals(self, values):
        """Order supplied Core slot names; never create/copy/dispose an owner."""
        if set(values) != set(self.formal_order):
            reject('B_SHAPE', f'{self.procedure}: supply exactly the checked formals')
        return tuple(values[name] for name in self.formal_order)


@dataclass(frozen=True)
class CleanupBinding:
    nominal: str
    acquire: BoundCall
    read: BoundCall
    finish: BoundCall


def validate_cleanup(interface, roles):
    """Validate only the bounded call shapes; never infer a finalizer or policy."""
    name = roles['nominal']
    nominal = next((n for n in interface['nominals'] if n['name'] == name), None)
    if nominal is None or nominal['hostOwned'] or nominal['constructible']:
        reject('B_TYPE', 'the first binding requires an opaque ordinary nominal type')
    if nominal['params']:
        reject('B_GENERIC', 'generic nominal bindings require a separate admitted profile')
    # In particular, nominal['resource'] is NOT a disposal/ownership oracle.
    owner_type = {'kind': 'nominal', 'name': name, 'arguments': []}
    procedures = {p['name']: p for p in interface['procedures']}

    def bind(role, custody):
        selection = roles[role]
        required = ('owner', 'error', 'value') if role == 'read' else ('owner', 'error')
        if any(not isinstance(selection.get(key), str) or not selection[key] for key in required):
            reject('B_SLOT', f'{role}: each required role needs an explicit formal name')
        procedure = procedures.get(selection['procedure'])
        if procedure is None:
            reject('B_NAME', f"{role}: procedure {selection['procedure']} is not visible")
        if procedure['params'] or procedure['keyParams'] or procedure['orderParams']:
            reject('B_GENERIC', f'{role}: generic procedure bindings are not admitted')
        slots = {s['name']: s for s in procedure['formals']}
        owner, error = selection['owner'], selection['error']
        value = selection.get('value') if role == 'read' else None
        inputs = tuple(selection.get('inputs', ())) if role == 'acquire' else ()
        selected = (owner, error) + ((value,) if value else ()) + inputs
        if any(slot not in slots for slot in selected):
            reject('B_SLOT', f'{role}: a selected formal is absent')
        if len(set(inputs)) != len(inputs):
            reject('B_SLOT', f'{role}: an input formal is selected twice')
        if set(selected) != set(slots):
            reject('B_SHAPE', f'{role}: every formal must have an explicit role')
        if slots[owner]['ty'] != owner_type or slots[owner]['loanFrom'] is not None:
            reject('B_TYPE', f'{role}: owner must have the exact nominal type {name}')
        for scalar in (error,) + ((value,) if value else ()) + inputs:
            if slots[scalar]['ty'] != {'kind': 'word'} or slots[scalar]['loanFrom'] is not None:
                reject('B_TYPE', f'{role}: scalar roles require words, not owners or loans')
        if tuple(slots[owner][key] for key in ('entry', 'ok', 'err')) != custody:
            reject('B_CUSTODY', f'{role}: owner occupancy does not fit the synchronous policy')
        if slots[error]['entry'] or not slots[error]['err']:
            reject('B_SHAPE', f'{role}: error payload must be produced on error')
        if value and (slots[value]['entry'] or not slots[value]['ok']):
            reject('B_SHAPE', f'{role}: value payload must be produced on success')
        for scalar in inputs:
            if not all(slots[scalar][key] for key in ('entry', 'ok', 'err')):
                reject('B_SHAPE', f'{role}: input words must remain present on both exits')
        # Success/error roles may share a word slot. A known scalar payload may
        # be initialized on the other exit too; it carries no owner obligation.
        return BoundCall(procedure['name'], tuple(slots), owner, error, value, inputs,
            tuple((s['entry'], s['ok'], s['err']) for s in procedure['formals']))

    return CleanupBinding(name, bind('acquire', (False, True, False)),
                          bind('read', (True, True, True)),
                          bind('finish', (True, False, False)))
