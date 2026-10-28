"""Closed result-role replacement; this is not an admitted Surface source form.

The body can access one output-only buffer and its own word locals. Its complement
is an identity continuation, expanded into complete branches before Core admission.
"""
from .operation_branches import derive
from .operation_calls import NAME


def replace_role(specialized, transform):
    if not isinstance(transform, dict) or set(transform) != {'edge', 'role', 'actions'}:
        raise ValueError('select one ordinary edge, role and explicit action body')
    edge, role, actions = (transform[k] for k in ('edge', 'role', 'actions'))
    if edge not in ('ok', 'err') or not isinstance(role, str):
        raise ValueError('select an ordinary result role by name')
    if not isinstance(actions, list) or len(actions) > 255:
        raise ValueError('the selected role requires a bounded action body')
    original = specialized.boundary
    fields = {f.name: f for f in original.formals}
    selected = fields.get(role)
    other = 'err' if edge == 'ok' else 'ok'
    if (selected is None or selected.core_type != 'buffer<word>' or selected.anchor
            or selected.entry or role not in original.roles(edge) or role in original.roles(other)):
        raise ValueError('select an output-only word buffer on exactly one ordinary result')
    reserved = {f.name for f in specialized.operation.formals}
    locals_, expanded, replacement = set(), [], None
    for action in actions:
        if replacement is not None:
            raise ValueError('no action may follow a selected-role return')
        if not isinstance(action, dict):
            raise ValueError('selected-role actions require an explicit shape')
        shape = set(action)
        if shape == {'set', 'value'}:
            name = action['set']
            if not isinstance(name, str) or not NAME.fullmatch(name) or name in reserved:
                raise ValueError('a local cannot shadow any provider role or hidden operand')
            locals_.add(name)
        elif shape == {'exchange', 'index', 'word', 'refusal'}:
            if (action['exchange'] != role or not isinstance(action['word'], str)
                    or action['word'] not in locals_):
                raise ValueError('exchange can access only the selected buffer and local words')
        elif shape == {'drop'}:
            if not isinstance(action['drop'], str) or (action['drop'] != role and action['drop'] not in locals_):
                raise ValueError('the body cannot dispose of an untouched role')
        elif shape == {'return'}:
            replacement = action['return']
            if (not isinstance(replacement, list) or any(not isinstance(n, str) or n not in locals_
                                                       for n in replacement)
                    or len(set(replacement)) != len(replacement)):
                raise ValueError('return distinct local words as the selected role replacement')
            names = []
            for name in original.roles(edge):
                if name == role: names.extend(replacement)
                elif name != original.root: names.append(name)
            action = {'return': names}
        else:
            raise ValueError('unsupported selected-role action or missing refusal policy')
        expanded.append(action)
    if replacement is None:
        raise ValueError('the selected-role body requires a complete replacement return')
    arms = {edge: expanded, other: [{'return': [name for name in original.roles(other)
                                             if name != original.root]}]}
    # Full liveness catches unconsumed backing, use after release and lost locals.
    # The complete derived signature exposes the unchanged complement as well.
    return derive(specialized, arms)
