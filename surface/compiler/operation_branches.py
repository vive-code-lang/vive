"""Bounded internal post-call plans; no Surface body syntax or host grant.

Checked operation metadata supplies types and exact roots. This plan tracks a
small set of explicit branch actions; the complete emitted graph still requires
Core admission. Raw word results are not bounded Surface numeric values.
"""
from dataclasses import dataclass

from .operation_calls import Formal, NAME, Operation, Slot
from .operation_literals import LiteralOperation


@dataclass(frozen=True)
class BranchPlan:
    specialized: LiteralOperation
    boundary: Operation
    slots: tuple
    arms: tuple


def word(value):
    if type(value) is not int or not 0 <= value < 2**64:
        raise ValueError('an internal word must be an exact unsigned Core literal')
    return value


def derive(specialized, arms):
    """Derive complete private exits without discarding unreturned obligations."""
    if not isinstance(arms, dict) or set(arms) != {'ok', 'err'}:
        raise ValueError('provide exactly the two ordinary branch arms')
    if any(not isinstance(arm, list) for arm in arms.values()) or sum(map(len, arms.values())) > 256:
        raise ValueError('branch plans require at most 256 explicit actions')
    if any(f.core_type == 'word' for f in specialized.boundary.formals):
        raise ValueError('bind every provider word before the branch plan')
    original = specialized.boundary
    root = Slot(original.root, 'slice<word>')
    slots = {root.name: root}
    for field in original.formals:
        if field.name != root.name:
            slots[field.name] = Slot(field.name, field.core_type, root if field.anchor else None)
    bound = specialized.bind(slots)
    entry = frozenset(slots[name] for name in original.roles('entry'))
    hidden = {name for name, _ in specialized.literals}
    returns, emitted, local_order = {}, [], []
    for edge in ('ok', 'err'):
        live = set(bound.advance(entry, edge))
        actions = []
        for action in arms[edge]:
            if edge in returns:
                raise ValueError('no action may follow a branch return')
            if not isinstance(action, dict):
                raise ValueError('branch action must have an explicit shape')
            if set(action) == {'set', 'value'}:
                name = action['set']
                if not isinstance(name, str) or not NAME.fullmatch(name) or name in hidden:
                    raise ValueError('word locals cannot capture hidden provider operands')
                value = word(action['value'])
                if name not in slots:
                    local_order.append(name)
                slot = slots.setdefault(name, Slot(name, 'word'))
                if slot.core_type != 'word':
                    raise ValueError('a word initializer cannot replace a resource role')
                live.add(slot)
                actions.append(('set', name, value))
            elif set(action) == {'exchange', 'index', 'word', 'refusal'}:
                buffer, scalar = slots.get(action['exchange']), slots.get(action['word'])
                if (buffer not in live or scalar not in live or buffer.core_type != 'buffer<word>'
                        or scalar.core_type != 'word'):
                    raise ValueError('exchange requires live word backing and a live word')
                if action['refusal'] != 'continue':
                    raise ValueError('this plan supports only an explicit continue-on-refusal policy')
                actions.append(('exchange', buffer.name, word(action['index']), scalar.name))
            elif set(action) == {'drop'}:
                slot = slots.get(action['drop'])
                if slot not in live or slot.core_type not in ('word', 'buffer<word>'):
                    raise ValueError('only live words and word buffers have disposal in this plan')
                live.remove(slot)
                actions.append(('drop', slot.name))
            elif set(action) == {'return'}:
                names = action['return']
                if (not isinstance(names, list) or any(not isinstance(n, str) for n in names)
                        or len(set(names)) != len(names) or root.name in names
                        or set(names) != {slot.name for slot in live if slot is not root}
                        or root not in live):
                    raise ValueError('return every remaining role exactly once; retain the exact root')
                returns[edge] = (root.name, *names)
                actions.append(('return', edge))
            else:
                raise ValueError('unknown branch action or missing explicit refusal policy')
        if edge not in returns:
            raise ValueError('every branch needs a complete ordinary return')
        emitted.append((edge, tuple(actions)))
    # Return lists assert live membership, not positional ABI order. Preserve the
    # existing single-word layout while making return-list permutations irrelevant.
    exposed = set(original.roles('entry')) | set(returns['ok']) | set(returns['err'])
    order = tuple(name for name in dict.fromkeys((*original.roles('entry'), *local_order,
                  *(field.name for field in original.formals))) if name in exposed)
    formals = tuple(Formal(name, slots[name].core_type,
        slots[name].anchor.name if slots[name].anchor else None,
        slots[name] in entry, name in returns['ok'], name in returns['err']) for name in order)
    boundary = Operation(original.procedure, formals, root.name)
    return BranchPlan(specialized, boundary, tuple(slots.values()), tuple(emitted))


def emit_private(plan, entry):
    if not isinstance(entry, str) or not NAME.fullmatch(entry):
        raise ValueError('invalid private branch entry name')
    target = 'surface_'+entry
    if target in ('surface_export', plan.specialized.operation.procedure):
        raise ValueError('private branch entry collides with its provider or reserved entry')
    names = [field.name for field in plan.specialized.operation.formals]
    names += [slot.name for slot in plan.slots if slot.name not in names]
    ids = {name: 'a'+str(index) for index, name in enumerate(names)}
    fields = {field.name: field for field in plan.specialized.operation.formals}
    fields.update({slot.name: slot for slot in plan.slots})
    boundary = {field.name: field for field in plan.boundary.formals}
    typed = lambda name: ids[name]+':'+fields[name].core_type
    formals = [ids[f.name]+('' if f.entry else '?')+':'+f.core_type+
               ('@'+ids[f.anchor] if f.anchor else '') for f in plan.boundary.formals]
    roles = lambda edge: ' '.join(ids[name] for name in plan.boundary.roles(edge))
    lines = [f'private proc {target} in {" ".join(formals)} ok {roles("ok")} err {roles("err")}']
    locals_ = [name for name in names if name not in boundary]
    if locals_:
        declarations = []
        for name in locals_:
            anchor = fields[name].anchor
            anchor_name = anchor.name if isinstance(anchor, Slot) else anchor
            declarations.append(typed(name)+('@'+ids[anchor_name] if anchor_name else ''))
        lines.append('  locals '+' '.join(declarations))
    lines.extend(f'  set {ids[name]} {value}' for name, value in plan.specialized.literals)
    actuals = ' '.join(ids[f.name] for f in plan.specialized.operation.formals)
    lines.append(f'  call {plan.specialized.operation.procedure} {actuals} -> branch_ok branch_err')
    for edge, actions in plan.arms:
        lines.append('branch_'+edge+':')
        lines.extend('  drop '+ids[name] for name, _ in plan.specialized.literals)
        for index, action in enumerate(actions):
            kind, *args = action
            if kind == 'set': lines.append(f'  set {ids[args[0]]} {args[1]}')
            elif kind == 'drop': lines.append('  drop '+ids[args[0]])
            elif kind == 'exchange':
                label = f'exchange_{edge}_{index}'
                lines.extend([f'  buffer.exchange {ids[args[0]]} {args[1]} {ids[args[2]]} -> {label} {label}', label+':'])
            else: lines.append('  return '+edge)
    return '\n'.join(lines+['end', ''])
