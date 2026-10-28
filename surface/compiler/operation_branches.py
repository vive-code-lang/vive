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


class BranchPlanError(ValueError):
    def __init__(self, message, edge=None, action_index=None):
        self.edge, self.action_index = edge, action_index
        location = f'{edge} action {action_index}: ' if action_index is not None else f'{edge}: ' if edge else ''
        super().__init__(location + message)


def word(value):
    if type(value) is not int or not 0 <= value < 2**64:
        raise ValueError('an internal word must be an exact unsigned Core literal')
    return value


def derive(specialized, arms):
    """Derive complete private exits without discarding unreturned obligations."""
    edge, action_index = None, None

    def reject(message):
        raise BranchPlanError(message, edge, action_index)

    def checked_word(value):
        try:
            return word(value)
        except ValueError as error:
            reject(str(error))

    if not isinstance(arms, dict) or set(arms) != {'ok', 'err'}:
        reject('provide exactly the two ordinary branch arms')
    if any(not isinstance(arm, list) for arm in arms.values()):
        reject('each branch arm must be an action list')
    if sum(map(len, arms.values())) > 256:
        reject('branch plans require at most 256 explicit actions')
    if any(f.core_type == 'word' for f in specialized.boundary.formals):
        reject('bind every provider word before the branch plan')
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
        action_index = None
        for action_index, action in enumerate(arms[edge]):
            if edge in returns:
                reject('no action may follow a branch return')
            if not isinstance(action, dict):
                reject('branch action must have an explicit shape')
            if set(action) == {'set', 'value'}:
                name = action['set']
                if not isinstance(name, str) or not NAME.fullmatch(name):
                    reject('word local requires a valid identifier')
                if name in hidden:
                    reject('word local cannot capture hidden provider operand '+name)
                value = checked_word(action['value'])
                if name not in slots:
                    local_order.append(name)
                slot = slots.setdefault(name, Slot(name, 'word'))
                if slot.core_type != 'word':
                    reject('word initializer cannot replace resource role '+name)
                live.add(slot)
                actions.append(('set', name, value))
            elif set(action) == {'exchange', 'index', 'word', 'refusal'}:
                if not all(isinstance(action[key], str) for key in ('exchange', 'word')):
                    reject('exchange buffer and word roles must be names')
                buffer, scalar = slots.get(action['exchange']), slots.get(action['word'])
                if (buffer not in live or scalar not in live or buffer.core_type != 'buffer<word>'
                        or scalar.core_type != 'word'):
                    reject('exchange requires live word backing '+action['exchange']+' and live word '+action['word'])
                if action['refusal'] != 'continue':
                    reject('this plan supports only an explicit continue-on-refusal policy')
                actions.append(('exchange', buffer.name, checked_word(action['index']), scalar.name))
            elif set(action) == {'drop'}:
                if not isinstance(action['drop'], str):
                    reject('drop role must be a name')
                slot = slots.get(action['drop'])
                if slot not in live or slot.core_type not in ('word', 'buffer<word>'):
                    reject('cannot dispose of '+action['drop']+': requires a live word or word buffer')
                live.remove(slot)
                actions.append(('drop', slot.name))
            elif set(action) == {'return'}:
                names = action['return']
                if not isinstance(names, list) or any(not isinstance(n, str) for n in names):
                    reject('return roles must be a list of names')
                if len(set(names)) != len(names):
                    reject('duplicate return roles: '+', '.join(sorted(n for n in set(names) if names.count(n) > 1)))
                if root.name in names:
                    reject('the exact root '+root.name+' is retained implicitly; omit it from the return list')
                expected = {slot.name for slot in live if slot is not root}
                missing, extra = expected - set(names), set(names) - expected
                if missing or extra or root not in live:
                    reject('return live roles exactly once; missing: '+(', '.join(sorted(missing)) or 'none')+
                           '; unavailable: '+(', '.join(sorted(extra)) or 'none'))
                returns[edge] = (root.name, *names)
                actions.append(('return', edge))
            else:
                reject('unknown branch action or missing explicit refusal policy')
        if edge not in returns:
            action_index = None
            reject('branch needs a complete ordinary return')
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


def emit_private(plan, entry, *, origins=None):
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
            start = len(lines)
            kind, *args = action
            if kind == 'set': lines.append(f'  set {ids[args[0]]} {args[1]}')
            elif kind == 'drop': lines.append('  drop '+ids[args[0]])
            elif kind == 'exchange':
                label = f'exchange_{edge}_{index}'
                lines.extend([f'  buffer.exchange {ids[args[0]]} {args[1]} {ids[args[2]]} -> {label} {label}', label+':'])
            else: lines.append('  return '+edge)
            if origins is not None:
                origins.update({line: (edge, index) for line in range(start+1, len(lines)+1)})
    lines.append('end')
    if origins is not None:
        for line in range(1, len(lines)+1): origins.setdefault(line, None)
    return '\n'.join(lines+[''])
