"""Internal two-exit operation trees, not public Surface syntax or authority.

Names identify stable private frame slots. Calls preserve complete checked roles
and exact anchors; all paths must terminate with a complete outer contract.
The emitted graph still requires Core admission and independent behavior checks.
"""
from dataclasses import dataclass

from .operation_branches import word
from .operation_calls import BoundOperation, Formal, NAME, Operation, Slot, project
from .operation_literals import specialize


class InputPlanError(ValueError):
    """Keep the failing selector index for a source-level diagnostic."""
    def __init__(self, index, message):
        super().__init__(message)
        self.index = index


@dataclass(frozen=True)
class Call:
    bound: BoundOperation
    ok: tuple
    err: tuple


@dataclass(frozen=True)
class TreePlan:
    initial: Operation
    boundary: Operation
    slots: tuple
    ok: tuple
    err: tuple
    result_words: tuple = ()
    literals: tuple = ()


def derive(library, operation, arms, *, result_words=(), local_words_first=False, literals=None,
           extra_inputs=()):
    """Derive a finite private frame from an already freshly checked library."""
    def identifier(name):
        if not isinstance(name, str) or not NAME.fullmatch(name):
            raise ValueError('frame roles and procedures require valid identifiers')
        return name

    initial = project(library, identifier(operation))
    selected = specialize(initial, {} if literals is None else literals)
    hidden = {name for name, _ in selected.literals}
    root = Slot(initial.root, 'slice<word>')
    slots = {root.name: root}
    for formal in initial.formals:
        if formal.name != root.name:
            slots[formal.name] = Slot(formal.name, formal.core_type,
                                     root if formal.anchor else None)
    # Internal lexical-client experiment only. A selector borrows a checked
    # entry type; it does not call the operation or mint the selected resource.
    # Public source elaboration supplies no extra inputs.
    if not isinstance(extra_inputs, (tuple, list)) or len(extra_inputs) + len(slots) > 256:
        raise ValueError('additional inputs require a sequence within 256 frame slots')
    incoming = []
    for index, item in enumerate(extra_inputs):
        try:
            if not isinstance(item, dict) or set(item) != {'name', 'operation', 'formal', 'anchor'}:
                raise ValueError('an additional input requires a name, operation, formal and exact anchor')
            name = identifier(item['name'])
            if name in slots:
                raise ValueError('additional input cannot shadow an existing frame role')
            provider = project(library, identifier(item['operation']))
            selected_formal = [f for f in provider.formals if f.name == identifier(item['formal'])]
            if len(selected_formal) != 1 or not selected_formal[0].entry:
                raise ValueError('additional input must select a checked incoming formal')
            formal = selected_formal[0]
            if formal.name == provider.root:
                raise ValueError('additional slice roots require a separate profile')
            anchor = root if formal.anchor else None
            if item['anchor'] != (root.name if anchor else None):
                raise ValueError('additional input must bind the exact retained root')
            slots[name] = Slot(name, formal.core_type, anchor)
            incoming.append(name)
        except ValueError as error:
            raise InputPlanError(index, str(error)) from error
    if not isinstance(result_words, (tuple, list)):
        raise ValueError('declared word results require an ordered sequence')
    if len(result_words)+len(slots) > 256:
        raise ValueError('operation tree requires at most 256 frame slots')
    result_words = tuple(identifier(name) for name in result_words)
    if len(set(result_words)) != len(result_words) or any(name in slots for name in result_words):
        raise ValueError('declared results must be distinct and cannot shadow provider roles')
    for name in result_words:
        slots[name] = Slot(name, 'word')
    entry = frozenset(slots[name] for name in (*selected.boundary.roles('entry'), *incoming))
    count = 0
    returns, local_order = {}, []

    def declare(name, kind, anchor=None):
        identifier(name)
        if name in hidden:
            raise ValueError('cannot capture hidden provider operand '+name)
        if name not in slots:
            slots[name] = Slot(name, kind, anchor)
        slot = slots[name]
        if slot.core_type != kind or slot.anchor is not anchor:
            raise ValueError(name+': frame type or exact anchor differs')
        if len(slots) > 256:
            raise ValueError('operation tree requires at most 256 frame slots')
        return slot

    def sequence(actions, live, depth):
        nonlocal count
        if depth > 32:
            raise ValueError('operation tree nested call depth must not exceed 32')
        if not isinstance(actions, list) or not actions:
            raise ValueError('every continuation needs an explicit terminal call or return')
        live = set(live)
        emitted = []
        for index, action in enumerate(actions):
            count += 1
            if count > 256:
                raise ValueError('operation tree requires at most 256 actions')
            if not isinstance(action, dict):
                raise ValueError('each action requires an explicit shape')
            terminal = index == len(actions)-1
            if set(action) == {'set', 'value'}:
                value = word(action['value'])
                if action['set'] not in slots:
                    local_order.append(action['set'])
                slot = declare(action['set'], 'word')
                live.add(slot)
                emitted.append(('set', slot.name, value))
            elif set(action) == {'drop'}:
                name = identifier(action['drop'])
                slot = slots.get(name)
                if slot not in live or slot.core_type not in ('word', 'buffer<word>'):
                    raise ValueError('drop requires a live word or word buffer')
                live.remove(slot)
                emitted.append(('drop', name))
            elif set(action) == {'exchange', 'index', 'word', 'refusal'}:
                buffer = slots.get(identifier(action['exchange']))
                scalar = slots.get(identifier(action['word']))
                if (buffer not in live or scalar not in live or buffer.core_type != 'buffer<word>'
                        or scalar.core_type != 'word'):
                    raise ValueError('exchange requires a live word buffer and live word')
                if action['refusal'] != 'continue':
                    raise ValueError('exchange requires an explicit continue-on-refusal policy')
                emitted.append(('exchange', buffer.name, word(action['index']), scalar.name))
            elif set(action) == {'move', 'to'}:
                name, target = identifier(action['move']), identifier(action['to'])
                source, result = slots.get(name), slots.get(target)
                if target not in result_words:
                    raise ValueError('word transfer requires a declared result destination')
                if source not in live or source.core_type != 'word':
                    raise ValueError('word transfer requires a live word source')
                if source is result or result in live:
                    raise ValueError('word transfer requires a distinct vacant result')
                live.remove(source)
                live.add(result)
                emitted.append(('move', name, target))
            elif set(action) == {'return', 'roles'}:
                if not terminal or action['return'] not in ('ok', 'err'):
                    raise ValueError('return must terminate its sequence on an ordinary outer exit')
                names = action['roles']
                if not isinstance(names, list):
                    raise ValueError('return roles require an explicit list')
                for name in names:
                    identifier(name)
                if len(set(names)) != len(names) or root.name in names:
                    raise ValueError('return roles must be unique; the exact root is implicit')
                if root not in live or set(names) != {s.name for s in live if s is not root}:
                    raise ValueError('return must retain every live duty and no unavailable role')
                edge = action['return']
                membership = frozenset(live)
                if edge in returns and returns[edge] != membership:
                    raise ValueError('all leaves of an outer exit require the same live frame')
                returns[edge] = membership
                emitted.append(('return', edge))
            elif set(action) == {'call', 'actuals', 'ok', 'err'}:
                if not terminal:
                    raise ValueError('a nested call terminates its sequence with explicit continuations')
                callee = project(library, identifier(action['call']))
                actuals = action['actuals']
                if not isinstance(actuals, dict) or set(actuals) != {f.name for f in callee.formals}:
                    raise ValueError('bind every checked callee formal exactly once')
                for name in actuals.values():
                    identifier(name)
                if slots.get(actuals[callee.root]) is not root:
                    raise ValueError('nested calls must retain the same exact root')
                binding = {}
                for field in callee.formals:
                    name = actuals[field.name]
                    if field.entry and name not in slots:
                        raise ValueError('cannot invent an incoming role: '+name)
                    binding[field.name] = declare(name, field.core_type, root if field.anchor else None)
                bound = callee.bind(binding)
                # Check both entries before descending; an arm must not influence
                # the other's live state through its shared frame declarations.
                good, bad = bound.advance(live, 'ok'), bound.advance(live, 'err')
                emitted.append(Call(bound, sequence(action['ok'], good, depth+1),
                                    sequence(action['err'], bad, depth+1)))
            else:
                raise ValueError('unknown operation action or incomplete continuations')
        if not isinstance(emitted[-1], Call) and emitted[-1][0] != 'return':
            raise ValueError('every continuation needs an explicit terminal call or return')
        return tuple(emitted)

    if not isinstance(arms, dict) or set(arms) != {'ok', 'err'}:
        raise ValueError('provide both initial ordinary continuations')
    if len(slots) > 256:
        raise ValueError('operation tree requires at most 256 frame slots')
    bound = selected.bind({f.name: slots[f.name] for f in selected.boundary.formals})
    good = sequence(arms['ok'], bound.advance(entry, 'ok'), 0)
    bad = sequence(arms['err'], bound.advance(entry, 'err'), 0)
    if set(returns) != {'ok', 'err'}:
        raise ValueError('the private unit must declare both complete outer exits')
    if any(slots[name] not in returns['ok'] | returns['err'] for name in result_words):
        raise ValueError('every declared result must appear on an outer exit')
    exposed = entry | returns['ok'] | returns['err']
    # Public membership returns put introduced locals before provider outputs.
    # Internal positional controls retain their original frame discovery order.
    order = dict.fromkeys((*initial.roles('entry'), *incoming, *result_words,
                          *(local_order if local_words_first else ()), *slots))
    formals = tuple(Formal(name, slots[name].core_type,
        slots[name].anchor.name if slots[name].anchor else None,
        slots[name] in entry, slots[name] in returns['ok'], slots[name] in returns['err'])
        for name in order if slots[name] in exposed)
    return TreePlan(initial, Operation(initial.procedure, formals, root.name),
                    tuple(slots.values()), good, bad, result_words, selected.literals)


def emit_private(plan, entry, *, origins=None):
    """Flatten the checked tree to ordinary Core calls and explicit labels."""
    if not isinstance(entry, str) or not NAME.fullmatch(entry):
        raise ValueError('invalid private tree entry')
    target = 'surface_'+entry
    if target == 'surface_export':
        raise ValueError('reserved generated entry')
    ids = {slot.name: 'a'+str(index) for index, slot in enumerate(plan.slots)}
    names = {field.name for field in plan.boundary.formals}
    typed = lambda s: s.core_type+('@'+ids[s.anchor.name] if s.anchor else '')
    fields = ' '.join(ids[f.name]+('' if f.entry else '?')+':'+f.core_type+
                      ('@'+ids[f.anchor] if f.anchor else '') for f in plan.boundary.formals)
    roles = lambda edge: ' '.join(ids[name] for name in plan.boundary.roles(edge))
    lines = []

    def append(line, path=()):
        lines.append(line)
        if origins is not None: origins[len(lines)] = path

    append(f'private proc {target} in {fields} ok {roles("ok")} err {roles("err")}')
    locals_ = [ids[s.name]+':'+typed(s) for s in plan.slots if s.name not in names]
    if locals_:
        append('  locals '+' '.join(locals_))
    for name, value in plan.literals:
        append(f'  set {ids[name]} {value}')
    counter = 0

    def emit_call(procedure, actuals, good, bad, path=(), initial=False):
        nonlocal counter
        if target == procedure:
            raise ValueError('private tree entry collides with a provider')
        label = 'tree_'+str(counter)
        counter += 1
        append(f'  call {procedure} {" ".join(ids[name] for name in actuals)} -> {label}_ok {label}_err', path)
        for edge, actions in (('ok', good), ('err', bad)):
            append(label+'_'+edge+':', path+(edge,))
            if initial:
                for name, _ in plan.literals:
                    append('  drop '+ids[name], path+(edge,))
            for index, action in enumerate(actions):
                origin = path+(edge, index)
                if isinstance(action, Call):
                    emit_call(action.bound.plan.procedure, [s.name for s in action.bound.slots],
                              action.ok, action.err, origin)
                elif action[0] == 'set':
                    append(f'  set {ids[action[1]]} {action[2]}', origin)
                elif action[0] == 'drop':
                    append('  drop '+ids[action[1]], origin)
                elif action[0] == 'move':
                    append('  move '+ids[action[1]]+' '+ids[action[2]], origin)
                elif action[0] == 'exchange':
                    after=f'exchange_{counter}'
                    counter+=1
                    append(f'  buffer.exchange {ids[action[1]]} {action[2]} {ids[action[3]]} -> {after} {after}', origin)
                    append(after+':', origin)
                else:
                    append('  return '+action[1], origin)

    emit_call(plan.initial.procedure, [f.name for f in plan.initial.formals], plan.ok, plan.err, initial=True)
    append('end')
    return '\n'.join(lines+[''])
