"""Keep a checked provider's nominal value in one Core place until it is matched."""
from dataclasses import dataclass

from .core_calls import VariantCall


@dataclass(frozen=True)
class Stored:
    slot: str
    plan: VariantCall


def arguments(e, call, env, plan):
    fn = e.checked.functions[call.value]
    actuals = {}
    for name, child in zip(plan.inputs, call.children):
        value = e.expression(child, env)
        if name in plan.consumed_inputs:
            actuals[name] = value
        else:
            saved = e.slot()
            e.emit(f'set {saved} {value}', child.token)
            actuals[name] = saved
    for name, child, kind in zip(plan.inputs, call.children, fn.parameter_types):
        if name not in plan.consumed_inputs:
            e.guard(actuals[name], kind.root().name, child.token)
    return actuals


def call_continuation(e, plan, actuals):
    """The checked refusal edge has already consumed these input duties."""
    outer = e.trap
    for name in plan.consumed_inputs:
        outer = e.owner_traps[actuals[name]][1]
    return outer


def cases(plan, payloads, labels):
    return ' | '.join(' '.join((tag, *payloads[tag], '->', labels[tag])) for tag, _ in plan.alternatives)


def cleanup(e, value, outer, location):
    """An exceptional exit settles exactly the resources in the active alternative."""
    entry, ready = e.label(), e.label()
    e.emit(f'jump {ready}', location)
    e.mark(entry)
    labels = {tag: e.label() for tag, _ in value.plan.alternatives}
    fields = {tag: [e.slot(t if t in e.checked.resources else 'word') for t in types]
              for tag, types in value.plan.alternatives}
    e.emit(f'match {value.slot} ' + cases(value.plan, fields, labels), location)
    for tag, types in value.plan.alternatives:
        e.mark(labels[tag])
        continuation = outer
        chain = []
        for slot, kind in zip(fields[tag], types):
            if kind in e.checked.resources:
                step = e.label()
                chain.append((slot,kind,step,continuation))
                continuation = step
        e.emit(f'jump {continuation}', location)
        emit_cleanups(e, chain, location)
    e.mark(ready)
    e.owner_traps[value.slot] = (entry,outer)
    e.trap = entry


def emit_cleanups(e, chain, location):
    for slot, kind, label, outer in reversed(chain):
        if e.checked.resources[kind] is None:
            # Core rejects any reachable fault that would abandon this duty.
            e.mark(label)
            e.emit('fault', location)
        else:
            e.owner_cleanup(slot, kind, label, outer, location)


def bind(e, target, source, env):
    if source.kind == 'name':
        other = env[source.binding]
        transfer = (f'dup {target.slot} {other.slot}' if target.plan.copyable
                    else f'move {other.slot} {target.slot}')
        e.emit(transfer, source.token)
        if not target.plan.copyable:
            e.trap = e.owner_traps[other.slot][1]
    else:
        args = arguments(e, source, env, target.plan)
        if target.plan.copyable:
            e.emit(f'clear {target.slot}', source.token)
        args[target.plan.result] = target.slot
        outer = call_continuation(e, target.plan, args)
        e.emit(f'call {target.plan.procedure} {" ".join(args[n] for n in target.plan.formals)} else {outer}', source.token)
        e.trap = outer
    if not target.plan.copyable:
        cleanup(e, target, e.trap, source.token)


def words(e, value, kind, token, outputs=None):
    """Flatten a copyable sum only at an existing word-valued boundary."""
    outputs = outputs or tuple(e.slot() for _ in range(kind.width))
    copy = e.slot(value.plan.storage)
    e.emit(f'dup {copy} {value.slot}', token)
    labels = {tag: e.label() for tag, _ in value.plan.alternatives}
    fields = {tag: outputs[1:1+len(ts)] for tag, ts in value.plan.alternatives}
    e.emit(f'match {copy} ' + cases(value.plan, fields, labels), token)
    done = e.label()
    for i,(tag,ts) in enumerate(value.plan.alternatives):
        e.mark(labels[tag])
        e.emit(f'set {outputs[0]} {i}', token)
        for field, t in zip(fields[tag], ts):
            e.guard(field,t,token)
        for field in outputs[len(ts)+1:]:
            e.emit(f'set {field} 0', token)
        e.emit(f'jump {done}', token)
    e.mark(done)
    return outputs


def match(e, node, env, result, returned, loop):
    source = node.children[0]
    stored = env.get(source.binding) if source.kind == 'name' else None
    plan = stored.plan if isinstance(stored, Stored) else (e.checked.externals.get(source.value) if source.kind == 'call' else None)
    if not isinstance(plan, VariantCall):
        return None
    arms = {a.token.text: a for a in node.value}
    labels = {tag: e.label() for tag, _ in plan.alternatives}
    fields = {tag: [env[b] if b is not None else e.slot() for b in arms[tag].binding]
              for tag, _ in plan.alternatives}
    patterns = cases(plan, fields, labels)
    outer = e.trap
    if isinstance(stored, Stored):
        held = stored.slot
        if stored.plan.copyable:
            held = e.slot(plan.storage)
            e.emit(f'dup {held} {stored.slot}', source.token)
        else:
            outer = e.owner_traps[held][1]
        e.emit(f'match {held} {patterns}', source.token)
    else:
        actuals = arguments(e,source,env,plan)
        outer = call_continuation(e, plan, actuals)
        args = ' '.join(actuals[n] for n in plan.formals if n != plan.result)
        e.emit(f'match call {plan.procedure} {args} else {outer} with {patterns}', source.token)
    done, after, falls = e.label(), outer, False
    for tag, kinds in plan.alternatives:
        arm = arms[tag]
        e.mark(labels[tag])
        e.trap = outer
        chain = []
        for place,kind in zip(fields[tag], kinds):
            if kind in e.checked.resources:
                label = e.label()
                chain.append((place,kind,label,e.trap))
                e.owner_traps[place] = (label,e.trap)
                e.trap = label
        for place,kind in zip(fields[tag], kinds):
            if kind not in e.checked.resources:
                e.guard(place,kind,arm.token)
        if e.statements(arm.children, env, result, returned, loop):
            e.emit(f'jump {done}')
            falls, after = True, e.trap
        emit_cleanups(e, chain, arm.token)
    e.trap = after
    if falls:
        e.mark(done)
    return falls
