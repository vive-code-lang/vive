"""Typed private factory returns and immediate matching; never copied words."""
from . import owned_values


def returned(emitter, node, env, result, continuation):
    value = node.children[0]
    plan = emitter.checked.owned_results[value.type.root().name]
    payload = value.children[0]
    if value.value == 'Ok':
        source = env[payload.binding]
        emitter.emit(f'inject {result} Ok {source}', node.token)
        emitter.trap = emitter.owner_traps[source][1]
    else:
        word = emitter.expression(payload, env)
        saved = emitter.slot()
        emitter.emit(f'set {saved} {word}', payload.token)
        emitter.guard(saved, plan.kind.err, payload.token)
        emitter.emit(f'inject {result} Err {saved}', node.token)
        # Keep the ordinary word shape on both successful source outcomes.
        if not emitter.lazy_locals:
            emitter.emit(f'set {saved} 0', payload.token)
    emitter.emit(f'jump {continuation}', node.token)


def match(emitter, node, env, result, continuation, loop):
    source = node.children[0]
    plan = emitter.checked.owned_results[source.type.root().name]
    carrier = emitter.slot(plan.core_name)
    outer = emitter.trap
    emitter.call(source, env, carrier)
    emitter.trap = outer
    arms = {arm.token.text: arm for arm in node.value}
    labels = {tag: emitter.label() for tag in ('Ok', 'Err')}
    box = env[arms['Ok'].binding[0]]
    error_binding = arms['Err'].binding[0]
    error = env[error_binding] if error_binding is not None else emitter.slot()
    if not emitter.lazy_locals:
        emitter.emit(f'drop {error}', node.token)
    emitter.emit(f'match {carrier} Ok {box} -> {labels["Ok"]} | Err {error} -> {labels["Err"]}', node.token)
    done, after, falls = emitter.label(), outer, False
    for tag in ('Ok', 'Err'):
        arm = arms[tag]
        emitter.mark(labels[tag])
        emitter.trap = outer
        if tag == 'Ok':
            if not emitter.lazy_locals:
                emitter.emit(f'set {error} 0', arm.token)
            owned_values.install_cleanup(emitter, box, plan.kind.ok, outer, arm.token)
        else:
            emitter.guard(error, plan.kind.err, arm.token)
        if emitter.statements(arm.children, env, result, continuation, loop):
            emitter.emit(f'jump {done}', arm.token)
            falls, after = True, emitter.trap
    emitter.trap = after
    if falls:
        emitter.mark(done)
    return falls
