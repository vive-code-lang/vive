"""Typed private factory returns and destructive matching; never copied words."""
from . import owned_values
from .owned_product_core import plan_for_product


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


def bind_call(emitter, node, env):
    """A published carrier owns its active payload until destructive selection."""
    carrier = env[node.binding]
    plan = emitter.checked.owned_results[node.binding.type.root().name]
    emitter.call(node.children[0], env, carrier)
    outer = emitter.trap
    cleanup, ready = emitter.label(), emitter.label()
    box, error = emitter.slot(plan.product.core_name), emitter.slot()
    ok, err, settled, refused = (emitter.label() for _ in range(4))
    emitter.emit(f'jump {ready}', node.token)
    emitter.mark(cleanup)
    emitter.trap = outer
    # The match consumes the carrier and populates exactly one vacant output.
    if not emitter.lazy_locals:
        emitter.emit(f'drop {error}', node.token)
    emitter.emit(f'match {carrier} Ok {box} -> {ok} | Err {error} -> {err}', node.token)
    emitter.mark(ok)
    if not emitter.lazy_locals:
        emitter.emit(f'set {error} 0', node.token)
    finish = plan_for_product(plan.product).finish_name
    emitter.emit(f'call {finish} {box} -> {settled} {refused}', node.token)
    for label in (settled, refused):
        emitter.mark(label)
        emitter.emit(f'jump {outer}', node.token)
    emitter.mark(err)
    emitter.emit(f'drop {error}', node.token)
    if not emitter.lazy_locals:
        emitter.emit(f'set {error} 0', node.token)
    emitter.emit(f'jump {outer}', node.token)
    emitter.mark(ready)
    emitter.owner_traps[carrier] = (cleanup, outer)
    emitter.trap = cleanup


def match(emitter, node, env, result, continuation, loop):
    source = node.children[0]
    plan = emitter.checked.owned_results[source.type.root().name]
    if source.kind == 'name':
        carrier = env[source.binding]
        outer = emitter.owner_traps[carrier][1]
    else:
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
