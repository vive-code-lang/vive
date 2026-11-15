"""Typed local product transfers; copyable records keep their word-snapshot path."""
from .owned_product_core import plan_for_product
from .model import ResultType


def product(checked, name):
    return getattr(checked, 'owned_records', {}).get(name) if isinstance(name, str) else None


def owner_kind(checked, name):
    if isinstance(name, ResultType):
        result = getattr(checked, 'owned_results', {}).get(name)
        if result is not None:
            return result.core_name
    value = product(checked, name)
    if value is not None:
        return value.core_name
    return name if isinstance(name, str) and name in checked.resources else None


def worker_names(checked):
    names = {value.core_name for value in getattr(checked, 'owned_results', {}).values()}
    names.update(name for value in getattr(checked, 'owned_records', {}).values()
                 for name in (value.core_name, value.core_name + '_make',
                              value.core_name + '_unpack', value.core_name + '_finish'))
    return names


def definitions(checked):
    lines, emitted = [], set()
    for name, value in sorted(getattr(checked, 'owned_records', {}).items()):
        if value.core_name in emitted:
            raise ValueError('owned products share a physical identity')
        emitted.add(value.core_name)
        lines.extend(plan_for_product(value).render().splitlines())
        lines.append('')
    from .owned_results import definitions as result_definitions
    lines.extend(result_definitions(checked))
    return lines


def install_cleanup(emitter, owner, nominal, outer, token):
    cleanup, ready = emitter.label(), emitter.label()
    emitter.emit(f'jump {ready}', token)
    emitter.owner_cleanup(owner, nominal, cleanup, outer, token)
    emitter.mark(ready)
    emitter.owner_traps[owner] = (cleanup, outer)
    emitter.trap = cleanup


def cleanup(emitter, owner, value, label, outer, token):
    """The generated finish delegates the exact terminal and consumes both exits."""
    plan = plan_for_product(value)
    emitter.mark(label); emitter.trap = outer
    yes, no = emitter.label(), emitter.label()
    emitter.emit(f'call {plan.finish_name} {owner} -> {yes} {no}', token)
    for selected in (yes, no):
        emitter.mark(selected)
        emitter.emit(f'jump {outer}', token)


def bind_call(emitter, node, env):
    """A consuming call publishes its fresh result duty only on success."""
    destination = env[node.binding]
    emitter.call(node.children[0], env, destination)
    install_cleanup(emitter, destination, node.binding.type.root().name,
                    emitter.trap, node.token)


def returned(emitter, node, env, result, continuation):
    source = env[node.children[0].binding]
    emitter.emit(f'move {source} {result}', node.token)
    emitter.trap = emitter.owner_traps[source][1]
    emitter.emit(f'jump {continuation}', node.token)


def construct(emitter, statement, env):
    node = statement.children[0]
    value = product(emitter.checked, node.value)
    plan = plan_for_product(value)
    owner = env[node.children[0].binding]
    old_cleanup, outer = emitter.owner_traps[owner]
    metadata = []
    # No transfer occurs until all left-to-right evaluation/guards succeed.
    for field, operand in zip(value.metadata, node.children[1:]):
        record = emitter.checked.records.get(field.kind)
        values = emitter.record_value(operand, env) if record is not None else (emitter.expression(operand, env),)
        for result, kind in zip(values, field.leaf_types):
            saved = emitter.slot()
            emitter.emit(f'set {saved} {result}', operand.token)
            emitter.guard(saved, kind, operand.token)
            metadata.append(saved)
    ready = emitter.label()
    wrapper = env[statement.binding]
    emitter.emit(f'call {plan.make_name} {" ".join([owner, *metadata, wrapper])} -> {ready} {old_cleanup}', node.token)
    emitter.mark(ready)
    install_cleanup(emitter, wrapper, node.value, outer, node.token)


def unpack(emitter, node, env):
    source = node.children[0]
    name = source.binding.type.root().name
    value = product(emitter.checked, name)
    plan = plan_for_product(value)
    wrapper, child = env[source.binding], env[node.binding[0]]
    old_cleanup, outer = emitter.owner_traps[wrapper]
    metadata = [emitter.slot() for _ in range(plan.metadata_words)]
    for temporary in metadata:
        if not emitter.lazy_locals:
            emitter.emit(f'drop {temporary}', node.token)
    ready, refused = emitter.label(), emitter.label()
    emitter.emit(f'call {plan.unpack_name} {" ".join([wrapper, child, *metadata])} -> {ready} {refused}', node.token)
    emitter.mark(refused)
    # Failure retains the wrapper; restore the normal common-trap word shape.
    if not emitter.lazy_locals:
        for temporary in metadata:
            emitter.emit(f'set {temporary} 0', node.token)
    emitter.emit(f'jump {old_cleanup}', node.token)
    emitter.mark(ready)
    install_cleanup(emitter, child, value.owner_nominal, outer, node.token)
    # A corrupt/invalid payload is now cleaned through its extracted child.
    chunks, offset = [], 0
    for index, field in enumerate(value.metadata, 1):
        words = metadata[offset:offset + field.width]
        offset += field.width
        chunks.append(words)
        for temporary, kind in zip(words, field.leaf_types):
            emitter.guard(temporary, kind, node.value[index])
    for binding, words in zip(node.binding[1:], chunks):
        if binding is not None:
            kind = binding.type.root().name
            if getattr(kind, 'name', None) in emitter.checked.records:
                emitter.copy_result(env[binding], words, binding.token)
            else:
                emitter.emit(f'set {env[binding]} {words[0]}', binding.token)
