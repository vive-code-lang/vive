"""Private owning Results with fresh storage and destructive selection."""
from .model import Binding, ResultType, Type, fail, unify


def signatures(checked, schemas):
    selected = set()
    scalar = lambda kind: isinstance(kind, str) and (kind == 'Bool' or kind in checked.domains)
    for fn in checked.functions.values():
        kind = fn.result
        if not isinstance(kind, ResultType) or not isinstance(kind.ok, str) or kind.ok not in schemas:
            continue
        if fn.public or fn.module_only:
            fail('S_VISIBILITY', 'owning Result factories require private visibility', fn.token)
        if fn.body is None:
            fail('S_UNSUPPORTED', 'owning Result factories require a Source body', fn.token)
        if not scalar(kind.err):
            fail('S_TYPE', 'owning Result error requires a scalar contract', fn.token)
        if any(isinstance(annotation := fn.annotations.get(token.text), ResultType)
               and isinstance(annotation.ok, str) and annotation.ok in schemas
               for token, _ in fn.params):
            # Carrier inputs are validated by the consuming-signature pass.
            selected.add(kind)
            continue
        for token, _ in fn.params:
            annotation = fn.annotations.get(token.text)
            if annotation is None:
                fail('S_SIGNATURE', 'owning Result factory inputs require explicit scalar contracts', token)
            if fn.modes.get(token.text) or not scalar(annotation):
                fail('S_UNSUPPORTED', 'owning Result factories admit only scalar value inputs', token)
        selected.add(kind)
    return selected


def consumer_signatures(checked, schemas):
    kinds, consumers = set(), set()
    scalar = lambda kind: isinstance(kind, str) and (kind == 'Bool' or kind in checked.domains)
    for fn in checked.functions.values():
        inputs = [(token, annotation) for token, _ in fn.params
                  if isinstance(annotation := fn.annotations.get(token.text), ResultType)
                  and isinstance(annotation.ok, str) and annotation.ok in schemas]
        if not inputs:
            continue
        if fn.public or fn.module_only:
            fail('S_VISIBILITY', 'owning Result consumers require private visibility', fn.token)
        if fn.body is None:
            fail('S_UNSUPPORTED', 'owning Result consumers require a Source body', fn.token)
        if len(inputs) != 1:
            fail('S_RESOURCE', 'an owning Result consumer admits exactly one carrier input', fn.token)
        token, kind = inputs[0]
        if fn.modes.get(token.text) != 'take':
            fail('S_RESOURCE', 'owning Result input requires explicit take', token)
        if not scalar(kind.err):
            fail('S_TYPE', 'owning Result error requires a scalar contract', token)
        for param, _ in fn.params:
            if param.text == token.text:
                continue
            annotation = fn.annotations.get(param.text)
            if fn.modes.get(param.text) or (annotation is not None and not scalar(annotation)):
                fail('S_UNSUPPORTED', 'owning Result consumers require scalar extra inputs', param)
        owning_output = (isinstance(fn.result, ResultType) and
                         isinstance(fn.result.ok, str) and fn.result.ok in schemas)
        if owning_output and fn.result != kind:
            fail('S_TYPE', 'carrier forwarder requires the exact input Result contract', fn.token)
        if not (owning_output or scalar(fn.result) or isinstance(fn.result, ResultType) and
                scalar(fn.result.ok) and scalar(fn.result.err)):
            fail('S_UNSUPPORTED', 'owning Result consumers require scalar or scalar Result output', fn.token)
        kinds.add(kind); consumers.add(fn.name)
    return kinds, consumers


def resolved_inputs(checked):
    for name in getattr(checked, '_owned_result_consumers', ()):
        fn = checked.functions[name]
        for (token, _), inferred in zip(fn.params, fn.parameter_types):
            annotation = fn.annotations.get(token.text)
            if isinstance(annotation, ResultType) and annotation in checked._owned_result_kinds:
                continue
            kind = inferred.root().name
            if not isinstance(kind, str) or kind != 'Bool' and kind not in checked.domains:
                fail('S_UNSUPPORTED', 'owning Result consumer inference requires scalar extras', token)


def return_value(checked, node, scopes):
    kind = checked.current.result
    if not isinstance(kind, ResultType) or kind not in getattr(checked, '_owned_result_kinds', ()):
        return False
    value = node.children[0]
    if checked.current.name in getattr(checked, '_owned_result_consumers', ()):
        if value.kind != 'name':
            fail('S_RESOURCE', 'carrier forwarder requires an exact named return', value.token)
        value.binding = checked.lookup(scopes, value)
        unify(value.type, value.binding.type, value.token)
        unify(value.type, Type(kind), value.token)
        node.kind = 'owned_return'
        checked.nodes.append(value)
        return True
    if value.kind != 'call' or value.constructor_name not in ('Ok', 'Err'):
        fail('S_RESOURCE', 'owning Result return requires complete Ok(name) or Err(scalar)', value.token)
    tag = value.constructor_name
    if len(value.children) != 1:
        fail('S_ARITY', f'{tag} requires one payload', value.token)
    payload = value.children[0]
    if tag == 'Ok':
        if payload.kind != 'name':
            fail('S_RESOURCE', 'owning Ok requires an available named wrapper', payload.token)
        payload.binding = checked.lookup(scopes, payload)
        unify(payload.type, payload.binding.type, payload.token)
        unify(payload.type, Type(kind.ok), payload.token)
        checked.nodes.append(payload)
    else:
        checked.expression(payload, scopes)
        unify(payload.type, Type(kind.err), payload.token)
        checked.stored.append(payload)
    value.kind, value.value, value.type = 'result', tag, Type(kind)
    node.kind = 'owned_result_return'
    checked.nodes.append(value)
    return True


def bind_propagated(checked, node, scopes, loop_depth):
    value = node.children[0]
    if value.kind != 'propagate':
        return False
    source = value.children[0]
    callee = checked.functions.get(source.value) if source.kind == 'call' else None
    kind = callee.result if callee is not None else None
    selected = getattr(checked, '_owned_result_kinds', ())
    if kind not in selected:
        return False
    if node.kind != 'bind' or loop_depth:
        fail('S_SCOPE', 'owning propagation requires a fresh binding outside loops', node.token)
    if callee.name in checked._owned_result_consumers:
        fail('S_UNSUPPORTED', 'owning propagation requires a scalar-input private factory', source.token)
    enclosing = checked.current.result
    if not isinstance(enclosing, ResultType):
        fail('S_RESULT', 'propagation requires an enclosing Result return contract', value.token)
    if enclosing.err != kind.err:
        fail('S_TYPE', 'propagated error contracts must match exactly', value.token)
    if (enclosing.ok != 'Bool' and enclosing.ok not in checked.domains):
        fail('S_UNSUPPORTED', 'owning propagation requires a scalar enclosing Result', value.token)
    checked.call_arguments(source, callee, scopes, 1)
    unify(source.type, Type(kind), source.token)
    unify(value.type, Type(kind.ok), value.token)
    value.kind = 'owned_result_propagate'
    checked.nodes.extend((source, value))
    return True


def bind_call(checked, node, scopes):
    selected = getattr(checked, '_owned_result_kinds', ())
    expected = node.binding.type.root().name
    if node.kind == 'assign' and isinstance(expected, ResultType) and expected in selected:
        fail('S_RESOURCE', 'an owning Result cannot be replaced by assignment', node.token)
    value = node.children[0]
    callee = checked.functions.get(value.value) if value.kind == 'call' else None
    if callee is None or not isinstance(callee.result, ResultType) or callee.result not in selected:
        return False
    if node.kind != 'bind':
        fail('S_RESOURCE', 'owning Result requires a fresh local binding', node.token)
    checked.call_arguments(value, callee, scopes, 1)
    unify(value.type, Type(callee.result), value.token)
    checked.nodes.append(value)
    return True


def match_value(checked, node, scopes, loop_depth):
    value = node.children[0]
    selected = getattr(checked, '_owned_result_kinds', ())
    callee = checked.functions.get(value.value) if value.kind == 'call' else None
    if value.kind == 'name':
        binding = checked.lookup(scopes, value)
        kind = binding.type.root().name
        if not isinstance(kind, ResultType) or kind not in selected:
            return None
        value.binding = binding
    elif callee is not None and isinstance(callee.result, ResultType) and callee.result in selected:
        kind = callee.result
    else:
        return None
    if loop_depth:
        fail('S_SCOPE', 'owning Result factory matching inside loops requires a separate profile', node.token)
    if value.kind == 'call':
        checked.call_arguments(value, callee, scopes, 1)
    unify(value.type, Type(kind), value.token)
    checked.nodes.append(value)
    tags = set()
    for arm in node.value:
        tag = arm.token.text
        if tag not in ('Ok', 'Err') or tag in tags:
            fail('S_MATCH', 'owning Result match requires distinct Ok and Err arms', arm.token)
        if len(arm.value) != 1:
            fail('S_MATCH', f'{tag} requires one payload binding', arm.token)
        if tag == 'Ok' and arm.value[0].text == '_':
            fail('S_RESOURCE', 'an owning Ok payload cannot be discarded', arm.value[0])
        tags.add(tag)
    if tags != {'Ok', 'Err'}:
        fail('S_MATCH', 'owning Result match requires both Ok and Err arms', node.token)
    terminal = []
    for arm in node.value:
        token = arm.value[0]
        binding = None if token.text == '_' else Binding(token.text, token, Type(kind.ok if arm.token.text == 'Ok' else kind.err))
        arm.binding = [binding]
        local = {}
        if binding is not None:
            local[token.text] = binding
            checked.current.bindings.append(binding)
        terminal.append(checked.statements(arm.children, scopes + [local], loop_depth, reuse_scope=True))
    node.kind = 'owned_result_match'
    return all(terminal)
