"""Immediate private owning Result factories; no copied-word outcome storage."""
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
        for token, _ in fn.params:
            annotation = fn.annotations.get(token.text)
            if annotation is None:
                fail('S_SIGNATURE', 'owning Result factory inputs require explicit scalar contracts', token)
            if fn.modes.get(token.text) or not scalar(annotation):
                fail('S_UNSUPPORTED', 'owning Result factories admit only scalar value inputs', token)
        selected.add(kind)
    return selected


def return_value(checked, node, scopes):
    kind = checked.current.result
    if not isinstance(kind, ResultType) or kind not in getattr(checked, '_owned_result_kinds', ()):
        return False
    value = node.children[0]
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


def match_value(checked, node, scopes, loop_depth):
    value = node.children[0]
    callee = checked.functions.get(value.value) if value.kind == 'call' else None
    if callee is None or not isinstance(callee.result, ResultType) or callee.result not in getattr(checked, '_owned_result_kinds', ()):
        return None
    if loop_depth:
        fail('S_SCOPE', 'owning Result factory matching inside loops requires a separate profile', node.token)
    kind = callee.result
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
