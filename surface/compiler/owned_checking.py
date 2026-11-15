"""Bounded private wrapper expressions; ordinary custody is checked afterwards."""
from .model import Binding, ResultType, Type, fail, unify


def signatures(checked, schemas):
    def contains(kind):
        if isinstance(kind, str):
            return kind in schemas
        return hasattr(kind, 'variants') and any(contains(k) for _, fields in kind.variants() for k in fields)
    scalar = lambda kind: isinstance(kind, str) and (kind == 'Bool' or kind in checked.domains)
    for fn in checked.functions.values():
        if fn.name in getattr(checked, '_owned_result_consumers', ()):
            continue
        if isinstance(fn.result, ResultType) and fn.result in getattr(checked, '_owned_result_kinds', ()):
            continue
        direct = isinstance(fn.result, str) and fn.result in schemas
        inputs = [(token, fn.annotations.get(token.text)) for token, _ in fn.params
                  if contains(fn.annotations.get(token.text)) or
                  (direct and isinstance(fn.annotations.get(token.text), str) and
                   fn.annotations[token.text] in checked.resources)]
        returning = contains(fn.result)
        if returning:
            if fn.public or fn.module_only:
                fail('S_VISIBILITY', 'owned product results require private visibility', fn.token)
            if not isinstance(fn.result, str) or fn.result not in schemas or not inputs:
                fail('S_UNSUPPORTED', 'owned results require a direct wrapper or child take helper', fn.token)
        if not inputs:
            continue
        if fn.public or fn.module_only:
            fail('S_VISIBILITY', 'owned product inputs require private visibility', fn.token)
        if fn.body is None:
            fail('S_UNSUPPORTED', 'owned product inputs require a Source body', fn.token)
        if len(inputs) != 1:
            fail('S_RESOURCE', 'a consuming product helper admits exactly one owner input', fn.token)
        token, kind = inputs[0]
        if not isinstance(kind, str) or (kind not in schemas and not (direct and kind in checked.resources)):
            fail('S_UNSUPPORTED', 'wrapper-bearing input outcomes remain excluded', token)
        if fn.modes.get(token.text) != 'take':
            fail('S_RESOURCE', 'owned product input requires explicit take', token)
        for param, _ in fn.params:
            if (param.text != token.text and fn.annotations.get(param.text) is not None and
                    not scalar(fn.annotations[param.text])):
                fail('S_UNSUPPORTED', 'wrapper take helpers require scalar extra inputs', param)
        if returning:
            child = schemas[kind][0][1] if kind in schemas else kind
            if child != schemas[fn.result][0][1]:
                fail('S_TYPE', 'owned result must retain the exact child nominal', fn.token)
        if not (returning or scalar(fn.result) or isinstance(fn.result, ResultType) and
                scalar(fn.result.ok) and scalar(fn.result.err)):
            fail('S_UNSUPPORTED', 'wrapper take helpers require scalar or scalar Result output', fn.token)
    for kind in checked.sums.values():
        if contains(kind):
            fail('S_UNSUPPORTED', 'owning product outcomes require a separate profile', next(iter(checked.functions.values())).token)


def resolved_inputs(checked):
    """Inference may fill scalar inputs, but cannot extend a take helper's shape."""
    for fn in checked.functions.values():
        product = checked.owned_records.get(fn.result)
        if product is None and not any(isinstance(kind.root().name, str) and kind.root().name in checked.owned_records
                                       for kind in fn.parameter_types):
            continue
        for (token, _), kind in zip(fn.params, fn.parameter_types):
            name = kind.root().name
            annotation = fn.annotations.get(token.text)
            if annotation in checked.owned_records or (product is not None and
                    annotation == product.owner_nominal and fn.modes.get(token.text) == 'take'):
                continue
            if name is not None and name != 'Bool' and name not in checked.domains:
                fail('S_UNSUPPORTED', 'wrapper take helpers require scalar extra inputs', token)


def bind_call(checked, node, scopes):
    value = node.children[0]
    callee = checked.functions.get(value.value) if value.kind == 'call' else None
    if callee is None or callee.result not in checked.owned_records:
        return False
    if node.kind != 'bind':
        fail('S_RESOURCE', 'wrapper result requires a fresh local binding', node.token)
    checked.nodes.append(value)
    checked.call_arguments(value, callee, scopes, 1)
    unify(value.type, Type(callee.result), value.token)
    return True


def return_named(checked, node, scopes):
    if checked.current.result not in checked.owned_records:
        return False
    value = node.children[0]
    callee = checked.functions.get(value.value) if value.kind == 'call' else None
    if callee is not None:
        if callee.body is None or callee.public or callee.module_only:
            fail('S_RESOURCE', 'wrapper call return requires a private Source helper', value.token)
        if callee.result != checked.current.result:
            fail('S_TYPE', 'returned call must have the exact product result nominal', value.token)
        checked.call_arguments(value, callee, scopes, 1)
        unify(value.type, Type(checked.current.result), value.token)
        node.kind = 'owned_return_call'
        checked.nodes.append(value)
        return True
    if value.kind != 'name':
        fail('S_RESOURCE', 'wrapper return requires a named local or private helper call', value.token)
    value.binding = checked.lookup(scopes, value)
    unify(value.type, value.binding.type, value.token)
    unify(value.type, Type(checked.current.result), value.token)
    node.kind = 'owned_return'
    checked.nodes.append(value)
    return True


def construct(checked, node, scopes, depth):
    product = checked.owned_records[node.value]
    if len(node.children) != len(product.logical_fields):
        fail('S_ARITY', f'{product.name} expects {len(product.logical_fields)} fields', node.token)
    owner, *metadata = node.children
    if owner.kind != 'name':
        fail('S_RESOURCE', 'wrapper construction requires one available named owner', owner.token)
    owner.binding = checked.lookup(scopes, owner)
    unify(owner.type, owner.binding.type, owner.token)
    unify(owner.type, Type(product.owner_nominal), owner.token)
    # No owner transfer here: the custody walk evaluates metadata effects first.
    for value, field in zip(metadata, product.metadata):
        checked.expression(value, scopes, depth + 1)
        unify(value.type, checked.named_type(field.kind, value.token), value.token)
        checked.stored.append(value)
    node.kind = 'owned_construct'
    unify(node.type, Type(node.value), node.token)


def unpack(checked, node, scopes):
    value = node.children[0]
    if value.kind != 'name':
        return False
    original = checked.lookup(scopes, value)
    product = checked.owned_records.get(original.type.root().name)
    if product is None:
        return False
    value.binding = original
    unify(value.type, original.type, value.token)
    if len(node.value) != len(product.logical_fields):
        fail('S_ARITY', f'{product.name} has {len(product.logical_fields)} fields', node.token)
    bindings, names = [], set()
    for index, (token, (_, kind)) in enumerate(zip(node.value, product.logical_fields)):
        if token.text == '_':
            if index == 0:
                fail('S_RESOURCE', 'destructive unpack must bind its child duty', token)
            bindings.append(None)
            continue
        if token.text in names or token.text in scopes[-1]:
            fail('S_DUPLICATE', 'duplicate local wrapper binding', token)
        names.add(token.text)
        bindings.append(Binding(token.text, token, Type(kind) if index == 0 else checked.named_type(kind, token)))
    node.kind, node.binding = 'owned_unpack', bindings
    for binding in bindings:
        if binding is not None:
            scopes[-1][binding.name] = binding
            checked.current.bindings.append(binding)
    return True
