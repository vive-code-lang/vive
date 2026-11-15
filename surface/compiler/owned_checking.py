"""Bounded private wrapper expressions; ordinary custody is checked afterwards."""
from .model import Binding, Type, fail, unify


def signatures(checked, schemas):
    def contains(kind):
        if isinstance(kind, str):
            return kind in schemas
        return hasattr(kind, 'variants') and any(contains(k) for _, fields in kind.variants() for k in fields)
    for fn in checked.functions.values():
        if any(contains(kind) for kind in (*fn.annotations.values(), fn.result)):
            fail('S_VISIBILITY' if fn.public else 'S_UNSUPPORTED',
                 'owned products currently require private local construction and unpack', fn.token)
    for kind in checked.sums.values():
        if contains(kind):
            fail('S_UNSUPPORTED', 'owning product outcomes require a separate profile', next(iter(checked.functions.values())).token)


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
        unify(value.type, Type(field.kind), value.token)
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
        bindings.append(Binding(token.text, token, Type(kind)))
    node.kind, node.binding = 'owned_unpack', bindings
    for binding in bindings:
        if binding is not None:
            scopes[-1][binding.name] = binding
            checked.current.bindings.append(binding)
    return True
