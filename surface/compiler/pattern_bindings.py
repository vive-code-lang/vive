"""Checked, bounded copyable pattern bindings; emitters consume ordinary matches."""
from dataclasses import replace

from .model import Binding, Node, Type, fail


def nodes(value):
    pending = [value]
    while pending:
        item = pending.pop()
        if isinstance(item, Node):
            yield item
            if item.value is not None:
                pending.append(item.value)
            pending.extend(reversed(item.children))
        elif isinstance(item, list):
            pending.extend(reversed(item))


def raw_clone(value):
    """Copy only syntax containers, with fresh unbound Node types, iteratively."""
    result = [None]
    pending = [(value, result, 0)]
    while pending:
        item, parent, key = pending.pop()
        if isinstance(item, Node):
            copy = Node(item.kind, item.token, constructor=item.constructor)
            lineage = getattr(item, '_scope_origin', None)
            if lineage is not None:
                lineage.copy_to(copy)
            pending.extend(((item.value, copy, 'value'), (item.children, copy, 'children')))
        elif isinstance(item, list):
            copy = [None] * len(item)
            pending.extend((child, copy, i) for i, child in enumerate(item))
        else:
            # Tokens and closed annotation contracts are not mutable syntax.
            copy = item
        if isinstance(parent, Node):
            setattr(parent, key, copy)
        else:
            parent[key] = copy
    return result[0]


def charge(checked, token, value=None):
    # Count before allocating a clone. Raw nested fallbacks can otherwise grow
    # exponentially even when source tokens and parser depth remain bounded.
    cost, pending = 2, [value]
    while pending:
        item = pending.pop()
        if isinstance(item, Node):
            cost += 1
            pending.extend((item.children, item.value))
        elif isinstance(item, list):
            cost += 1
            pending.extend(item)
    total = getattr(checked, '_pattern_binding_nodes', 0) + cost
    if total > 8192:
        fail('S_LIMIT', 'scalar pattern binding expansion exceeds 8192 syntax nodes', token)
    checked._pattern_binding_nodes = total


def check(checked, node, scopes, loop_depth):
    value, fallback = node.children
    if value.kind == 'call' and value.value not in checked.functions and value.constructor_name not in checked.constructor_names:
        fail('S_NAME', f'unknown function {value.value}', value.token)
    if not checked.is_result_value(value, scopes):
        fail('S_MATCH', 'pattern binding requires an outcome local or helper call', value.token)
    kind = checked.result_value(value, scopes, allow_owner=True)
    if checked.owns(kind):
        fail('S_RESOURCE', 'scalar pattern bindings cannot discard resource alternatives', node.token)
    if kind in checked.variant_types:
        fail('S_UNSUPPORTED', 'scalar pattern bindings do not yet admit variant-backed outcomes', node.token)
    if any(field != 'Bool' and field not in checked.domains and field not in checked.records
           for _, fields in kind.variants() for field in fields):
        fail('S_UNSUPPORTED', 'pattern binding payloads require numeric domains, Bool or copyable records', node.token)
    variants = kind.variants()
    if len(variants) < 2:
        fail('S_MATCH', 'refutable pattern bindings require at least two alternatives', node.token)
    fields = kind.payloads(node.token.text)
    if fields is None:
        fail('S_MATCH', f'unknown alternative {node.token.text} for {kind}', node.token)
    if len(fields) != len(node.value):
        fail('S_MATCH', f'{node.token.text} requires {len(fields)} payload bindings', node.token)
    local, bindings = {}, []
    for token, field in zip(node.value, fields):
        binding = None
        if token.text != '_':
            if token.text in local:
                fail('S_DUPLICATE', 'duplicate pattern binding', token)
            if token.text in scopes[-1]:
                fail('S_DUPLICATE', 'duplicate local binding', token)
            binding = Binding(token.text, token, Type(checked.records[field]) if field in checked.records else Type(field))
            local[token.text] = binding
        bindings.append(binding)
    charge(checked, node.token)
    selected = Node('arm', node.token, value=node.value)
    lineage = getattr(node, '_scope_origin', None)
    if lineage is not None:
        lineage.synthetic('pattern-selected', declarations=lineage.declarations, part=node.token.text).copy_to(selected)
    selected.binding = bindings
    arms = []
    for tag, payloads in variants:
        if tag == node.token.text:
            arms.append(selected)
            continue
        charge(checked, node.token, fallback)
        # The prototype is never checked or changed. Every clone starts raw;
        # its outer names resolve to existing Binding identities in statements.
        body = raw_clone(fallback)
        if not checked.statements(body, scopes, loop_depth):
            fail('S_CONTROL', 'pattern binding else must return, break or continue on every path', node.token)
        arm = Node('arm', replace(node.token, text=tag),
                   value=[replace(node.token, text='_') for _ in payloads], children=body)
        if lineage is not None:
            lineage.synthetic('pattern-discard', part=tag).copy_to(arm)
        arm.binding = [None for _ in payloads]
        arms.append(arm)
    # Only the selected predecessor reaches later statements. Publish its names
    # to this lexical scope, without nesting the remaining source inside an arm.
    scopes[-1].update(local)
    checked.current.bindings.extend(local.values())
    node.kind, node.value, node.children = 'match', arms, [value]
    if lineage is not None:
        replace(lineage, declarations=()).copy_to(node)
