"""Explicit-domain scalar projections of an exact incoming readonly Words root."""
from .model import MAX_NUMERIC, Type, fail, unify
from .readonly_views import is_word_span_type


def conversion(checked, node, scopes, depth):
    projection, = node.children
    if projection.kind not in ('field', 'host_index'):
        return False
    root = projection.children[0]
    if root.kind != 'name':
        return False
    binding = checked.lookup(scopes, root)
    if not is_word_span_type(checked, binding.type.root().name):
        return False
    if projection.kind == 'field':
        if projection.value != 'len':
            fail('S_TYPE', 'Words exposes only the scalar len projection', projection.token)
        operation = 'word_length'
    else:
        operation = 'word_load'
        index = projection.children[1]
        if index.kind == 'int':
            if index.value > MAX_NUMERIC:
                fail('S_CONSTANT', 'Words position literal exceeds unsigned word transport', index.token)
            index.kind = 'word_position'
        else:
            checked.expression(index, scopes, depth + 1)
            if not hasattr(checked, 'word_indices'):
                checked.word_indices = []
            checked.word_indices.append(index)
            checked.stored.append(index)
    node.binding = binding
    unify(node.type, Type(node.value), node.token)
    node.kind = operation
    return True


def validate_indices(checked):
    for index in getattr(checked, 'word_indices', ()):
        actual = index.type.root().name
        if actual is None:
            fail('S_INFERENCE', 'Words index requires an independently determined numeric domain', index.token)
        if actual not in checked.domains:
            fail('S_TYPE', 'Words index requires a numeric domain', index.token)


def emit(emitter, node, env):
    root = env[node.binding]
    if node.kind == 'word_length':
        result = emitter.slot()
        emitter.emit(f'span.len {result} {root}', node.token)
    else:
        index = node.children[0].children[1]
        if index.kind == 'word_position':
            position = str(index.value)
        else:
            value = emitter.expression(index, env)
            position = emitter.slot()
            emitter.emit(f'set {position} {value}', index.token)
            emitter.guard(position, index.type.root().name, index.token)
        result = emitter.slot()
        emitter.emit(f'span.load {result} {root} {position} else {emitter.trap}', node.token)
    emitter.guard(result, node.value, node.token)
    return result
