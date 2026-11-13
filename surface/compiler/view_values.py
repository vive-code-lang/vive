"""Explicit-domain scalar projections of exact normal incoming view roots."""
from .model import MAX_NUMERIC, Type, fail, unify
from .profiles import SourceProfile
from .readonly_views import is_byte_view_type, is_word_span_type


def conversion(checked, node, scopes, depth):
    projection, = node.children
    if projection.kind not in ('field', 'host_index'):
        return False
    root = projection.children[0]
    if root.kind != 'name':
        return False
    binding = checked.lookup(scopes, root)
    kind = binding.type.root().name
    if is_word_span_type(checked, kind):
        family, noun = 'word', 'Words'
    elif checked.source_profile is SourceProfile.READONLY_BYTES and is_byte_view_type(checked, kind):
        family, noun = 'byte', 'Bytes'
    else:
        return False
    if projection.kind == 'field':
        if projection.value != 'len':
            fail('S_TYPE', f'{noun} exposes only the scalar len projection', projection.token)
        operation = family + '_length'
    else:
        operation = family + '_load'
        index = projection.children[1]
        if index.kind == 'int':
            if index.value > MAX_NUMERIC:
                fail('S_CONSTANT', f'{noun} position literal exceeds unsigned word transport', index.token)
            index.kind = family + '_position'
        else:
            checked.expression(index, scopes, depth + 1)
            if not hasattr(checked, 'view_indices'):
                checked.view_indices = []
            checked.view_indices.append((index, noun))
            checked.stored.append(index)
    node.binding = binding
    unify(node.type, Type(node.value), node.token)
    node.kind = operation
    return True


def validate_indices(checked):
    for index, noun in getattr(checked, 'view_indices', ()):
        actual = index.type.root().name
        if actual is None:
            fail('S_INFERENCE', f'{noun} index requires an independently determined numeric domain', index.token)
        if actual not in checked.domains:
            fail('S_TYPE', f'{noun} index requires a numeric domain', index.token)


def emit(emitter, node, env):
    root = env[node.binding]
    carrier = 'span' if node.kind.startswith('word_') else 'bytes'
    if node.kind.endswith('_length'):
        result = emitter.slot()
        emitter.emit(f'{carrier}.len {result} {root}', node.token)
    else:
        index = node.children[0].children[1]
        if index.kind in ('word_position', 'byte_position'):
            position = str(index.value)
        else:
            value = emitter.expression(index, env)
            position = emitter.slot()
            emitter.emit(f'set {position} {value}', index.token)
            emitter.guard(position, index.type.root().name, index.token)
        result = emitter.slot()
        emitter.emit(f'{carrier}.load {result} {root} {position} else {emitter.trap}', node.token)
    emitter.guard(result, node.value, node.token)
    return result
