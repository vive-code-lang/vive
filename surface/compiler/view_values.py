"""Explicit-domain scalar projections of exact normal incoming view roots."""
from .model import MAX_NUMERIC, Type, fail, unify
from .profiles import SourceProfile
from .readonly_views import is_byte_view_type, is_word_span_type, is_mutable_byte_type


BYTE_LAYOUTS = {f'u{width}{order}' for width in (16, 24, 32, 48, 64) for order in ('le', 'be')}


def conversion(checked, node, scopes, depth):
    projection, = node.children
    if projection.kind not in ('field', 'host_index'):
        return False
    root = projection.children[0]
    layout = None
    if projection.kind == 'host_index' and root.kind == 'field' and root.value in BYTE_LAYOUTS:
        layout, root = root.value, root.children[0]
    if root.kind != 'name':
        return False
    binding = checked.lookup(scopes, root)
    kind = binding.type.root().name
    if is_word_span_type(checked, kind):
        if layout is not None:
            return False
        family, noun = 'word', 'Words'
    elif checked.source_profile is SourceProfile.READONLY_BYTES and is_byte_view_type(checked, kind):
        family, noun = 'byte', 'Bytes'
    else:
        return False
    if layout is not None:
        projection.value = layout
        projection.children[0] = root
    if projection.kind == 'field':
        if projection.value != 'len':
            fail('S_TYPE', f'{noun} exposes only the scalar len projection', projection.token)
        operation = family + '_length'
    else:
        operation = family + '_load'
        index = projection.children[1]
        if index.kind == 'int':
            if index.value < 0:
                fail('S_UNSUPPORTED', 'negative literal positions and byte data are outside this adapter', index.token)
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

    for operand, noun in getattr(checked, 'view_store_operands', ()):
        actual = operand.type.root().name
        if actual is None:
            fail('S_INFERENCE', f'{noun} requires an independently determined numeric domain', operand.token)
        if actual not in checked.domains:
            fail('S_TYPE', f'{noun} requires a numeric domain', operand.token)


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
        layout = node.children[0].value
        load = f'bytes.read {result} {root} {position} {layout}' if layout else f'{carrier}.load {result} {root} {position}'
        emitter.emit(f'{load} else {emitter.trap}', node.token)
    emitter.guard(result, node.value, node.token)
    return result


def check_store(checked, node, scopes):
    node.binding = checked.lookup(scopes, node)
    if not is_mutable_byte_type(checked, node.binding.type.root().name):
        fail('S_VIEW', 'indexed stores require an explicit normal edit Bytes root', node.token)
    for operand, limit, noun in zip(node.children, (MAX_NUMERIC, 255),
                                    ('Bytes index', 'Bytes store value')):
        if operand.kind == 'int':
            if operand.value < 0:
                fail('S_UNSUPPORTED', 'negative literal positions and byte data are outside this adapter', operand.token)
            if operand.value > limit:
                fail('S_CONSTANT', f'{noun} literal must be within 0..{limit}', operand.token)
            # Physical operand context is not a Source nominal/default domain.
            operand.kind = 'byte_store_literal'
        else:
            checked.expression(operand, scopes)
            if not hasattr(checked, 'view_store_operands'):
                checked.view_store_operands = []
            checked.view_store_operands.append((operand, noun))
            checked.stored.append(operand)


def emit_store(emitter, node, env):
    values = []
    for operand in node.children:
        value = (str(operand.value) if operand.kind == 'byte_store_literal'
                 else emitter.expression(operand, env))
        snapshot = emitter.slot()
        emitter.emit(f'set {snapshot} {value}', operand.token)
        if operand.kind != 'byte_store_literal':
            emitter.guard(snapshot, operand.type.root().name, operand.token)
        values.append(snapshot)
    index, value = values
    emitter.emit(f'bytes.store {env[node.binding]} {index} {value} else {emitter.trap}', node.token)
