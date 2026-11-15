"""One-hop copyable field replacement; no place, loan or owner authority."""
from .model import RecordType, fail, unify
from .readonly_views import is_mutable_byte_type, is_readonly_type


def check(checked, node, scopes):
    # Ordinary RHS custody is checked by ownership.statements. Scope expansion
    # and richer operation/view protocols retain their separate admission.
    allowed = getattr(checked, '_copyable_field_updates', None)
    if allowed is None:
        allowed = not (checked.host_schemas or checked.variant_providers or
                       hasattr(checked, 'operation_profile') or
                       any(is_readonly_type(checked, p.root().name) or
                           is_mutable_byte_type(checked, p.root().name)
                           for fn in checked.functions.values() for p in fn.parameter_types))
        # Graph capabilities are fixed before body checking. Scan once per
        # checked module, rather than once for every replacement statement.
        checked._copyable_field_updates = allowed
    if not allowed:
        fail('S_UNSUPPORTED', 'field replacement excludes host, view and operation protocols', node.token)
    node.binding = checked.lookup(scopes, node)
    record = node.binding.type.root().name
    if record is None:
        fail('S_INFERENCE', 'field replacement requires an exact record input contract', node.token)
    if not isinstance(record, RecordType):
        fail('S_TYPE', 'field replacement requires a copyable record binding', node.token)
    offset = 0
    for name, kind in record.fields:
        nested = checked.records.get(kind)
        width = nested.width if nested is not None else 1
        if name == node.value.text:
            node.type = checked.named_type(kind, node.value)
            node.field_interval = (offset, width)
            value = node.children[0]
            checked.expression(value, scopes)
            unify(node.type, value.type, node.value)
            checked.stored.append(value)
            return
        offset += width
    fail('S_TYPE', f'unknown record field {node.value.text}', node.value)


def emit(emitter, node, env):
    kind = node.type.root().name
    value = emitter.expression(node.children[0], env)
    offset, width = node.field_interval
    outputs = env[node.binding][offset:offset + width]
    if isinstance(kind, RecordType):
        # Stage the complete RHS before writing any destination leaf. This
        # includes a constructor reading two old fields in reverse order.
        saved = tuple(emitter.slot() for _ in range(width))
        emitter.copy_result(saved, value, node.token)
        emitter.guard_record(saved, kind, node.value)
        emitter.copy_result(outputs, saved, node.token)
    else:
        emitter.guard(value, kind, node.value)
        emitter.emit(f'set {outputs[0]} {value}', node.token)
