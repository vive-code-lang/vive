"""Exact incoming immutable Bytes authority for bounded joined workers."""
from .model import MAX_NUMERIC, fail
from .profiles import SourceProfile
from .readonly_views import is_byte_type


def incoming(checked, fn, binding):
    if (checked.source_profile is not SourceProfile.READONLY_BYTES or binding is None or
            not is_byte_type(checked, binding.type.root().name)):
        return False
    return any(binding is formal and fn.modes.get(token.text) == 'view'
               for (token, _), formal in zip(fn.params, fn.bindings))


def signature(checked, fn):
    """Signature facts exist before a forward callee's body bindings do."""
    return all(fn.modes.get(token.text) is None or
               (fn.modes[token.text] == 'view' and
                checked.source_profile is SourceProfile.READONLY_BYTES and
                is_byte_type(checked, kind.root().name))
               for (token, _), kind in zip(fn.params, fn.parameter_types))


def actual(checked, fn, node):
    # byte_calls.argument can convert an edit actual's node.type to Bytes.
    # Authority comes from the original binding, never that converted type.
    return node.kind == 'name' and incoming(checked, fn, node.binding)


def projection(checked, fn, node):
    """Validate the typed intrinsic atomically; return raw metadata to skip."""
    if node.kind not in ('byte_length', 'byte_load'):
        return None
    if (not incoming(checked, fn, node.binding) or len(node.children) != 1 or
            node.value not in checked.domains or node.type.root().name != node.value):
        fail('S_UNSUPPORTED', 'task byte reads require an incoming readonly Bytes root', node.token)
    raw, = node.children
    length = node.kind == 'byte_length'
    if (raw.kind != ('field' if length else 'host_index') or
            len(raw.children) != (1 if length else 2) or
            (length and raw.value != 'len')):
        fail('S_UNSUPPORTED', 'task byte read has an unsupported projection', node.token)
    root = raw.children[0]
    if root.kind != 'name' or root.value != node.binding.name:
        fail('S_UNSUPPORTED', 'task byte reads require the whole incoming root', node.token)
    hidden = {id(raw), id(root)}
    if not length:
        index = raw.children[1]
        if index.kind == 'byte_position':
            if type(index.value) is not int or not 0 <= index.value <= MAX_NUMERIC:
                fail('S_UNSUPPORTED', 'task byte position is outside word transport', index.token)
            hidden.add(id(index))
    return hidden
