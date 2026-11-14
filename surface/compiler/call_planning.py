"""Opt-in bounded call expansion; selection adds no type or ABI authority."""
from .model import Diagnostic, fail
from .pattern_bindings import nodes

LIMIT = 128
EMISSION_LIMITS = frozenset(('generated slot budget exceeded',
                            'generated instruction budget exceeded',
                            'call expansion budget exceeded'))


def expansion_counts(checked, entry):
    """Count authored call occurrences on the DAG, saturating without expansion."""
    fn = checked.host_entry(entry)
    bodies = {name: tuple(nodes(f.body)) for name, f in checked.functions.items()}
    if (checked.library is not None or checked.externals or checked.resources or checked.records or
            checked.sums or checked.host_schemas or hasattr(checked, 'operation_profile') or
            any(f.body is None or any(k.root().name != 'Bool' and k.root().name not in checked.domains
                for k in f.parameter_types) or f.result != 'Bool' and f.result not in checked.domains
                for f in checked.functions.values()) or
            any(n.kind == 'for' for body in bodies.values() for n in body)):
        fail('S_UNSUPPORTED', 'automatic call planning requires a pure scalar Source graph without count iteration', fn.token)
    reachable, pending = set(), [entry]
    while pending:
        name = pending.pop()
        if name not in reachable:
            reachable.add(name); pending.extend(checked.calls[name])
    counts = {}
    for name in sorted(reachable, key=lambda n: checked.call_heights[n]):
        count = 1
        for node in bodies[name]:
            if node.kind == 'call' and node.value in checked.functions:
                count = min(LIMIT + 1, count + counts[node.value])
        counts[name] = count
    return counts


def emit_auto(checked, entry, *, export_name=None):
    from .lowering import Emitter
    from .shared import emit_shared
    counts = expansion_counts(checked, entry)
    count = counts[entry]
    reason = 'within-budget'
    if count > LIMIT:
        text, mapping = emit_shared(checked, entry, export_name=export_name)
        selected, reason = 'shared', 'expansion-limit'
    else:
        try:
            text, mapping = Emitter(checked).program_export(entry, export_name=export_name)
            selected = 'inline'
        except Diagnostic as inline_error:
            if inline_error.code != 'S_LIMIT' or inline_error.message not in EMISSION_LIMITS:
                raise
            try:
                text, mapping = emit_shared(checked, entry, export_name=export_name)
            except Diagnostic as shared_error:
                if shared_error.code != 'S_LIMIT':
                    raise
                fail('S_LIMIT', f'inline: {inline_error.message}; shared: {shared_error.message}', shared_error.token)
            selected, reason = 'shared', 'inline-limit'
    return text, mapping, dict(selected=selected, reason=reason, expansions_capped=count)
