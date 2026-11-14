"""Opt-in bounded call expansion; selection adds no type or ABI authority."""
from .model import Diagnostic, OutcomeType, RecordType, fail
from .pattern_bindings import nodes

LIMIT = 128
EMISSION_LIMITS = frozenset(('generated slot budget exceeded',
                            'generated instruction budget exceeded',
                            'call expansion budget exceeded'))


def expansion(checked, entry):
    """Count authored call occurrences on the DAG, saturating without expansion."""
    fn = checked.host_entry(entry)
    def copyable(kind):
        return isinstance(kind, (RecordType, OutcomeType)) or kind == 'Bool' or kind in checked.domains
    if (checked.library is not None or checked.externals or checked.resources or
            checked.host_schemas or hasattr(checked, 'operation_profile') or
            any(f.body is None or any(not copyable(k.root().name) for k in f.parameter_types)
                or not copyable(f.result) for f in checked.functions.values())):
        fail('S_UNSUPPORTED', 'automatic call planning requires a pure copyable Source graph', fn.token)
    reachable, pending = set(), [entry]
    while pending:
        name = pending.pop()
        if name not in reachable:
            reachable.add(name); pending.extend(checked.calls[name])
    counts, sites = {}, {}
    for name in sorted(reachable, key=lambda n: checked.call_heights[n]):
        count = 1
        for node in nodes(checked.functions[name].body):
            if node.kind == 'call' and node.value in checked.functions:
                sites[node.value] = sites.get(node.value, 0) + 1
                count = min(LIMIT + 1, count + counts[node.value])
        counts[name] = count
    return counts, sites


def expansion_counts(checked, entry):
    return expansion(checked, entry)[0]


def emit_auto(checked, entry, *, export_name=None):
    from .lowering import Emitter
    from .shared import emit_shared
    counts, sites = expansion(checked, entry)
    def shared():
        # Folding a singly used helper changes no other caller's frame.
        # If the fused frame hits a profile limit the complete shared plan
        # remains available with its original diagnostics.
        inline = {n for n, uses in sites.items() if uses == 1 and counts[n] == 1}
        if inline:
            try:
                return emit_shared(checked, entry, export_name=export_name, inline=inline)
            except Diagnostic as error:
                if error.code != 'S_LIMIT':
                    raise
        return emit_shared(checked, entry, export_name=export_name)
    count = counts[entry]
    reason = 'within-budget'
    if count > LIMIT:
        text, mapping = shared()
        selected, reason = 'shared', 'expansion-limit'
    else:
        try:
            text, mapping = Emitter(checked).program_export(entry, export_name=export_name)
            selected = 'inline'
        except Diagnostic as inline_error:
            if inline_error.code != 'S_LIMIT' or inline_error.message not in EMISSION_LIMITS:
                raise
            try:
                text, mapping = shared()
            except Diagnostic as shared_error:
                if shared_error.code != 'S_LIMIT':
                    raise
                fail('S_LIMIT', f'inline: {inline_error.message}; shared: {shared_error.message}', shared_error.token)
            selected, reason = 'shared', 'inline-limit'
    return text, mapping, dict(selected=selected, reason=reason, expansions_capped=count)
