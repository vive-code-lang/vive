"""Bounded serial count-loop admission and deferred nominal obligations."""
from .model import Binding, HostType, MAX_DOMAIN, OutcomeType, fail
from .pattern_bindings import nodes
from .profiles import SourceProfile


def _carrier(kind, declared):
    if isinstance(kind, str):
        return kind in ('Bytes', 'Words') and kind not in declared
    if isinstance(kind, OutcomeType):
        return any(_carrier(field, declared) for _, fields in kind.variants() for field in fields)
    return False


def preflight(groups, profile):
    """Check complete lexical (functions, sums, resources, declared-names) groups.

    This runs before resource/profile dispatch, including unreachable modules.
    No count loop means existing profiles retain their admission rules.
    """
    groups = tuple(groups)
    syntax = list(nodes([fn.body for functions, _, _, _ in groups for fn in functions.values()]))
    loop = next((node for node in syntax if node.kind == 'for'), None)
    if loop is None:
        return
    if profile is not SourceProfile.READONLY_BYTES:
        fail('S_UNSUPPORTED', 'count iteration requires the normal checked Source profile', loop.token)
    if any(node.kind == 'failure_scope' for node in syntax):
        fail('S_SCOPE', 'count iteration cannot yet mix with failure scopes in the Source graph', loop.token)
    if any(resources for _, _, resources, _ in groups):
        fail('S_RESOURCE', 'count iteration cannot yet mix with resources in the Source graph', loop.token)
    for functions, sums, _, declared in groups:
        annotations = [kind for fn in functions.values() for kind in (*fn.annotations.values(), fn.result)]
        annotations.extend(sums.values())
        annotations.extend(node.value for fn in functions.values() for node in nodes(fn.body) if node.kind == 'bind')
        if any(_carrier(kind, declared) for kind in annotations):
            fail('S_VIEW', 'count iteration excludes builtin Bytes and Words across the Source graph', loop.token)


def check(checked, node, scopes, loop_depth):
    """Check endpoint before index scope; body constraints may resolve its Type.

    count_indices tracks Binding identities; count_loops holds deferred nodes.
    Checked initialization resets both; lazy setup also supports isolated tests.
    """
    bound, body = node.children
    # Ordinary scalar expression diagnostics call a host name S_VIEW and an
    # outcome call S_UNSUPPORTED. Neither is a numeric count-loop endpoint.
    kind = None
    if bound.kind == 'name':
        kind = checked.lookup(scopes, bound).type.root().name
    elif bound.kind == 'call' and bound.value in checked.functions:
        kind = checked.functions[bound.value].result
    if isinstance(kind, (HostType, OutcomeType)):
        fail('S_TYPE', 'count iteration requires a nominal numeric endpoint', bound.token)
    checked.expression(bound, scopes)
    checked.stored.append(bound)
    index = Binding(node.value.text, node.value, bound.type)
    node.binding = index
    if not hasattr(checked, 'count_indices'):
        checked.count_indices = set()
    if not hasattr(checked, 'count_loops'):
        checked.count_loops = []
    checked.count_indices.add(index)
    checked.count_loops.append(node)
    checked.current.bindings.append(index)
    checked.statements(body, scopes + [{index.name: index}], loop_depth + 1, reuse_scope=True)
    # A range can be empty; even a constant-positive loop is not terminal here.
    return False


def validate(checked):
    """Resolve obligations after ordinary constraints, without choosing defaults."""
    for node in getattr(checked, 'count_loops', ()):
        name = node.binding.type.root().name
        if name is None:
            fail('S_INFERENCE', 'unresolved count domain; add a nominal annotation or context', node.children[0].token)
        if not isinstance(name, str) or name == 'Bool' or name not in checked.domains:
            fail('S_TYPE', 'count iteration requires a nominal numeric domain', node.children[0].token)
        low, high = checked.domains[name]
        if type(low) is not int or type(high) is not int or low != 0 or not 0 <= high <= MAX_DOMAIN:
            fail('S_TYPE', 'count iteration requires a zero-based domain within scalar-0 bounds', node.children[0].token)
