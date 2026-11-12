"""Bounded explicit incoming host identities and their checked schema closure."""
from .model import HostType, OutcomeType, Token, Type, fail
from .profiles import SourceProfile


def contains_host(kind):
    return isinstance(kind, HostType) or (isinstance(kind, OutcomeType) and any(
        contains_host(field) for _, fields in kind.variants() for field in fields))


def preflight(groups, profile):
    """Inspect the complete lexical graph before resource/provider dispatch.

    Each group contains its functions, sums, resources, and lexical type names.
    Unreachable imports still count; an ordinary domain named Words does not.
    """
    groups = tuple(groups)
    roots = [(fn, token, fn.annotations.get(token.text))
             for functions, _, _, _ in groups for fn in functions.values()
             for token, _ in fn.params if isinstance(fn.annotations.get(token.text), HostType)]
    for functions, sums, _, _ in groups:
        for fn in functions.values():
            if contains_host(fn.result):
                fail('S_UNSUPPORTED', 'host roots cannot be returned or carried in outcomes', fn.token)
            if any(contains_host(ty) and not isinstance(ty, HostType) for ty in fn.annotations.values()):
                fail('S_UNSUPPORTED', 'host roots cannot be carried in outcomes', fn.token)
        for kind in sums.values():
            if contains_host(kind):
                fn = next(iter(functions.values()), None)
                fail('S_UNSUPPORTED', 'host roots cannot be carried in outcomes',
                     fn.token if fn is not None else Token(kind.name, 1, 1))
    if not roots:
        return
    token = roots[0][1]
    if profile is not SourceProfile.READONLY_BYTES:
        fail('S_UNSUPPORTED', 'host type references require the normal checked Source profile', token)
    for functions, _, resources, declared in groups:
        if resources or any(annotation in ('Bytes', 'Words') and annotation not in declared
                            for fn in functions.values() for annotation in fn.annotations.values()):
            fail('S_VIEW', 'the first host profile excludes builtin Bytes, Words and resource mixtures across the Source graph', token)


def prepare(checked, parser):
    checked.host_schemas = []
    groups = [(checked.functions, checked.sums, checked.resources,
               set(checked.domains) | set(checked.sums) | set(checked.resources))]
    preflight(groups, checked.source_profile)
    roots = []
    token = None
    for fn in checked.functions.values():
        inputs = [(param, fn.annotations.get(param.text)) for param, _ in fn.params
                  if isinstance(fn.annotations.get(param.text), HostType)]
        if len(inputs) > 2:
            fail('S_VIEW', 'the first host profile admits at most two incoming roots per function', fn.token)
        if inputs and fn.core_target is not None:
            fail('S_LIBRARY', 'host prototypes require exact provider names, not explicit instances', fn.token)
        for param, kind in inputs:
            token = token or param
            if fn.modes.get(param.text) != 'view':
                fail('S_VIEW', 'host roots require explicit view access', param)
            roots.append(kind.name)
    if not roots:
        return
    if checked.library is None or not checked.library.provider.source_host_bindings:
        fail('S_LIBRARY', 'explicit host types require a checked Source host provider', token)
    from .host_schemas import build_host_schemas
    try:
        checked.host_schemas = build_host_schemas(checked.library.provider.interface, roots)
    except ValueError as error:
        fail('S_TYPE', str(error), token)


def argument(checked, node, expected, scopes):
    if node.kind != 'name':
        fail('S_VIEW', 'host arguments must name their whole incoming root', node.token)
    binding = checked.lookup(scopes, node)
    if binding.type.root().name is None:
        fail('S_SIGNATURE', 'host helper inputs require explicit host annotations', node.token)
    if binding.type.root().name != expected:
        fail('S_TYPE', f'host argument requires exact {expected}', node.token)
    node.binding, node.type = binding, Type(expected)


def field(checked, node, scopes):
    """Resolve one incoming host leaf by actual binding and checked schema.

    None leaves ordinary Source record projection with its existing checker.
    This descriptor grants no raw numeric domain and no host purity fact.
    """
    if node.kind != 'field' or node.children[0].kind != 'name':
        return None
    base = node.children[0]
    binding = checked.lookup(scopes, base)
    kind = binding.type.root().name
    if not isinstance(kind, HostType):
        return None
    schema = next((row for row in checked.host_schemas if row['name'] == kind.name), None)
    if schema is None:
        fail('S_TYPE', f'missing checked host schema for {kind.name}', base.token)
    member = next((row for row in schema['fields'] if row['name'] == node.value), None)
    if member is None:
        fail('S_TYPE', f'unknown host field {kind.name}.{node.value}', node.token)
    if member['type'] not in ({'kind': 'word'}, {'kind': 'bool'}):
        fail('S_UNSUPPORTED', 'host fields admit direct word or Bool leaves only', node.token)
    return binding, kind.name, node.value, member['type']['kind']
