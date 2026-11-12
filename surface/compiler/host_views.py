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
    """Preserve the one-hop descriptor used by existing internal clients."""
    descriptor = path(checked, node, scopes)
    if descriptor is None or len(descriptor[1]) != 1:
        return None
    binding, steps, physical = descriptor
    host, member, _ = steps[0]
    return binding, host, member, physical


def path(checked, node, scopes, *, depth=0):
    """Resolve a finite scalar leaf path; intermediate hosts never become values."""
    base, count = node, 0
    while base.kind == 'field':
        count += 1
        if depth + count > 64:
            fail('S_LIMIT', 'host field path exceeds semantic expression depth 64', node.token)
        base = base.children[0]
    if not count or base.kind != 'name':
        return None
    binding = checked.lookup(scopes, base)
    kind = binding.type.root().name
    if not isinstance(kind, HostType):
        return None
    # Count the complete spine before allocating the descriptor.
    fields, cursor = [], node
    while cursor.kind == 'field':
        fields.append(cursor)
        cursor = cursor.children[0]
    schemas = {row['name']: row for row in checked.host_schemas}
    host, steps = kind.name, []
    for index, item in enumerate(reversed(fields)):
        schema = schemas.get(host)
        if schema is None:
            fail('S_TYPE', f'missing checked host schema for {host}', item.token)
        member = next((row for row in schema['fields'] if row['name'] == item.value), None)
        if member is None:
            fail('S_TYPE', f'unknown host field {host}.{item.value}', item.token)
        ty = member['type']
        steps.append((host, item.value, ty.get('name')))
        if index == count - 1:
            if ty not in ({'kind': 'word'}, {'kind': 'bool'}):
                fail('S_UNSUPPORTED', 'host paths require a word or Bool leaf', item.token)
            return binding, tuple(steps), ty['kind']
        if ty.get('kind') != 'host-record':
            fail('S_TYPE', 'host path intermediates require checked host records', item.token)
        host = ty['name']
