"""Bounded explicit incoming host identities and their checked schema closure."""
from .model import HostCaptureType, HostType, OutcomeType, Token, Type, fail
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
    if isinstance(binding.type.root().name, HostCaptureType):
        fail('S_VIEW', 'captured host views cannot be helper actuals', node.token)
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


def resolve_path(checked, node, scopes, *, depth=0, text=False, capture=False):
    """Read current typed shapes without checking or changing index syntax."""
    base, count = node, 0
    while base.kind in ('field', 'host_index'):
        count += 1
        if depth + count > 64:
            fail('S_LIMIT', 'host field path exceeds semantic expression depth 64', node.token)
        base = base.children[0]
    if not count or base.kind != 'name':
        return None
    binding = checked.lookup(scopes, base)
    kind = binding.type.root().name
    if not isinstance(kind, (HostType, HostCaptureType)):
        return None
    # Count before allocating a descriptor; closure itself is already complete.
    spine, cursor = [], node
    while cursor.kind in ('field', 'host_index'):
        spine.append(cursor); cursor = cursor.children[0]
    schemas = {row['name']: row for row in checked.host_schemas}
    ty = kind.shape() if isinstance(kind, HostCaptureType) else {'kind': 'host-record', 'name': kind.name}
    steps, indices = [], 0
    text_indices, indexed, complex_path = 0, [], isinstance(kind, HostCaptureType)
    for offset, item in enumerate(reversed(spine)):
        if item.kind == 'host_index':
            element = ty.get('element') if ty.get('kind') == 'host-slice' else None
            if element == {'kind': 'str'}:
                if not text:
                    fail('S_UNSUPPORTED', 'host text indexing is outside the scalar path profile', item.token)
                text_indices += 1
                if text_indices > 1 or offset != count - 1:
                    fail('S_UNSUPPORTED', 'host text indexing must terminate a comparison operand', item.token)
                child = 'str'
            else:
                indices += 1
                if indices > 1:
                    fail('S_UNSUPPORTED', 'host paths admit at most one indexed element', item.token)
                if not isinstance(element, dict) or element.get('kind') != 'host-record':
                    fail('S_TYPE', 'host indexing requires a slice of host records', item.token)
                child = element['name']
            index = item.children[1]
            steps.append(('index', child, index))
            indexed.append((index, depth + count - offset))
            ty, complex_path = element, True
        elif ty.get('kind') == 'host-slice' and item.value == 'len':
            steps.append(('len', None, None))
            ty, complex_path = {'kind': 'word'}, True
        else:
            if ty.get('kind') != 'host-record':
                fail('S_TYPE', 'host path intermediates require checked host records', item.token)
            host = ty['name']; schema = schemas.get(host)
            if schema is None:
                fail('S_TYPE', f'missing checked host schema for {host}', item.token)
            member = next((row for row in schema['fields'] if row['name'] == item.value), None)
            if member is None:
                fail('S_TYPE', f'unknown host field {host}.{item.value}', item.token)
            ty = member['type']
            core = ('slice.' + ('str' if ty['element']['kind'] == 'str' else ty['element']['name'])
                    if ty.get('kind') == 'host-slice' else ty.get('name', ty['kind']))
            steps.append(('field', host, item.value, core))
    if capture:
        if ty.get('kind') not in ('host-record', 'host-slice'):
            fail('S_UNSUPPORTED', 'host captures require record or slice field leaves', node.token)
    elif ty not in ({'kind': 'word'}, {'kind': 'bool'}) and not (text and ty == {'kind': 'str'}):
        fail('S_UNSUPPORTED', 'host paths require a word, Bool or slice length leaf', node.token)
    return binding, tuple(steps), ty['kind'], tuple(indexed), complex_path


def validate_indices(checked, descriptor, scopes):
    """Check each scalar operand once after its use-site profile is selected."""
    from .byte_calls import MAX_POSITION
    for index, index_depth in descriptor[3]:
        if index.kind in ('int', 'host_position'):
            if index.value < 0:
                fail('S_UNSUPPORTED', 'negative literal positions and byte data are outside this adapter', index.token)
            if index.value > MAX_POSITION:
                fail('S_CONSTANT', f'literal host position must be within 0..{MAX_POSITION}', index.token)
            index.kind = 'host_position'
        else:
            checked.expression(index, scopes, index_depth)
            actual = index.type.root().name
            if actual is not None and actual not in checked.domains:
                fail('S_TYPE', 'host indices require a numeric domain', index.token)
            if not hasattr(checked, 'host_indices'):
                checked.host_indices = []
            checked.host_indices.append(index)
            checked.stored.append(index)


def path(checked, node, scopes, *, depth=0):
    """Resolve and check the existing scalar-only host path profile."""
    descriptor = resolve_path(checked, node, scopes, depth=depth)
    if descriptor is None:
        return None
    validate_indices(checked, descriptor, scopes)
    binding, steps, physical, _, complex_path = descriptor
    if not complex_path:
        # Preserve delivered one-hop/nested field descriptor shapes.
        steps = tuple((host, member, core if core not in ('word', 'bool') else None)
                      for _, host, member, core in steps)
    return binding, steps, physical


def text_comparison(checked, node, scopes, *, depth=0):
    """Choose direct host-text equality without speculative index checking."""
    descriptors = [resolve_path(checked, operand, scopes, depth=depth + 1, text=True)
                   for operand in node.children]
    if not any(item is not None and item[2] == 'str' for item in descriptors):
        return None
    if any(item is None or item[2] != 'str' for item in descriptors):
        fail('S_TYPE', 'host text comparison requires two direct text paths', node.token)
    for item in descriptors:
        validate_indices(checked, item, scopes)
    return tuple((item[0], item[1]) for item in descriptors)


def capture(checked, node, scopes):
    """Check a leading incoming-root initializer, publishing no Source host value."""
    base, count = node, 0
    while base.kind in ('field', 'host_index'):
        count += 1; base = base.children[0]
    if not count or base.kind != 'name':
        fail('S_UNSUPPORTED', 'host capture initializers require incoming field chains', node.token)
    root = checked.lookup(scopes, base)
    if not isinstance(root.type.root().name, HostType):
        fail('S_UNSUPPORTED', 'host capture initializers require an incoming root', base.token)
    descriptor = resolve_path(checked, node, scopes, capture=True)
    validate_indices(checked, descriptor, scopes)
    _, steps, kind, _, _ = descriptor
    core = steps[-1][1] if steps[-1][0] == 'index' else steps[-1][3]
    name = core if kind == 'host-record' else core.removeprefix('slice.')
    return HostCaptureType(kind, name, root.type.root().name.name), (root, steps)
