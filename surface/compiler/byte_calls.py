"""Opt-in synchronous byte roots; never an owner, stored slice or implicit word."""
from .model import HostType, MutableBytesType, OutcomeType, Type, fail, unify
from .profiles import SourceProfile

# An endpoint-context limit, not a default Source numeric domain.
MAX_POSITION = 2**64 - 1


def preflight(modules, profile):
    """Classify the new writable profile from complete original declarations."""
    from .pattern_bindings import nodes
    modules = tuple(modules)
    def declared(parser, domains):
        return set(domains) | set(parser.sums) | set(parser.resources) | set(getattr(parser, 'records', {}))
    mutable = [(fn, param) for functions, parser, domains in modules
               if 'Bytes' not in declared(parser, domains)
               for fn in functions.values() for param, _ in fn.params
               if fn.annotations.get(param.text) == 'Bytes' and fn.modes.get(param.text) == 'edit']
    if not mutable:
        return
    token = mutable[0][1]
    if profile is not SourceProfile.READONLY_BYTES:
        fail('S_VIEW', 'mutable bytes require the normal Source profile', token)
    def reject(message):
        fail('S_VIEW', message, token)
    if len(modules) != 1:
        reject('mutable bytes require one standalone Source module')
    functions, parser, domains = modules[0]
    if (not hasattr(parser, 'imports') or parser.imports or
            getattr(parser, 'core_projection_groups', None) != [] or
            parser.resources or getattr(parser, 'records', {})):
        reject('mutable bytes exclude imports, projection groups, resources and records')
    names = declared(parser, domains)
    def forbidden(kind):
        if isinstance(kind, HostType):
            return True
        if isinstance(kind, OutcomeType):
            return any(forbidden(field) for _, fields in kind.variants() for field in fields)
        return kind in ('Bytes', 'Words') and kind not in names
    for kind in parser.sums.values():
        if forbidden(kind):
            reject('mutable bytes exclude view-bearing outcomes')
    for fn in functions.values():
        if fn.forwarding is not None or getattr(fn, 'lexical', None) is not None:
            reject('mutable bytes exclude static forwarding and operation units')
        if forbidden(fn.result):
            reject('incoming views cannot be returned')
        roots = [param for param, _ in fn.params if fn.annotations.get(param.text) == 'Bytes']
        if len(roots) > 1 or any(fn.modes.get(param.text) != 'edit' for param in roots):
            reject('mutable byte functions require one edit root without readonly reborrows')
        if any(forbidden(kind) for kind in fn.annotations.values() if kind != 'Bytes'):
            reject('mutable bytes exclude host and Words inputs')
        for node in nodes(fn.body):
            if node.kind in ('byte_window', 'host_capture'):
                reject('mutable byte roots must remain whole incoming descriptors')
            if node.kind == 'bind' and forbidden(node.value):
                reject('incoming views cannot be stored as locals')


def prepare(checked, parser):
    checked.window_callers = set()
    normal = checked.source_profile is SourceProfile.READONLY_BYTES
    if not normal and (checked.library is None or not checked.library.experimental_byte_views):
        return
    from .checking import is_byte_type
    functions=checked.functions.values()
    if any('Bytes' in fn.annotations.values() for fn in functions) and (
            not normal or is_byte_type(checked, 'Bytes')):
        if (checked.resources or 'Bytes' in checked.domains or 'Bytes' in checked.sums):
            fail('S_VIEW','byte experiment excludes resources and shadowed Bytes',parser.token)
        for fn in functions:
            roots=[p for p in fn.params if fn.annotations.get(p[0].text)=='Bytes']
            if len(roots)>1:
                fail('S_VIEW','byte experiment admits one incoming root per function',fn.token)


def argument(checked, node, fn, scopes, *, mutable=False):
    """Only an explicit root or a call-local half-open window may fill Bytes."""
    if mutable:
        if node.kind != 'name':
            fail('S_VIEW', 'mutable byte arguments must name their whole incoming root', node.token)
        from .readonly_views import is_mutable_byte_type
        binding = checked.lookup(scopes, node)
        if not is_mutable_byte_type(checked, binding.type.root().name):
            fail('S_VIEW', 'mutable byte arguments require the exact incoming edit capability', node.token)
        node.binding, node.type = binding, binding.type
        return
    if node.kind=='byte_window':
        if fn.body is not None and checked.source_profile is not SourceProfile.READONLY_BYTES:
            fail('S_VIEW','window arguments to Surface helpers require a later profile',node.token)
        root,first,last=node.children
        if root.kind!='name':
            fail('S_VIEW','a byte window must name its incoming root',node.token)
        ordinary=[]
        for bound in (first,last):
            if checked.source_profile is SourceProfile.READONLY_BYTES and bound.kind=='int':
                if bound.value>MAX_POSITION:
                    fail('S_CONSTANT',f'literal byte position must be within 0..{MAX_POSITION}',bound.token)
                # This is a contextual operand, not a stored or inferred value.
                bound.kind='byte_position'
            else:
                checked.expression(bound,scopes)
                ordinary.append(bound)
        if len(ordinary)==2:
            left,right=ordinary
            if left.type.root().name is None:unify(left.type,right.type,left.token)
            if right.type.root().name is None:unify(right.type,left.type,right.token)
        for bound in ordinary:
            if bound.type.root().name not in checked.domains:
                fail('S_VIEW','byte window bounds require determined numeric domains',bound.token)
            checked.stored.append(bound)
    else:
        root=node
    if root.kind!='name':
        fail('S_VIEW','read-only byte arguments must name an incoming root',root.token)
    binding=checked.lookup(scopes,root)
    from .checking import is_byte_type
    if not is_byte_type(checked, binding.type.root().name):
        fail('S_VIEW','byte input requires its exact incoming read-only root',root.token)
    root.binding=binding;root.type=binding.type
    node.binding=binding;node.type=Type('Bytes')
    if node.kind == 'byte_window' and fn.body is not None:
        checked.window_callers.add(checked.current.name)


def actual(emitter, node, env):
    root=env[node.binding]
    if node.kind!='byte_window':return root
    _,first,last=node.children
    values=[]
    for bound in (first,last):
        literal=bound.kind=='byte_position'
        value=str(bound.value) if literal else emitter.expression(bound,env)
        snapshot=emitter.slot()
        emitter.emit(f'set {snapshot} {value}',bound.token)
        if not literal:emitter.guard(snapshot,bound.type.root().name,bound.token)
        values.append(snapshot)
    start,end=values
    size,length=emitter.slot(),emitter.slot()
    emitter.emit(f'le {start} {end} else {emitter.trap}',node.token)
    emitter.emit(f'bytes.len {size} {root}',node.token)
    emitter.emit(f'le {end} {size} else {emitter.trap}',node.token)
    emitter.emit(f'sub {length} {end} {start}',node.token)
    return f'{root}[{start},{length}]'
