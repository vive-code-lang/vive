"""Opt-in synchronous byte roots; never an owner, stored slice or implicit word."""
from .model import HostType, MutableBytesType, OutcomeType, Type, fail, unify
from .profiles import SourceProfile

# An endpoint-context limit, not a default Source numeric domain.
MAX_POSITION = 2**64 - 1


def preflight(modules, profile, *, groups=None):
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
    if groups is None:
        reject('mutable bytes require complete parsed module authority')
    groups = tuple(groups)
    if len(groups) == 1:
        group, = groups
        if (group.public is None or group.imports is None or group.imports or
                group.projections is None or group.projections):
            reject('mutable bytes require complete standalone module authority')
    else:
        from .count_iteration import _byte_modules
        _byte_modules(groups, mutable[0][0])
        clients = [group for group in groups if group.aliases]
        if any(fn.body is None and fn.forwarding is None
               for client in clients for fn in client.functions.values()):
            reject('mutable byte clients require Source wrappers or forwarding declarations')
    if any(parser.resources for _, parser, _ in modules):
        reject('mutable bytes exclude resources')
    if any(getattr(parser, 'records', {}) for _, parser, _ in modules):
        from .module_graph import source_bodies
        if not source_bodies(groups, allow_records=True):
            reject('mutable byte records require Source helper bodies')
    for functions, parser, domains in modules:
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
            if getattr(fn, 'lexical', None) is not None:
                reject('mutable bytes exclude operation units')
            if fn.forwarding is not None and (len(groups) != 2 or
                    fn.forwarding.branches is not None or not any(
                        group.aliases and group.functions.get(fn.name) is fn for group in groups)):
                reject('mutable byte forwarding requires the checked client import')
            if forbidden(fn.result):
                reject('incoming views cannot be returned')
            roots = [param for param, _ in fn.params if fn.annotations.get(param.text) == 'Bytes']
            if len(roots) > 1 or any(fn.modes.get(param.text) not in ('edit', 'view') for param in roots):
                reject('byte functions require one explicit edit or view root')
            if any(forbidden(kind) for kind in fn.annotations.values() if kind != 'Bytes'):
                reject('mutable bytes exclude host and Words inputs')
            for node in nodes(fn.body):
                if node.kind == 'host_capture':
                    reject('mutable byte roots cannot be captured')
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


def window_bounds(checked, node, scopes, *, noun='byte'):
    """Check shared half-open endpoint syntax without granting root authority."""
    _, first, last = node.children
    ordinary = []
    for bound in (first, last):
        if checked.source_profile is SourceProfile.READONLY_BYTES and bound.kind == 'int':
            if bound.value < 0:
                fail('S_UNSUPPORTED', 'negative literal positions and byte data are outside this adapter', bound.token)
            if bound.value > MAX_POSITION:
                fail('S_CONSTANT', f'literal {noun} position must be within 0..{MAX_POSITION}', bound.token)
            # Contextual operands do not infer a stored/default numeric domain.
            bound.kind = 'byte_position'
        else:
            checked.expression(bound, scopes)
            ordinary.append(bound)
    if len(ordinary) == 2:
        left, right = ordinary
        if left.type.root().name is None:
            unify(left.type, right.type, left.token)
        if right.type.root().name is None:
            unify(right.type, left.type, right.token)
    for bound in ordinary:
        if bound.type.root().name not in checked.domains:
            fail('S_VIEW', f'{noun} window bounds require determined numeric domains', bound.token)
        checked.stored.append(bound)


def argument(checked, node, fn, scopes, *, mutable=False):
    """Only an explicit root or a call-local half-open window may fill Bytes."""
    if node.kind=='byte_window':
        if fn.body is not None and checked.source_profile is not SourceProfile.READONLY_BYTES:
            fail('S_VIEW','window arguments to Surface helpers require a later profile',node.token)
        root,first,last=node.children
        if root.kind!='name':
            fail('S_VIEW','a byte window must name its incoming root',node.token)
        window_bounds(checked, node, scopes)
    else:
        root=node
    if root.kind!='name':
        fail('S_VIEW','read-only byte arguments must name an incoming root',root.token)
    binding=checked.lookup(scopes,root)
    from .checking import is_byte_type
    from .readonly_views import is_mutable_byte_type
    parent_mutable = is_mutable_byte_type(checked, binding.type.root().name)
    valid = (parent_mutable if mutable else
             is_byte_type(checked, binding.type.root().name) or parent_mutable)
    if not valid:
        fail('S_VIEW', 'byte input requires its exact incoming access capability', root.token)
    root.binding=binding;root.type=binding.type
    node.binding=binding;node.type=binding.type if mutable else Type('Bytes')
    # A downgrade is call-local: the binding keeps its edit type, while a
    # Source helper needs an actual readonly Core frame even for a bare root.
    if fn.body is not None and (node.kind == 'byte_window' or (parent_mutable and not mutable)):
        checked.window_callers.add(checked.current.name)


def window_geometry(emitter, node, env, *, core_kind='bytes'):
    root=env[node.binding]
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
    emitter.emit(f'{core_kind}.len {size} {root}',node.token)
    emitter.emit(f'le {end} {size} else {emitter.trap}',node.token)
    emitter.emit(f'sub {length} {end} {start}',node.token)
    return root, start, length


def actual(emitter, node, env):
    if node.kind != 'byte_window':
        return env[node.binding]
    root, start, length = window_geometry(emitter, node, env)
    return f'{root}[{start},{length}]'
