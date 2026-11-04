"""Opt-in synchronous byte roots; never an owner, stored slice or implicit word."""
from .model import Type, fail, unify
from .profiles import SourceProfile

# An endpoint-context limit, not a default Source numeric domain.
MAX_POSITION = 2**64 - 1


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


def argument(checked, node, fn, scopes):
    """Only an explicit root or a call-local half-open window may fill Bytes."""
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
