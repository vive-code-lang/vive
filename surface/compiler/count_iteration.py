"""Bounded serial count-loop admission and deferred nominal obligations."""
from dataclasses import dataclass

from .model import Binding, HostType, MAX_NUMERIC, OutcomeType, ResultType, fail
from .pattern_bindings import nodes
from .profiles import SourceProfile


def _carrier(kind, declared, names=('Bytes', 'Words')):
    if isinstance(kind, str):
        return kind in names and kind not in declared
    if isinstance(kind, OutcomeType):
        return any(_carrier(field, declared, names) for _, fields in kind.variants() for field in fields)
    return False


@dataclass(frozen=True)
class Group:
    """Lexical declarations and their original parsed authority, before linking."""
    functions: dict
    sums: dict
    resources: dict
    declared: set
    public: frozenset | None = None
    imports: frozenset | None = None
    projections: tuple | None = None
    module: str | None = None
    aliases: tuple | None = None
    records: frozenset = frozenset()


def parsed_group(functions, domains, parser, *, module=None, aliases=None):
    """Shared direct/graph projection; missing authority never grants R1."""
    return Group(functions, parser.sums, parser.resources,
        set(domains) | set(parser.sums) | set(parser.resources) | set(getattr(parser, 'records', {})),
        frozenset(parser.public) if hasattr(parser, 'public') else None,
        frozenset(alias.text for _, alias in parser.imports) if hasattr(parser, 'imports') else None,
        tuple(parser.core_projection_groups) if hasattr(parser, 'core_projection_groups') else None,
        module, aliases if aliases is not None else tuple((alias.text, path.text)
            for path, alias in parser.imports) if hasattr(parser, 'imports') else None,
        frozenset(getattr(parser, 'records', {})))


@dataclass(frozen=True)
class ModulePartition:
    """Declaration partitions only; actual functions/types are rebuilt on recheck."""
    module: str
    functions: frozenset
    domains: frozenset
    sums: frozenset
    resources: frozenset
    public: frozenset
    aliases: tuple
    projections: tuple
    records: frozenset = frozenset()


def groups_for_parser(module, domains, functions, parser, *, required_token=None):
    """Reconstruct complete current linked authority, never a cached approval."""
    token = next((n.token for fn in functions.values() for n in nodes(fn.body)
                  if n.kind == 'for'), required_token)
    # Older manually constructed Linked objects have no declaration partition.
    # With no count syntax, admission never consumes this new authority.
    if token is None or not hasattr(parser, 'count_authority'):
        return (parsed_group(functions, domains, parser, module=module),)
    authority = parser.count_authority
    def require(value):
        if not value:
            fail('S_RESOURCE', 'linked count authority must partition every current declaration', token)
    require(type(authority) is tuple and authority and
            all(type(part) is ModulePartition for part in authority))
    modules = {part.module for part in authority}
    require(len(modules) == len(authority) and module in modules and
            all(type(name) is str and name for name in modules))
    tables = dict(functions=functions, domains=domains, sums=parser.sums,
                  resources=parser.resources, records=getattr(parser, 'records', {}))
    for category, table in tables.items():
        covered = set()
        for part in authority:
            names = getattr(part, category)
            require(type(names) is frozenset and all(type(name) is str and name for name in names))
            require(not (covered & names) and names <= table.keys())
            if category != 'functions':
                require(all(name.startswith(part.module + '.') for name in names))
            else:
                require(all(fn.name == name for name, fn in table.items() if name in names))
                require(all('.' not in name if part.module == module else
                            name.startswith(part.module + '.') for name in names))
            if category == 'records':
                from .model import RecordType
                require(all(isinstance(table[name], RecordType) and table[name].name == name for name in names))
            covered.update(names)
        require(covered == table.keys())
    result = []
    for part in authority:
        local = part.functions | part.domains | part.sums | part.resources | part.records
        require(type(part.public) is frozenset and part.public <= local)
        require(type(part.aliases) is tuple and type(part.projections) is tuple)
        require(all(type(pair) is tuple and len(pair) == 2 and
                    all(type(x) is str and x for x in pair) and pair[1] in modules
                    for pair in part.aliases))
        require(len({pair[0] for pair in part.aliases}) == len(part.aliases))
        result.append(Group({name: fn for name, fn in functions.items() if name in part.functions},
            {name: ty for name, ty in parser.sums.items() if name in part.sums},
            {name: terminal for name, terminal in parser.resources.items() if name in part.resources},
            set(part.domains | part.sums | part.resources | part.records), part.public,
            frozenset(name for name, _ in part.aliases), part.projections,
            part.module, part.aliases, part.records))
    return tuple(result)


def _opaque_modules(groups, resource_groups, syntax, loop):
    """Canonical opaque families used under the unchanged one-live-owner profile."""
    if any(type(group.module) is not str or not group.module or
           type(group.public) is not frozenset or type(group.imports) is not frozenset or
           type(group.aliases) is not tuple or type(group.projections) is not tuple
           for group in groups):
        fail('S_RESOURCE', 'opaque count modules require complete parsed module authority', loop.token)
    declared = {group.module + '.' + name if not name.startswith(group.module + '.') else name
                for group in groups for name in group.declared}
    def canonical(group, kind):
        if not isinstance(kind, str) or kind == 'Bool':
            return kind
        if kind in declared:
            return kind
        if kind in group.declared:
            return group.module + '.' + kind
        if '.' in kind:
            alias, member = kind.split('.', 1)
            target = dict(group.aliases).get(alias)
            if target is not None:
                return target + '.' + member
        return kind
    families = {}
    for group in resource_groups:
        for name, terminal in group.resources.items():
            owner = canonical(group, name)
            if name not in group.public:
                fail('S_RESOURCE', 'count modules require opaque public resource families', loop.token)
            if owner in families:
                fail('S_RESOURCE', 'opaque count modules require unique canonical resource families', loop.token)
            finalizer = group.functions.get(terminal.text)
            if finalizer is None or finalizer.body is not None or finalizer.core_target is None:
                fail('S_RESOURCE', 'opaque count modules require an explicit checked finalizer', loop.token)
            families[owner] = group
    if any(node.kind == 'failure_scope' for node in syntax):
        fail('S_SCOPE', 'opaque count modules exclude failure scopes', loop.token)
    def owns(group, kind):
        return isinstance(kind, str) and canonical(group, kind) in families
    def owner_names(group, kind):
        if owns(group, kind):
            yield canonical(group, kind)
        elif isinstance(kind, OutcomeType):
            for _, fields in kind.variants():
                for field in fields:
                    yield from owner_names(group, field)
    for group in groups:
        if any(_has(kind, lambda field: owns(group, field)) for kind in group.sums.values()):
            fail('S_RESOURCE', 'opaque count modules exclude stored owning sums and transitions', loop.token)
        for fn in group.functions.values():
            roles = (*fn.annotations.values(), fn.result)
            if fn.body is None:
                for owner in dict.fromkeys(owner for kind in roles for owner in owner_names(group, kind)):
                    owner_group = families[owner]
                    if group is not owner_group:
                        fail('S_VISIBILITY', f'only {owner_group.module} may bind Core operations for {owner}', fn.token)
            if _has(fn.result, lambda field: owns(group, field)) and not (
                    isinstance(fn.result, ResultType) and owns(group, fn.result.ok) and
                    not owns(group, fn.result.err) and fn.body is None):
                fail('S_RESOURCE', 'opaque count results require a defining ordinary acquisition prototype', fn.token)
            if not any(node.kind == 'for' for node in nodes(fn.body)):
                continue
            inputs = [name for name, kind in fn.annotations.items() if owns(group, kind)]
            if (fn.body is None or fn.core_target is not None or
                    len(inputs) != 1 or fn.modes.get(inputs[0]) != 'edit'):
                fail('S_RESOURCE', 'count loops require an ordinary retained-edit helper', loop.token)
    return True


def _annotations(group):
    kinds = [kind for fn in group.functions.values() for kind in (*fn.annotations.values(), fn.result)]
    kinds.extend(group.sums.values())
    kinds.extend(node.value for fn in group.functions.values() for node in nodes(fn.body) if node.kind == 'bind')
    return kinds


def _byte_non_inputs(group):
    """Only a bare incoming Bytes annotation may enter normal view checking."""
    kinds = [fn.result for fn in group.functions.values()]
    kinds.extend(kind for fn in group.functions.values() for kind in fn.annotations.values()
                 if kind != 'Bytes')
    kinds.extend(group.sums.values())
    kinds.extend(node.value for fn in group.functions.values() for node in nodes(fn.body) if node.kind == 'bind')
    return kinds


def _has(kind, predicate):
    if predicate(kind):
        return True
    return isinstance(kind, OutcomeType) and any(
        _has(field, predicate) for _, fields in kind.variants() for field in fields)


def _operation(group):
    for fn in group.functions.values():
        forwarding = getattr(fn, 'forwarding', None)
        if getattr(fn, 'lexical', None) is not None:
            return True
        if forwarding is not None and (forwarding.branches is not None or
                # Linking retains source-origin metadata on a resolved scalar
                # forwarder. Its generated body is no longer a raw operation
                # declaration, even when the original import alias was core.
                (fn.body is None and forwarding.target.text.startswith('core.') and
                 (group.imports is None or 'core' not in group.imports))):
            return True
    return False


def _byte_modules(groups, loop):
    """Validate the bounded client-to-library graph from current parsed facts."""
    from .module_graph import source_bodies, source_root
    source_dag = source_bodies(groups, allow_records=True)
    def require(value):
        if not value:
            message = ('Source byte modules require complete rooted acyclic authority' if source_dag else
                       'count/Bytes modules require complete two-module client/library authority')
            fail('S_VIEW', message, loop.token)
    from .modules import MAX_MODULES
    require(2 <= len(groups) <= MAX_MODULES if source_dag else len(groups) == 2)
    require(all(type(group.module) is str and group.module and
                type(group.declared) is set and type(group.public) is frozenset and
                type(group.imports) is frozenset and type(group.aliases) is tuple and
                type(group.projections) is tuple for group in groups))
    modules = {group.module for group in groups}
    require(len(modules) == len(groups))
    for group in groups:
        require(all(type(name) is str and name for name in
                    (*group.declared, *group.public, *group.imports)))
        require(group.public <= group.declared | group.functions.keys())
        require(group.sums.keys() <= group.declared and group.resources.keys() <= group.declared)
        require(all(name == fn.name for name, fn in group.functions.items()))
        require(all(type(pair) is tuple and len(pair) == 2 and
                    all(type(name) is str and name for name in pair) and
                    pair[1] in modules and pair[1] != group.module for pair in group.aliases))
        require(len({alias for alias, _ in group.aliases}) == len(group.aliases))
        require(group.imports == frozenset(alias for alias, _ in group.aliases))
        require(type(group.records) is frozenset and group.records <= group.declared)
        require(not group.resources and not group.projections)
        require(not any(_carrier(kind, group.declared, ('Words',)) or
                        _has(kind, lambda ty: isinstance(ty, HostType))
                        for kind in _annotations(group)))
        require(not any(_carrier(kind, group.declared, ('Bytes',))
                        for kind in _byte_non_inputs(group)))
    if source_dag:
        group = source_root(groups, require)
        require(any(name in group.public and any(
            _carrier(kind, group.declared, ('Bytes',)) and fn.modes.get(formal) in ('view', 'edit')
            for formal, kind in fn.annotations.items()) for name, fn in group.functions.items()))
        return
    clients = [group for group in groups if group.aliases]
    require(len(clients) == 1 and len(clients[0].aliases) == 1)
    # With two distinct modules, that sole edge reaches the import-free library.
    require(clients[0].aliases[0][1] != clients[0].module)
    def byte_api(group, name, fn):
        if name not in group.public:
            return False
        if fn.body is None:
            forwarding = getattr(fn, 'forwarding', None)
            if forwarding is None or forwarding.branches is not None:
                return False
            parts = forwarding.target.text.split('.')
            if len(parts) != 2:
                return False
            target_module = dict(group.aliases).get(parts[0])
            target_group = next((g for g in groups if g.module == target_module), None)
            if target_group is None or parts[1] not in target_group.public:
                return False
            target = target_group.functions.get(parts[1])
            if target is None or target.body is None:
                return False
            bound = {formal.text for formal, _ in forwarding.bindings}
            return any(_carrier(kind, target_group.declared, ('Bytes',)) and
                       target.modes.get(formal) in ('view', 'edit') and formal not in bound
                       for formal, kind in target.annotations.items())
        return any(_carrier(kind, group.declared, ('Bytes',))
                   for kind in fn.annotations.values())
    require(all(any(byte_api(group, name, fn) for name, fn in group.functions.items())
                for group in groups))


def _word_counts(groups, loop):
    """Compose counts with actual readonly Source bodies, not provider grants."""
    from .module_graph import source_bodies
    from .readonly_views import _word_module_authority
    message = 'count/Words composition requires complete owner-free readonly Source authority'

    def require(value):
        if not value:
            fail('S_VIEW', message, loop.token)

    require(source_bodies(groups))
    if len(groups) > 1:
        _word_module_authority(groups, loop.token, message, source_dag=True)
    for group in groups:
        require(type(group.public) is frozenset and type(group.imports) is frozenset and
                type(group.projections) is tuple and type(group.aliases) is tuple)
        if len(groups) == 1:
            require(not group.imports and not group.aliases)
        require(not group.resources and not group.projections)
        require(not any(_carrier(kind, group.declared, ('Bytes',)) or
                _has(kind, lambda ty: isinstance(ty, HostType)) for kind in _annotations(group)))
        non_inputs = [fn.result for fn in group.functions.values()]
        non_inputs.extend(kind for fn in group.functions.values() for kind in
                          fn.annotations.values() if kind != 'Words')
        non_inputs.extend(group.sums.values())
        non_inputs.extend(node.value for fn in group.functions.values()
                          for node in nodes(fn.body) if node.kind == 'bind')
        require(not any(_carrier(kind, group.declared, ('Words',)) for kind in non_inputs))
        for fn in group.functions.values():
            roots = [formal for formal, kind in fn.annotations.items()
                     if _carrier(kind, group.declared, ('Words',))]
            require(len(roots) <= 1 and all(fn.modes.get(formal) == 'view' for formal in roots))


def preflight(groups, profile):
    """Check complete lexical groups before expansion or profile dispatch.

    Return whether the bounded owner/count profile was selected. Legacy
    four-tuples suffice only for scalar callers; they cannot establish authority
    for resource or byte composition. No count means older profiles are unchanged.
    """
    groups = tuple(group if isinstance(group, Group) else Group(*group) for group in groups)
    syntax = list(nodes([fn.body for group in groups for fn in group.functions.values()]))
    loop = next((node for node in syntax if node.kind == 'for'), None)
    if loop is None:
        return
    if profile is not SourceProfile.READONLY_BYTES:
        fail('S_UNSUPPORTED', 'count iteration requires the normal checked Source profile', loop.token)
    resource_groups = [group for group in groups if group.resources]
    if not resource_groups and any(node.kind == 'failure_scope' for node in syntax):
        fail('S_SCOPE', 'count failure scopes require a declared ordinary resource family', loop.token)
    if any(terminal is None for group in resource_groups for terminal in group.resources.values()) or any(
            _operation(group) for group in groups):
        fail('S_OPERATION', 'count iteration excludes pending duties and private operation units', loop.token)
    if len(groups) != 1 and any(
            _carrier(kind, group.declared, ('Bytes',))
            for group in groups for kind in _annotations(group)):
        _byte_modules(groups, loop)
    if any(_carrier(kind, group.declared, ('Words',))
           for group in groups for kind in _annotations(group)):
        _word_counts(groups, loop)
    for group in groups:
        annotations = _annotations(group)
        if any(_carrier(kind, group.declared, ('Bytes',)) for kind in annotations):
            if len(groups) == 1 and (resource_groups or group.public is None or
                    group.imports is None or group.imports or group.projections is None or
                    group.projections or any(_has(kind, lambda ty: isinstance(ty, HostType))
                                             for kind in annotations)):
                fail('S_VIEW', 'count/Bytes composition requires one standalone parsed owner-free module without host or projection groups', loop.token)
            if any(_carrier(kind, group.declared, ('Bytes',)) for kind in _byte_non_inputs(group)):
                fail('S_VIEW', 'count/Bytes composition permits builtin Bytes only as an incoming parameter', loop.token)
            # Normal byte checking still enforces view access, one incoming
            # root per function, exact call roots and nonescaping expressions.
        if resource_groups and (group.projections or any(
                _has(kind, lambda ty: isinstance(ty, HostType)) for kind in annotations)):
            fail('S_VIEW', 'owner/count composition excludes host and projection-group mixtures', loop.token)
    if not resource_groups:
        return False
    if (len(groups) != 1 or any(group.imports for group in groups) or any(
            group.public is not None and group.public & group.resources.keys() for group in groups)):
        return _opaque_modules(groups, resource_groups, syntax, loop)
    if (len(groups) != 1 or len(resource_groups[0].resources) != 1 or any(
            group.public is None or group.imports is None or group.projections is None or group.imports
            for group in groups)):
        fail('S_RESOURCE', 'owner/count composition requires one standalone parsed resource family', loop.token)
    group = groups[0]
    if group.public & group.resources.keys():
        fail('S_RESOURCE', 'owner/count resource declarations must remain private', loop.token)
    owns = lambda kind: isinstance(kind, str) and kind in group.resources
    if any(_has(kind, owns) for kind in group.sums.values()):
        fail('S_RESOURCE', 'owner/count composition excludes stored owning sums and transitions', loop.token)
    explicit_family = False
    for fn in group.functions.values():
        roles = (*fn.annotations.values(), fn.result)
        owner_role = any(_has(kind, owns) for kind in roles)
        if owner_role and fn.public:
            fail('S_RESOURCE', 'owner/count boundaries exclude public owners', loop.token)
        explicit_family |= owner_role and fn.core_target is not None
        if _has(fn.result, owns) and not (isinstance(fn.result, ResultType) and
                owns(fn.result.ok) and not owns(fn.result.err) and fn.body is None):
            fail('S_RESOURCE', 'owner/count results require a private ordinary acquisition prototype', loop.token)
    if explicit_family:
        # Normal instance binding still checks every operation, closed owner
        # type and both-exit disposition. R3 does not extend the R2 marker
        # profile; inspect raw syntax before expansion can erase that boundary.
        marker = next((node for node in syntax if node.kind == 'failure_scope'), None)
        if marker is not None:
            fail('S_SCOPE', 'count failure scopes exclude explicit resource instances', marker.token)
    return True


def ordinary_owner_limit(groups):
    """Bound only already-admitted standalone implicit ordinary resource counts.

    Explicit instances and imported opaque helpers retain their separate
    one-owner qualification. This function supplies no profile admission.
    """
    if len(groups) != 1:
        return 1
    group = groups[0]
    if (len(group.resources) != 1 or group.imports or
            group.public is None or group.public & group.resources.keys()):
        return 1
    owns = lambda kind: isinstance(kind, str) and kind in group.resources
    if any(fn.core_target is not None and any(_has(kind, owns)
           for kind in (*fn.annotations.values(), fn.result))
           for fn in group.functions.values()):
        return 1
    return 4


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
        if type(low) is not int or type(high) is not int or low != 0 or not 0 <= high <= MAX_NUMERIC:
            fail('S_TYPE', 'count iteration requires a zero-based domain within scalar-0 bounds', node.children[0].token)
