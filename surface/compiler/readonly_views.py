"""Source identity and exact Core carriers for synchronous incoming views."""
from dataclasses import dataclass

from .model import HostCaptureType, HostType, MutableBytesType, Type, fail
from .profiles import SourceProfile


def is_byte_type(checked, kind):
    if kind != 'Bytes':
        return False
    if checked.source_profile is SourceProfile.READONLY_BYTES:
        return not any(kind in table for table in (checked.domains, checked.sums, checked.resources, getattr(checked, 'records', {})))
    return checked.library is not None and checked.library.experimental_byte_views


def is_mutable_byte_type(checked, kind):
    return (isinstance(kind, MutableBytesType) and
            checked.source_profile is SourceProfile.READONLY_BYTES and is_byte_type(checked, 'Bytes'))


def is_byte_view_type(checked, kind):
    return is_byte_type(checked, kind) or is_mutable_byte_type(checked, kind)


def is_word_span_type(checked, kind):
    return (kind == 'Words' and checked.source_profile is SourceProfile.READONLY_BYTES and
            not any(kind in table for table in (checked.domains, checked.sums, checked.resources, getattr(checked, 'records', {}))))


def readonly_core_kind(checked, kind):
    # Historical carrier helper: physical borrowing does not imply read access.
    if is_mutable_byte_type(checked, kind):
        return 'mutbytes'
    if isinstance(kind, HostCaptureType):
        return kind.core
    if isinstance(kind, HostType):
        return kind.name
    if is_byte_type(checked, kind):
        return 'bytes'
    if is_word_span_type(checked, kind):
        return 'span'
    return None


def is_readonly_type(checked, kind):
    return readonly_core_kind(checked, kind) is not None


def preflight_word_windows(groups):
    """Require current lexical authority before a window graph is linked."""
    from .pattern_bindings import nodes
    groups = tuple(groups)
    if not any('Words' not in group.declared and any(
            kind == 'Words' for fn in group.functions.values() for kind in fn.annotations.values())
            for group in groups):
        return
    window = next((node for group in groups for fn in group.functions.values()
                   for node in nodes(fn.body) if node.kind == 'byte_window'), None)
    if window is None:
        return
    if len(groups) == 1:
        group, = groups
        if (group.public is None or group.imports is None or group.imports or
                group.projections is None or group.projections):
            fail('S_VIEW', 'Words windows require complete standalone module authority', window.token)
        return
    _word_window_modules(groups, window.token)


def _word_module_authority(groups, token, message, *, source_dag=False):
    from .count_iteration import _annotations, _carrier, _has
    from .module_graph import source_bodies, source_root
    source_dag = source_dag and source_bodies(groups)

    def require(value):
        if not value:
            fail('S_VIEW', message, token)

    if not source_dag:
        require(len(groups) == 2)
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
        require(not any(_carrier(kind, group.declared, ('Bytes',)) or
                        _has(kind, lambda ty: isinstance(ty, HostType))
                        for kind in _annotations(group)))
    if source_dag:
        root = source_root(groups, require)
        for group in groups:
            for fn in group.functions.values():
                require(all(fn.modes.get(formal) == 'view' for formal, kind in fn.annotations.items()
                            if _carrier(kind, group.declared, ('Words',))))
        require(any(name in root.public and any(
            _carrier(kind, root.declared, ('Words',)) for kind in fn.annotations.values())
            for name, fn in root.functions.items()))
        return root
    clients = [group for group in groups if group.aliases]
    require(len(clients) == 1 and len(clients[0].aliases) == 1)


def _word_window_modules(groups, token):
    message = 'Words windows require complete two-module Source authority'
    if _word_module_authority(groups, token, message, source_dag=True) is not None:
        return
    from .word_forwarding import preflight_word_forwarding
    forwarded = preflight_word_forwarding(groups) or frozenset()

    def require(value):
        if not value:
            fail('S_VIEW', message, token)

    for group in groups:
        public_views = []
        for name, fn in group.functions.items():
            alias = (group.module, fn.name) in forwarded
            require((fn.forwarding is None or alias) and getattr(fn, 'lexical', None) is None)
            roots = [formal for formal, kind in fn.annotations.items()
                     if kind == 'Words' and 'Words' not in group.declared]
            if name in group.public and (roots or alias):
                require(alias or (fn.body is not None and len(roots) == 1 and fn.modes.get(roots[0]) == 'view'))
                public_views.append(name)
        require(public_views)


def prepare_word_spans(checked, parser, groups):
    kinds = {readonly_core_kind(checked, annotation)
             for fn in checked.functions.values() for annotation in fn.annotations.values()}
    checked.has_word_spans = 'span' in kinds
    if not checked.has_word_spans:
        return
    if any(fn.forwarding is not None and any(is_word_span_type(checked, kind)
           for kind in fn.annotations.values()) for fn in checked.functions.values()):
        from .word_forwarding import preflight_word_forwarding
        preflight_word_forwarding(groups)
    preflight_word_windows(groups)
    token = next(param for fn in checked.functions.values() for param, _ in fn.params
                 if is_word_span_type(checked, fn.annotations.get(param.text)))
    if 'bytes' in kinds:
        fail('S_VIEW', 'the first Words profile excludes builtin Bytes/Words mixtures across the Source graph', token)
    if checked.resources:
        fail('S_VIEW', 'the first Words profile excludes resource mixtures', token)
    for fn in checked.functions.values():
        roots = [token for token, _ in fn.params if is_word_span_type(checked, fn.annotations.get(token.text))]
        if len(roots) > 1:
            fail('S_VIEW', 'the first Words profile admits at most one incoming root per function', fn.token)


def word_span_argument(checked, node, fn, scopes):
    root = node
    if node.kind == 'byte_window':
        # Provider metadata and checked Source bodies have separate authority.
        from .core_calls import OutcomeCall
        plan = checked.externals.get(fn.name)
        if fn.body is None and fn.name not in checked.package_calls:
            if not isinstance(plan, OutcomeCall):
                fail('S_VIEW', 'Words arguments must name their whole incoming root', node.token)
            if len(plan.readonly_inputs) != 1 or plan.readonly_types != ((plan.readonly_inputs[0], 'span'),):
                fail('S_VIEW', 'Words windows require an exact retained Core span provider', node.token)
        else:
            # A Source helper needs its own checked frame, including inline requests.
            checked.window_callers.add(checked.current.name)
        root = node.children[0]
    if root.kind != 'name':
        fail('S_VIEW', 'Words arguments must name their whole incoming root', node.token)
    binding = checked.lookup(scopes, root)
    if not is_word_span_type(checked, binding.type.root().name):
        fail('S_VIEW', 'Words requires its exact incoming read-only word-span root', node.token)
    root.binding, root.type = binding, Type('Words')
    node.binding, node.type = binding, Type('Words')
    if node.kind == 'byte_window':
        from .byte_calls import window_bounds
        window_bounds(checked, node, scopes, noun='word-span')


@dataclass(frozen=True)
class SpanWindow:
    """Internal snapshots; creating this value does not open a Core child."""
    parent: str
    first: str
    count: str


def word_span_actual(emitter, node, env):
    if node.kind != 'byte_window':
        return env[node.binding]
    from .byte_calls import window_geometry
    return SpanWindow(*window_geometry(emitter, node, env, core_kind='span'))
