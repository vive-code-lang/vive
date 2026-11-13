"""Current lexical authority for bounded readonly Words library aliases."""
from .model import fail
from .pattern_bindings import nodes


def roots(group, fn):
    return [name for name, kind in fn.annotations.items()
            if kind == 'Words' and 'Words' not in (group.declared or ())]


def preflight_word_forwarding(groups):
    groups = tuple(groups)
    aliases = [(group, fn) for group in groups for fn in group.functions.values()
               if fn.forwarding is not None]
    if not aliases or not any(roots(group, fn) for group in groups for fn in group.functions.values()):
        return
    by_module = {group.module: group for group in groups if type(group.module) is str}
    token = aliases[0][1].token
    from .readonly_views import _word_module_authority
    message = 'Words forwarding requires complete two-module current authority'
    # Malformed authority cannot turn an unresolved target into a scalar bypass.
    malformed = any(type(group.declared) is not set or type(group.module) is not str or type(group.public) is not frozenset or
                    type(group.imports) is not frozenset or type(group.projections) is not tuple or
                    type(group.aliases) is not tuple for group in groups)
    if not malformed:
        malformed = any(type(pair) is not tuple or len(pair) != 2 or
                        not all(type(name) is str and name for name in pair) or
                        pair[1] not in by_module or pair[1] == group.module
                        for group in groups for pair in group.aliases)
    if not malformed:
        malformed = any(group.imports != frozenset(alias for alias, _ in group.aliases) or
                        len({alias for alias, _ in group.aliases}) != len(group.aliases)
                        for group in groups)
    if malformed:
        _word_module_authority(groups, token, message)

    def lookup(group, declaration):
        parts = declaration.target.text.split('.')
        if len(parts) == 1:
            target_group, name = group, parts[0]
        elif len(parts) == 2:
            target_group = by_module.get(dict(group.aliases).get(parts[0]))
            name = parts[1]
        else:
            return None
        if target_group is None:
            return None
        target = target_group.functions.get(name) or target_group.functions.get(target_group.module + '.' + name)
        return (target_group, target) if target is not None else None

    def word_target(group, fn, seen):
        if roots(group, fn):
            return True
        key = (group.module, fn.name)
        if fn.forwarding is None or key in seen:
            return False
        selected = lookup(group, fn.forwarding)
        return selected is not None and word_target(*selected, seen | {key})

    # An unresolved qualified selector cannot hide a Words graph's missing edges.
    # It still receives no target authority from this conservative classification.
    selected = [(group, fn) for group, fn in aliases if word_target(group, fn, set()) or
                (len(fn.forwarding.target.text.split('.')) == 2 and lookup(group, fn.forwarding) is None)]
    if not selected:
        return
    token = selected[0][1].token
    _word_module_authority(groups, token, message)
    if any(node.kind == 'for' for group in groups for fn in group.functions.values()
           for node in nodes(fn.body)):
        fail('S_VIEW', 'Words forwarding excludes count loops', token)
    for group, fn in selected:
        declaration = fn.forwarding
        found = lookup(group, declaration)
        if found is None or len(declaration.target.text.split('.')) != 2:
            fail('S_FORWARD', 'Words forwarding requires one direct imported Source target', declaration.target)
        target_group, target = found
        if target.name not in target_group.public:
            fail('S_VISIBILITY', 'Words forwarding target is not public in its declaring module', declaration.target)
        if target.body is None or target.forwarding is not None or getattr(target, 'lexical', None) is not None:
            fail('S_FORWARD', 'Words forwarding target requires an ordinary defined Source body', declaration.target)
        incoming = roots(target_group, target)
        if len(incoming) != 1 or target.modes.get(incoming[0]) != 'view':
            fail('S_VIEW', 'Words forwarding requires one exact readonly incoming root', declaration.target)
        bound = {formal.text: value for formal, value in declaration.bindings}
        parameters = [formal.text for formal, _ in target.params]
        if not bound.keys() <= set(parameters) or len(bound) != len(declaration.bindings):
            fail('S_FORWARD', 'forwarding bindings must name distinct target formals', declaration.target)
        root, = incoming
        if root in bound:
            fail('S_FORWARD', 'Words roots cannot be bound to forwarding literals', bound[root].token)
        if fn.annotations:
            # Linked aliases have synthesized bodies; revalidate their current
            # original declaration instead of treating that body as authority.
            expected = {name: target.annotations[name] for name in parameters if name not in bound}
            if ([formal.text for formal, _ in fn.params] != list(expected) or
                    fn.annotations != expected or fn.result != target.result or
                    fn.modes != {root: 'view'}):
                fail('S_VIEW', 'Words forwarding inferred contract differs from its current target', fn.token)
            body = fn.body
            if not body or len(body) != 1 or body[0].kind != 'return' or len(body[0].children) != 1:
                fail('S_VIEW', 'Words forwarding requires its current generated call', fn.token)
            call = body[0].children[0]
            if call.kind != 'call' or call.value != target.name or len(call.children) != len(parameters):
                fail('S_VIEW', 'Words forwarding generated target differs from its declaration', fn.token)
            for name, actual in zip(parameters, call.children):
                expected_arg = bound.get(name)
                kind, value = ((expected_arg.kind, expected_arg.value) if expected_arg is not None
                               else ('name', name))
                if actual.kind != kind or actual.value != value:
                    fail('S_VIEW', 'Words forwarding arguments differ from its current declaration', actual.token)
    # Before expansion the alias has no signature. Only the actual validated
    # target above establishes its eligibility for a word-window module graph.
    return frozenset((group.module, fn.name) for group, fn in selected)
