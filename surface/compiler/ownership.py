"""Bounded source custody checks; complete generated programs still need Core admission."""
from .frontend import ResultType, fail


def check_ownership(checked):
    # Live obligations are ordered by acquisition. Consuming only the last
    # entry preserves the existing nested trap-cleanup continuations.
    acquiring = {name for name, plan in checked.externals.items() if getattr(plan, 'mode', None) == 'acquire'}
    owning = set(acquiring)
    for _ in checked.functions:
        owning |= {name for name, callees in checked.calls.items() if callees & owning}

    def error(message, node):
        fail('S_RESOURCE', message, node.token)

    def expression(node, live):
        if node.kind == 'binary' and node.value in ('&&', '||'):
            live = expression(node.children[0], live)
            right = expression(node.children[1], live)
            if right != live:
                error('short-circuit paths disagree about owner custody', node)
            return live
        for child in node.children:
            live = expression(child, live)
        if node.kind == 'call':
            plan = checked.externals.get(node.value)
            mode = getattr(plan, 'mode', None)
            if mode == 'acquire':
                if len(live) >= 2:
                    error('at most two simultaneous owners are admitted', node)
            elif mode in ('edit', 'take', 'transition'):
                arg = node.children[plan.inputs.index(plan.owner)]
                if arg.binding not in live:
                    error('owner is unavailable or already consumed', arg)
                if mode in ('take', 'transition'):
                    if arg.binding != live[-1]:
                        error('consume the innermost live owner first', arg)
                    live = live[:-1]
            elif live and node.value in owning:
                error('a helper acquiring another owner requires a nested-owner profile', node)
            else:
                fn = checked.functions.get(node.value)
                if fn is not None and fn.body is not None:
                    for arg, kind in zip(node.children, fn.parameter_types):
                        if kind.root().name in checked.resources and arg.binding not in live:
                            error('helper owner is unavailable or already consumed', arg)
        if node.kind == 'propagate' and live != expected_exit:
            error('propagation can abandon a live owner; finalize explicitly first', node)
        return live

    def join(states, node):
        continuing = [s for s in states if s is not None]
        if not continuing:
            return None
        if any(s != continuing[0] for s in continuing):
            error('continuing branches disagree about owner custody', node)
        return continuing[0]

    def statements(nodes, live, loop_entry=None):
        for node in nodes:
            if node.kind in ('bind', 'assign', 'return'):
                live = expression(node.children[0], live)
                if node.kind == 'return':
                    if live != expected_exit:
                        error('ordinary return must retain the helper input owner' if expected_exit else
                              'ordinary return must consume the live owner', node)
                    return None
            elif node.kind == 'if':
                live = expression(node.children[0], live)
                live = join([statements(branch, live, loop_entry) for branch in node.children[1:]], node)
                if live is None:
                    return None
            elif node.kind == 'match':
                value = node.children[0]
                live = expression(value, live)
                kind = value.type.root().name
                acquire = isinstance(kind, ResultType) and kind.ok in checked.resources
                transition = getattr(checked.externals.get(value.value), 'mode', None) == 'transition'
                if acquire or transition:
                    if loop_entry is not None:
                        error('acquisition inside a loop requires a separate profile', node)
                    node.kind = 'transition_match' if transition else 'owner_match'
                states = []
                for arm in node.value:
                    arm_live = live
                    owner = next((binding for binding in arm.binding if binding is not None and
                                  binding.type.root().name in checked.resources), None) if acquire or transition else None
                    if owner:
                        arm_live = live + (owner,)
                    state = statements(arm.children, arm_live, loop_entry)
                    if owner and state is not None and owner in state:
                        error('owner must be consumed before leaving its acquisition arm', arm)
                    states.append(state)
                live = join(states, node)
                if live is None:
                    return None
            elif node.kind == 'while':
                if expression(node.children[0], live) != live:
                    error('loop condition must preserve entry owner custody', node)
                after = statements(node.children[1], live, live)
                if after is not None and after != live:
                    error('loop back edge must preserve entry owner custody', node)
            elif node.kind in ('break', 'continue'):
                if live != loop_entry:
                    error('loop control must preserve entry owner custody', node)
                return None
        return live

    for fn in checked.functions.values():
        if fn.body is not None:
            expected_exit = tuple(binding for binding in fn.bindings[:len(fn.params)]
                                  if binding.type.root().name in checked.resources)
            statements(fn.body, expected_exit)
