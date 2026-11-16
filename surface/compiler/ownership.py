"""Bounded source custody checks; complete generated programs still need Core admission."""
from .core_calls import OwnerCall, TransitionCall, VariantCall
from .model import OutcomeType, ResultType, fail


def _single_owner_selection(checked, functions):
    """Closed internal profile data, never a callback or an admission grant."""
    if type(functions) not in (tuple, set, frozenset) or any(type(n) is not str for n in functions):
        raise ValueError('single_owner_functions requires a closed collection of function names')
    names = frozenset(functions)
    if not names <= checked.functions.keys():
        raise ValueError('single_owner_functions names an unknown checked function')
    return names


def _typed_owner_producers(checked, acquiring):
    producing = set(acquiring)
    producing |= {name for name, callee in checked.functions.items()
                  if checked.owns(callee.result) or callee.result in getattr(checked, 'owned_records', {})}
    producing |= {name for name, plan in checked.externals.items()
                  if isinstance(plan, TransitionCall) or
                  (isinstance(plan, VariantCall) and
                   any(kind in checked.resources for _, fields in plan.alternatives for kind in fields))}
    for _ in checked.functions:
        producing |= {name for name, callees in checked.calls.items() if callees & producing}
    return producing


def check_ownership(checked, *, failure_site=None, entry_observer=None, single_owner_functions=()):
    """Check ordinary custody, optionally recording eligible experimental exits.

    The private planner may acknowledge a failure exit for later expansion. It
    must then re-type and re-check the complete expanded program without this
    callback; the normal Checked constructor never supplies it.

    An internal statement-entry observer may replay an already completed normal
    check. It cannot observe the planner's prospective failure acknowledgements.
    Observers are read-only consumers; their collected data must be discarded
    unless the entire ordinary walk returns successfully.

    Selected internal profiles only restrict admission. Their violations are
    deferred until every ordinary custody check succeeds, preserving its causes.
    """
    if entry_observer is not None:
        if failure_site is not None:
            raise ValueError('custody observation cannot use prospective failure exits')
        if getattr(checked, '_ownership_validated', False) is not True:
            raise ValueError('custody observation requires complete normal admission')
    single_owner = (_single_owner_selection(checked, single_owner_functions) |
                    _single_owner_selection(checked, getattr(checked, 'single_owner_functions', ())))
    profile_violations = []
    # Live obligations are ordered by acquisition. Consuming only the last
    # entry preserves the existing nested trap-cleanup continuations.
    acquiring = {name for name, plan in checked.externals.items()
                 if isinstance(plan, OwnerCall) and plan.mode == 'acquire'}
    owning = set(acquiring)
    for _ in checked.functions:
        owning |= {name for name, callees in checked.calls.items() if callees & owning}
    # Preserve the original acquire-only closure above: its existing S_RESOURCE
    # causes win. This broader typed closure applies only to the new profile.
    producing = _typed_owner_producers(checked, acquiring) if single_owner else set()
    count_resources = getattr(checked, 'count_resource_profile', False)

    def error(message, node):
        fail('S_RESOURCE', message, node.token)

    def owner_duties(kind):
        if kind in checked.resources or kind in getattr(checked, 'owned_records', {}):
            return 1
        if isinstance(kind, OutcomeType):
            # One alternative is selected, but it may carry several owners.
            # Physical vacancy/width and optimizer summaries confer no relief.
            return max((sum(t in checked.resources or t in getattr(checked, 'owned_records', {}) for t in fields)
                        for _, fields in kind.variants()), default=0)
        return 0

    def profile(live, node, produced=0, helper=False):
        if (fn.name in single_owner and not profile_violations and
                (sum(owner_duties(b.type.root().name) for b in live) + produced > 1 or helper)):
            profile_violations.append(node)

    def expression(node, live, loop_entry=None):
        if node.kind == 'binary' and node.value in ('&&', '||'):
            live = expression(node.children[0], live, loop_entry)
            right = expression(node.children[1], live, loop_entry)
            if right != live:
                error('short-circuit paths disagree about owner custody', node)
            return live
        for child in node.children:
            live = expression(child, live, loop_entry)
        def pending_duty(binding):
            plan = checked.variant_bindings.get(binding)
            if plan is None:
                return binding.type.root().name in checked.pending_resources
            return any(t in checked.pending_resources for _, fields in plan.alternatives for t in fields)
        pending = any(pending_duty(b) for b in live)
        if pending and (node.kind == 'convert' or
                        (node.kind == 'binary' and node.value in ('+', '-', '*'))):
            error('a modeled trap cannot abandon a pending duty; consume it before this operation', node)
        if node.kind == 'call':
            if count_resources and loop_entry is not None and node.value in owning:
                error('acquisition inside an active loop requires a separate profile', node)
            plan = checked.externals.get(node.value)
            mode = plan.mode if isinstance(plan, OwnerCall) else None
            if pending and node.value not in checked.operation_sinks:
                error('only the checked terminal may be called while this duty is pending', node)
            if mode == 'acquire':
                profile(live, node, produced=1)
                limit = getattr(checked, 'count_resource_owner_limit', 1) if count_resources else 4
                if len(live) >= limit:
                    error(f'at most {limit} simultaneous Source owners are admitted', node)
            elif mode == 'edit' or (plan is not None and plan.consumed_inputs):
                inputs = plan.consumed_inputs or (plan.owner,)
                for name in inputs:
                    arg = node.children[plan.inputs.index(name)]
                    if arg.binding not in live:
                        error('owner is unavailable or already consumed', arg)
                    if name in plan.consumed_inputs:
                        if arg.binding != live[-1]:
                            error('consume the innermost live owner first', arg)
                        live = live[:-1]
                if isinstance(plan, (TransitionCall, VariantCall)):
                    profile(live, node, produced=owner_duties(node.type.root().name))
            elif live and node.value in owning:
                error('a helper acquiring another owner requires a nested-owner profile', node)
            else:
                if node.value in producing:
                    profile(live, node, produced=owner_duties(node.type.root().name), helper=bool(live))
                callee = checked.functions.get(node.value)
                if callee is not None and callee.body is not None:
                    for arg, kind, (param, _) in zip(node.children, callee.parameter_types, callee.params):
                        if (kind.root().name not in checked.resources and
                                kind.root().name not in getattr(checked, 'owned_records', {}) and
                                not (isinstance(kind.root().name, ResultType) and
                                     kind.root().name in getattr(checked, 'owned_results', {}))):
                            continue
                        if arg.binding not in live:
                            error('helper owner is unavailable or already consumed', arg)
                        if (callee.name not in checked.operation_functions and
                                callee.modes.get(param.text) == 'take'):
                            if arg.binding != live[-1]:
                                error('consume the innermost live owner first', arg)
                            live = live[:-1]
        if node.kind in ('propagate', 'owned_result_propagate') and live != expected_exit:
            if failure_site is None or not failure_site(fn, node, live, expected_exit):
                error('propagation can abandon a live owner; finalize explicitly first', node)
        return live

    def join(states, node):
        continuing = [s for s in states if s is not None]
        if not continuing:
            return None
        if any(s != continuing[0] for s in continuing):
            error('continuing branches disagree about owner custody', node)
        return continuing[0]

    def statements(nodes, live, loop_entry=None, loop_node=None):
        for node in nodes:
            if entry_observer is not None:
                entry_observer(fn, node, live, expected_exit, loop_node, loop_entry)
            if node.kind == 'refuse':
                if live != expected_exit:
                    if failure_site is None or not failure_site(fn, node, live, expected_exit):
                        error('refusal must settle outstanding owner duties', node)
                return None
            if node.kind == 'scalar_task':
                if live:
                    error('scalar task scope cannot retain a live owner', node)
                return statements(node.children[2], live, loop_entry, loop_node)
            elif node.kind == 'owned_unpack':
                if loop_entry is not None:
                    error('wrapper unpack inside loops requires a separate profile', node)
                wrapper = node.children[0].binding
                if not live or live[-1] != wrapper:
                    error('wrapper is unavailable or still has an inner duty', node)
                live = live[:-1] + (node.binding[0],)
            elif node.kind == 'owned_result_return':
                value = node.children[0]
                payload = value.children[0]
                if value.value == 'Ok':
                    if not live or live[-1] != payload.binding or live[:-1] != expected_exit:
                        error('Ok return must transfer its innermost product and settle other duties', node)
                elif expression(payload, live, loop_entry) != expected_exit:
                    error('Err return cannot abandon a live owner', node)
                return None
            elif node.kind == 'owned_return_call':
                # The callee publishes directly into this function's result;
                # only its consumed inputs belong to the local duty ledger.
                remaining = expression(node.children[0], live, loop_entry)
                if remaining != expected_exit:
                    error('returned call must settle every other live duty', node)
                return None
            elif node.kind == 'owned_return':
                value = node.children[0]
                if not live or live[-1] != value.binding:
                    error('return requires its available innermost wrapper', node)
                if live[:-1] != expected_exit:
                    error('wrapper return must settle every other live duty', node)
                return None
            elif node.kind in ('bind', 'assign', 'return', 'record_bind', 'field_assign'):
                value = node.children[0]
                live = expression(value, live, loop_entry)
                if value.kind == 'owned_result_propagate':
                    if node.kind != 'bind' or loop_entry is not None:
                        error('owning propagation requires a fresh binding outside loops', node)
                    live += (node.binding,)
                    profile(live, value)
                if value.kind == 'owned_construct':
                    if node.kind != 'bind' or loop_entry is not None:
                        error('wrapper construction requires a fresh local outside loops', node)
                    owner = value.children[0].binding
                    if not live or live[-1] != owner:
                        error('wrapper construction must transfer its available innermost owner', value)
                    live = live[:-1] + (node.binding,)
                if (value.kind == 'call' and (value.type.root().name in getattr(checked, 'owned_records', {}) or
                        isinstance(value.type.root().name, ResultType) and value.type.root().name in getattr(checked, 'owned_results', {}))):
                    if node.kind != 'bind' or loop_entry is not None:
                        error('wrapper result requires a fresh local outside loops', node)
                    live += (node.binding,)
                    profile(live, value)
                if node.kind == 'bind' and node.binding in checked.variant_bindings and checked.owns(value.type.root().name):
                    if value.kind == 'name':
                        if not live or live[-1] != value.binding:
                            error('the stored alternative is unavailable or still has an inner duty', value)
                        live = live[:-1]
                    live += (node.binding,)
                    profile(live, value)
                if node.kind == 'return':
                    if live != expected_exit:
                        if failure_site is None or not failure_site(fn, node, live, expected_exit):
                            error('ordinary return must consume its take duty and retain the exact view' if operation_body else
                                  'ordinary return must retain the helper input owner' if expected_exit else
                                  'ordinary return must consume the live owner', node)
                    return None
            elif node.kind == 'if':
                live = expression(node.children[0], live, loop_entry)
                live = join([statements(branch, live, loop_entry, loop_node) for branch in node.children[1:]], node)
                if live is None:
                    return None
            elif node.kind in ('match', 'owner_match', 'transition_match', 'owned_result_match'):
                owned_result = node.kind == 'owned_result_match'
                value = node.children[0]
                live = expression(value, live, loop_entry)
                kind = value.type.root().name
                if owned_result and value.kind == 'name':
                    if not live or live[-1] != value.binding:
                        error('stored owning result is unavailable or still has an inner duty', value)
                    live = live[:-1]
                acquire = isinstance(kind, ResultType) and kind.ok in checked.resources
                transition = isinstance(checked.externals.get(value.value), TransitionCall)
                variant = (isinstance(checked.externals.get(value.value), VariantCall) if value.kind == 'call'
                           else value.binding in checked.variant_bindings)
                if variant and checked.owns(kind) and value.kind == 'name':
                    if not live or live[-1] != value.binding:
                        error('the stored alternative is unavailable or still has an inner duty', value)
                    live = live[:-1]
                if acquire or transition:
                    if loop_entry is not None:
                        error('acquisition inside a loop requires a separate profile', node)
                    node.kind = 'transition_match' if transition else 'owner_match'
                states = []
                for arm in node.value:
                    arm_live = live
                    owners = tuple(b for b in arm.binding if b is not None and (b.type.root().name in checked.resources or
                                   b.type.root().name in getattr(checked, 'owned_records', {})))
                    if acquire or transition or variant or owned_result:
                        arm_live += owners
                        profile(arm_live, value)
                    state = statements(arm.children, arm_live, loop_entry, loop_node)
                    if state is not None and any(b in state for b in owners):
                        error('owner must be consumed before leaving its acquisition arm', arm)
                    states.append(state)
                live = join(states, node)
                if live is None:
                    return None
            elif node.kind == 'while':
                if expression(node.children[0], live, live) != live:
                    error('loop condition must preserve entry owner custody', node)
                after = statements(node.children[1], live, live, node)
                if after is not None and after != live:
                    error('loop back edge must preserve entry owner custody', node)
            elif node.kind == 'for':
                # The count preheader runs once in its enclosing context. An
                # empty tuple is still an active enclosing loop, unlike None.
                if expression(node.children[0], live, loop_entry) != live:
                    error('count endpoint must preserve entry owner custody', node)
                after = statements(node.children[1], live, live, node)
                if after is not None and after != live:
                    error('count back edge must preserve entry owner custody', node)
            elif node.kind in ('break', 'continue'):
                if live != loop_entry:
                    error('loop control must preserve entry owner custody', node)
                return None
        return live

    for fn in checked.functions.values():
        if fn.body is not None:
            entry = tuple(binding for binding in fn.bindings[:len(fn.params)]
                          if binding.type.root().name in checked.resources or
                          binding.type.root().name in getattr(checked, 'owned_records', {}) or
                          isinstance(binding.type.root().name, ResultType) and
                          binding.type.root().name in getattr(checked, 'owned_results', {}))
            operation_body = fn.name in checked.operation_functions
            if operation_body:
                bindings = {b.name: b for b in entry}
                entry = tuple(bindings[n] for n in checked.operation_parameters[fn.name])
            expected_exit = (tuple(b for b in entry if b.type.root().name in checked.operation_roots) if operation_body
                             else tuple(b for b in entry if fn.modes.get(b.name) != 'take'))
            profile(entry, fn)
            statements(fn.body, entry)
    if profile_violations:
        fail('S_SCOPE', 'this function admits at most one simultaneous Source owner and no live-owner producer helper',
             profile_violations[0].token)
