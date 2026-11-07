"""Internal selected-entry observations; no public revision or edit authority.

The caller supplies an authored index over a complete normally checked program.
Only the selected statement is retained from a second ordinary custody walk.
No CLI/context tool invokes this prototype yet.
"""
from .ownership import check_ownership

MAX_BINDINGS = 32
MAX_WALK_ENTRIES = 8192


class CustodyUnavailable(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


def contract(kind):
    return kind.api() if hasattr(kind, 'api') else kind


def collect_entry(checked, index, site, *, max_bindings=MAX_BINDINGS,
                  max_walk_entries=MAX_WALK_ENTRIES):
    """Return one internal fact set only after the whole normal walk succeeds.

    This carries no compiler/provider freshness token. It must not be exposed
    through a public context or accepted as an edit precondition on its own.
    """
    if getattr(checked, '_ownership_validated', False) is not True:
        raise CustodyUnavailable('normal-admission-required')
    index.require_current(checked)
    # The ordinary walk obtains formals from the leading checked bindings.
    # Authored lookup itself tolerates container reordering; observation cannot
    # reinterpret a moved/erased formal as an owner-free entry.
    for fn in checked.functions.values():
        parameters = [row.binding for row in index.bindings
                      if row.function is fn and row.ordinal < len(fn.params)]
        if (len(parameters) != len(fn.params) or any(
                expected is not actual for expected, actual in
                zip(parameters, fn.bindings[:len(fn.params)]))):
            raise CustodyUnavailable('normal-parameter-layout-required')
    for value, ceiling in ((max_bindings, MAX_BINDINGS),
                           (max_walk_entries, MAX_WALK_ENTRIES)):
        if type(value) is not int or not 0 <= value <= ceiling:
            raise ValueError('internal custody budget must be an integer within its ceiling')
    if not any(site.function is fn for fn in checked.functions.values()):
        raise CustodyUnavailable('unavailable-selection')
    # A generated Node can reuse an authored token while having no authored
    # before-entry event. Validate object correspondence before observing it.
    index.statement_ref(site.function, site.node)
    observations = []
    walked = 0

    def observe(fn, node, live, expected, loop_node, loop_entry):
        nonlocal walked
        walked += 1
        if walked > max_walk_entries:
            raise CustodyUnavailable('unavailable-budget')
        if (loop_node is None) != (loop_entry is None):
            raise CustodyUnavailable('inconsistent-loop-boundary')
        if len(live) > 1:
            raise CustodyUnavailable('unsupported-owner-profile')
        if fn is site.function and node is site.node:
            observations.append((tuple(live), tuple(expected), loop_node, loop_entry))

    # Never use the planner's failure_site callback here. An exception anywhere
    # discards observations, including a failure after the selected statement.
    check_ownership(checked, entry_observer=observe)
    if len(observations) != 1:
        raise CustodyUnavailable('unavailable-ambiguous-origin' if observations else 'unavailable-selection')
    live, expected, loop_node, loop_entry = observations[0]
    visible = index.visible_bindings(site.function, site.node)
    bindings = []
    for binding in (*live, *expected, *(loop_entry or ())):
        if binding not in bindings:
            bindings.append(binding)
    shadows = {}
    for binding in live:
        name = index.binding_name(binding)
        resolved = visible.get(name)
        if resolved is None:
            raise CustodyUnavailable('unavailable-binding-correspondence')
        if resolved is not binding:
            shadows[name] = resolved
            if resolved not in bindings:
                bindings.append(resolved)
    if len(bindings) > max_bindings:
        raise CustodyUnavailable('unavailable-budget')
    refs = {binding: index.binding_ref(binding) for binding in bindings}
    trap_duty = []
    for binding in live:
        if binding in expected:
            trap_duty.append(dict(owner=refs[binding], action='retain-to-caller',
                                  authority='retained-input'))
        else:
            terminal = checked.resources.get(binding.type.root().name)
            if terminal is None:
                raise CustodyUnavailable('unsupported-owner-profile')
            trap_duty.append(dict(owner=refs[binding], action=terminal.text,
                                  authority='owning-caller'))
    names = set()
    for binding in bindings:
        names.add(binding.type.root().name)
    result = site.function.result
    if hasattr(result, 'variants'):
        for _, fields in result.variants():
            names.update(fields)
    else:
        names.add(result)
    if loop_node is not None and loop_node.kind == 'for':
        names.add(loop_node.binding.type.root().name)
    loop = None if loop_node is None else dict(
        site=index.statement_ref(site.function, loop_node), kind=loop_node.kind,
        entry_requires=[refs[b] for b in loop_entry])
    result = dict(status='collected-internal', site=index.statement_ref(site.function, site.node),
                live=[refs[b] for b in live], function_return_requires=[refs[b] for b in expected],
                loop=loop, bindings=[refs[b] for b in bindings], trap_duty=trap_duty,
                name_resolution={name: refs[b] for name, b in shadows.items()},
                return_contract=contract(result),
                domains={name: checked.domains[name] for name in sorted(
                    name for name in names if isinstance(name, str)) if name in checked.domains},
                core_admission='not-run',
                boundary='Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.')
    index.require_current(checked)
    return result
