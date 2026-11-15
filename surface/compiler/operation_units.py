"""Private one-view/one-duty bring-up; no automatic pending finalization."""
from .core_calls import CoreLibrary, OwnerCall
from .model import ResultType, fail


def prepare(checked, parser):
    checked.operation_roots, checked.pending_resources = set(), set()
    checked.pending_roots, checked.operation_sinks, checked.operation_plans = {}, {}, {}
    checked.operation_functions, checked.operation_slots = set(), {}
    checked.operation_parameters = {}
    pending = {name for name, terminal in checked.resources.items() if terminal is None}
    if not pending:
        return
    from .operation_calls import project
    if pending & parser.public:
        fail('S_OPERATION', 'view and pending duty declarations are private to this source module', parser.token)
    if checked.library is None:
        fail('S_LIBRARY', 'a duty without a finalizer requires a checked Core operation provider', parser.token)
    if not isinstance(checked.library, CoreLibrary):
        fail('S_OPERATION', 'pending duties currently require a single private source module', parser.token)

    def associate(kind, spelling, token):
        previous = checked.resource_core_names.get(kind)
        if previous is not None and previous != spelling:
            fail('S_OPERATION', f'{kind} has conflicting checked Core representations', token)
        checked.resource_core_names[kind] = spelling

    for fn in checked.functions.values():
        if fn.body is not None or not any(t in pending for t in fn.annotations.values()):
            continue
        if fn.public or fn.core_target is not None or not isinstance(fn.result, ResultType):
            fail('S_OPERATION', 'a pending terminal requires a private named Core Result prototype', fn.token)
        try:
            plan = project(checked.library, fn.name)
            root = next(f for f in plan.formals if f.name == plan.root)
            owners = [f for f in plan.formals if f.anchor is not None]
            if (len(plan.formals) != 2 or len(owners) != 1 or not owners[0].entry
                    or owners[0].ok or owners[0].err):
                raise ValueError('first typed unit requires one retained view and one both-exit consumed duty')
            owner = owners[0]
            parameters = tuple(t.text for t, _ in fn.params)
            if set(parameters) != {root.name, owner.name} or len(parameters) != 2:
                raise ValueError('name both checked incoming roles exactly once')
            root_type, owner_type = fn.annotations.get(root.name), fn.annotations.get(owner.name)
            if (root_type not in pending or owner_type not in pending or root_type == owner_type
                    or fn.modes.get(root.name) != 'view' or fn.modes.get(owner.name) != 'take'):
                raise ValueError('declare distinct private view and take duty contracts')
            constants = []
            for kind in (fn.result.ok, fn.result.err):
                bounds = checked.domains.get(kind)
                if bounds is None or bounds[0] != bounds[1]:
                    raise ValueError('an outputless terminal needs singleton ordinary Result payloads')
                constants.append(bounds[0])
            associate(root_type, root.core_type, fn.token)
            associate(owner_type, owner.core_type, fn.token)
            if owner_type in checked.pending_roots and checked.pending_roots[owner_type] != root_type:
                raise ValueError('a duty cannot change its declared view contract')
            checked.operation_roots.add(root_type)
            checked.pending_resources.add(owner_type)
            checked.pending_roots[owner_type] = root_type
            checked.operation_plans[fn.name] = plan
            checked.operation_sinks[fn.name] = OwnerCall(fn.name, parameters,
                tuple(f.name for f in plan.formals), None, None,
                tuple((f.entry, f.ok, f.err) for f in plan.formals), tuple(constants),
                owner.name, owner_type, 'take')
        except ValueError as error:
            fail('S_OPERATION', str(error), fn.token)
    if pending != checked.operation_roots | checked.pending_resources:
        fail('S_OPERATION', 'every duty/view contract needs an exact checked terminal binding', parser.token)


def signature(checked, fn, owners):
    """Require an explicit unique root before inferring its dependent duty."""
    if not any(kind in checked.pending_resources | checked.operation_roots for _, kind, _ in owners):
        return False
    roots = [p for p in owners if p[1] in checked.operation_roots]
    duties = [p for p in owners if p[1] in checked.pending_resources]
    if (len(fn.params) != 2 or len(owners) != 2 or len(roots) != 1 or len(duties) != 1
            or roots[0][2] != 'view' or duties[0][2] != 'take'
            or checked.pending_roots[duties[0][1]] != roots[0][1]):
        fail('S_OPERATION', 'private typed units require one explicit view and its take duty', fn.token)
    checked.operation_functions.add(fn.name)
    checked.operation_parameters[fn.name] = (roots[0][0], duties[0][0])
    return True


def bind_parameters(checked, fn):
    if fn.name not in checked.operation_functions:
        return
    from .operation_calls import Slot
    bindings = {b.name: b for b in fn.bindings[:2]}
    root, owner = (bindings[n] for n in checked.operation_parameters[fn.name])
    root_slot = Slot(root.name, checked.resource_core_names[root.type.root().name])
    checked.operation_slots[root] = root_slot
    checked.operation_slots[owner] = Slot(owner.name, checked.resource_core_names[owner.type.root().name], root_slot)


def check_call(checked, node, fn):
    plan = checked.operation_plans.get(fn.name)
    if plan is None:
        return
    try:
        actuals = {parameter.text: checked.operation_slots[arg.binding]
                   for (parameter, _), arg in zip(fn.params, node.children)}
        plan.bind(actuals)
    except (KeyError, ValueError) as error:
        fail('S_OPERATION', 'operation requires the original duty and its exact incoming view: '+str(error), node.token)


def emit_unit(checked, entry):
    """Emit one private typed procedure; this is deliberately not a host export."""
    if hasattr(checked, 'operation_body_units'):
        return checked.emit_unit(entry)
    if hasattr(checked, 'operation_literal_units'):
        from .operation_forwarding import emit_unit as emit_forwarded
        return emit_forwarded(checked, entry)
    from .model import OutcomeType, Token
    from .lowering import Emitter
    fn = checked.functions.get(entry)
    if fn is None or fn.public or entry not in checked.operation_functions:
        fail('S_OPERATION', 'typed-unit emission selects a private one-view/one-duty body',
             fn.token if fn is not None else Token('', 1, 1))
    target = 'surface_'+entry
    if target == 'surface_export' or target in checked.library.names:
        fail('S_OPERATION', 'typed-unit name collides with a reserved/provider procedure', fn.token)
    class UnitEmitter(Emitter):
        def guard(self, value, kind, token):
            # No scalar inputs cross this private boundary. Before consumption,
            # the source checker admits only literals, copies and comparisons
            # of already checked values: no arithmetic, conversion or other
            # call can introduce an out-of-domain value. A redundant guard here
            # would invent an ordinary exit that abandons the pending duty.
            # The terminal restores the real trap continuation before checking
            # its returned payloads. Existing branch/loop logic saves this state.
            if self.trap is not None:
                super().guard(value, kind, token)

    emitter = UnitEmitter(checked)
    trap = emitter.trap
    root_name, owner_name = checked.operation_parameters[entry]
    source = {binding.name: binding for binding in fn.bindings[:2]}
    root_type = checked.resource_core_names[source[root_name].type.root().name]
    owner_type = checked.resource_core_names[source[owner_name].type.root().name]
    parameters = {root_name: 'root', owner_name: 'duty'}
    emitter.owner_traps['duty'] = (None, trap)
    emitter.trap = None
    outputs = (emitter.result, *(emitter.slot() for _ in range(fn.result.width-1))) if isinstance(fn.result, OutcomeType) else (emitter.result,)
    emitter.function(fn, [parameters[token.text] for token, _ in fn.params],
                     outputs if isinstance(fn.result, OutcomeType) else outputs[0])
    scratch = [slot for slot in emitter.slots if slot not in outputs]
    for slot in scratch:
        if emitter.slot_types[slot] == 'word': emitter.emit(f'drop {slot}')
    emitter.emit('return ok')
    emitter.mark(trap)
    for slot in scratch:
        if emitter.slot_types[slot] == 'word': emitter.emit(f'drop {slot}')
    for slot in outputs: emitter.emit(f'drop {slot}')
    emitter.emit('return err')
    incoming = f'root:{root_type} duty:{owner_type}@root'
    result_slots = ' '.join(f'{slot}?:word' for slot in outputs)
    prefix = [*emitter.import_prefix(), '# Private Surface operation.',
        f'private proc {target} in {incoming} {result_slots} ok root {" ".join(outputs)} err root']
    if scratch:
        prefix.append('  locals '+' '.join(f'{slot}:{emitter.slot_types[slot]}' for slot in scratch))
    prefix.extend(f'  set {slot} 0' for slot in emitter.slots if emitter.slot_types[slot] == 'word')
    body = [line if line.endswith(':') else '  '+line for line in emitter.lines]
    text = '\n'.join(prefix+body+['end', ''])
    mapping = [dict(core_line=len(prefix)+index+1, line=pos[0], column=pos[1],
                    **({'source': pos[2]} if pos[2] is not None else {}))
               for index, pos in enumerate(emitter.maps) if pos is not None]
    return text, mapping
