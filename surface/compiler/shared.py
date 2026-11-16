"""Experimental sharing of acyclic scalar helper bodies through typed Core calls."""
from .model import PROFILE, HostType, OutcomeType, RecordType, ResultType, fail
from .checking import is_byte_type
from .readonly_views import (SpanWindow, is_word_span_type, readonly_core_kind,
                             is_byte_view_type, word_span_actual)
from .lowering import Emitter, export_target
from .byte_adapters import ByteAdapters
from . import owned_values


class ProcedureEmitter(Emitter):
    def __init__(self, checked, names, *, temporary_outputs=False, lazy_locals=False, byte_adapters=None):
        super().__init__(checked, temporary_outputs=temporary_outputs, lazy_locals=lazy_locals,
                         byte_adapters=byte_adapters)
        self.names = names

    def call(self, node, env, result):
        if node.value not in self.names:
            return super().call(node, env, result)
        actuals, arguments = self.call_actuals(node, env)
        self.invoke(node, result, actuals, arguments)

    def call_actuals(self, node, env):
        actuals, arguments = [], []
        # Distinct snapshots preserve left-to-right order and Core's alias rules.
        for child in node.children:
            if is_byte_view_type(self.checked,child.type.root().name):
                from .byte_calls import actual
                value = actual(self,child,env)
                actuals.append(value); arguments.append(value); continue
            if is_word_span_type(self.checked, child.type.root().name):
                value = word_span_actual(self, child, env)
                actuals.append(value); arguments.append(value); continue
            if isinstance(child.type.root().name, HostType):
                actuals.append(env[child.binding]); arguments.append(env[child.binding]); continue
            if owned_values.owner_kind(self.checked, child.type.root().name) is not None:
                actuals.append(env[child.binding]); arguments.append(env[child.binding]); continue
            if isinstance(child.type.root().name, (OutcomeType, RecordType)):
                values = self.result_value(child, env)
                snapshots = tuple(self.slot() for _ in values)
                self.copy_result(snapshots, values, child.token)
                actuals.extend(snapshots); arguments.append(snapshots); continue
            value = self.expression(child, env)
            snapshot = self.slot()
            self.emit(f'set {snapshot} {value}', child.token)
            actuals.append(snapshot); arguments.append(snapshot)
        return actuals, arguments

    def invoke(self, node, result, actuals, arguments):
        fn = self.checked.functions[node.value]
        taken = self.taken_owner(fn, arguments)
        failure = self.trap
        if taken is not None:
            self.guard_call_inputs(fn, arguments)
            failure = self.owner_traps[taken[0]][1]
        done = self.label()
        outputs = result if isinstance(result, tuple) else (result,)
        if self.lazy_locals:
            # Preserve the existing live-output helper ABI after argument snapshots.
            for slot in outputs:
                if self.slot_types[slot] == 'word':
                    self.emit(f'set {slot} 0', node.token)
        target = self.names[node.value]
        windows = [actual for actual in actuals if isinstance(actual, SpanWindow)]
        if windows:
            # All argument snapshots precede frame entry and its local span.open.
            kinds = tuple(self.slot_types[actual.parent if isinstance(actual, SpanWindow) else actual]
                          for actual in actuals)
            target = self.byte_adapters.bind_frame(target, kinds, len(outputs), node.token)
            actuals = [actual.parent if isinstance(actual, SpanWindow) else actual for actual in actuals]
            window, = windows
            actuals.extend((window.first, window.count))
        self.emit(f'call {target} {" ".join([*actuals, *outputs])} -> {done} {failure}', node.token)
        self.mark(done)
        if taken is not None:
            self.trap = failure

    def procedure(self, fn, entry, private=False, vacant_result=False, stage_results=False, checked_inputs=False,
                  formal_names=None, result_place=None):
        from .entry_layout import plan as entry_plan
        procedure_failure = self.trap
        layout = entry_plan(self.checked, fn) if entry else None
        product_result = (owned_values.product(self.checked, fn.result) or
                          (getattr(self.checked, 'owned_results', {}).get(fn.result)
                           if isinstance(fn.result, ResultType) else None))
        if product_result is not None:
            if entry:
                raise ValueError('owned products cannot be public entry results')
            self.slot_types[self.result] = product_result.core_name
        result_width = 1 if product_result is not None else layout.result_words if layout is not None else fn.result.width if isinstance(fn.result, (OutcomeType, RecordType)) else 1
        outputs = (self.result, *(self.slot() for _ in range(result_width - 1)))
        arguments = [self.slot(owned_values.owner_kind(self.checked, kind.root().name))
                     if owned_values.owner_kind(self.checked, kind.root().name) is not None else
                     tuple(self.slot() for _ in range(layout.parameters[index][2] if layout is not None else kind.root().name.width))
                     if isinstance(kind.root().name, (OutcomeType, RecordType)) else
                     self.slot(readonly_core_kind(self.checked,kind.root().name) or
                               owned_values.owner_kind(self.checked, kind.root().name) or 'word')
                     for index, kind in enumerate(fn.parameter_types)]
        values = [slot for arg in arguments for slot in (arg if isinstance(arg, tuple) else (arg,))]
        if formal_names is not None:
            physical = values if result_place is not None else [*values, *outputs]
            rename = dict(zip(physical, formal_names, strict=True))
            self.slots = [rename.get(slot, slot) for slot in self.slots]
            self.slot_types = {rename.get(slot, slot): kind for slot, kind in self.slot_types.items()}
            values = [rename[slot] for slot in values]
            arguments = [tuple(rename[slot] for slot in a) if isinstance(a, tuple) else rename[a] for a in arguments]
            outputs = (result_place,) if result_place is not None else tuple(rename[slot] for slot in outputs)
            self.result = outputs[0]
        if entry and formal_names is None:
            if layout is not None and (tuple(values) != layout.input_formals or tuple(outputs) != layout.output_formals):
                raise ValueError('record entry allocation differs from its canonical word layout')
        taken = self.taken_owner(fn, arguments)
        if taken is not None:
            owner, nominal = taken
            cleanup, ready, outer = self.label(), self.label(), self.trap
            self.emit(f'jump {ready}', fn.token)
            self.owner_cleanup(owner, nominal, cleanup, outer, fn.token)
            self.mark(ready)
            self.owner_traps[owner] = (cleanup, outer)
            self.trap = cleanup
        if entry and not checked_inputs:
            self.guard_outcome_inputs(fn, arguments)
        working = tuple(self.slot() for _ in outputs) if stage_results else outputs
        self.function(fn, arguments, working if isinstance(fn.result, (OutcomeType, RecordType)) and product_result is None else working[0],
                      checked_inputs=checked_inputs)
        if stage_results:
            self.copy_result(outputs, working, fn.token)
        scratch = [slot for slot in self.slots if slot not in (*values, *outputs)]
        for slot in scratch:
            if not self.lazy_locals and self.persistent_word(slot):
                self.emit(f'drop {slot}')
        self.emit('return ok'); self.mark(procedure_failure)
        for slot in scratch:
            if not self.lazy_locals and self.persistent_word(slot):
                self.emit(f'drop {slot}')
        if (entry or vacant_result) and not stage_results:
            for slot in outputs:
                self.emit(f'drop {slot}')
        self.emit('return err')
        host_slots = {slot for slot, kind in zip(arguments, fn.parameter_types)
                      if isinstance(kind.root().name, HostType)}
        formal = [*[f'{"val " if slot in host_slots else ""}{slot}:{self.slot_types[slot]}' for slot in values],
                  *[f'{slot}{"?" if entry or vacant_result or product_result is not None else ""}:{self.slot_types[slot]}' for slot in outputs]]
        retained = [value for value in values if taken is None or value != taken[0]]
        success = ' '.join([*retained, *outputs])
        failure = ' '.join(retained if entry or vacant_result or product_result is not None else [*retained, *outputs]) or '-'
        visibility = 'private ' if private else ''
        prefix = [f'{visibility}proc {self.names[fn.name]} in {" ".join(formal)} ok {success} err {failure}']
        if scratch:
            prefix.append('  locals ' + ' '.join(f'{slot}:{self.slot_types[slot]}' for slot in scratch))
        prefix += [f'  set {slot} 0' for slot in self.slots if slot not in values and
                   (not stage_results or slot not in outputs) and self.persistent_word(slot)
                   and (not self.lazy_locals or slot in outputs)]
        body = [line if line.endswith(':') else '  ' + line for line in self.lines]
        mapping = [{'core_line': len(prefix)+i+1, 'line': pos[0], 'column': pos[1],
                    **({'source': pos[2]} if pos[2] is not None else {})}
                   for i, pos in enumerate(self.maps) if pos is not None]
        return prefix + body + ['end', ''], mapping


def emit_shared(checked, entry, *, export_name=None, temporary_outputs=False, lazy_locals=False, inline=frozenset()):
    fn = checked.host_entry(entry)
    target = export_target(checked, export_name)
    reachable, pending = set(), [entry]
    while pending:
        name = pending.pop()
        if name not in reachable:
            reachable.add(name)
            pending.extend(sorted(checked.calls[name]))
    if len(reachable) > 128:
        fail('S_LIMIT', 'shared procedure budget exceeds 128', fn.token)
    order = [entry, *sorted(reachable - {entry} - set(checked.externals) - inline)]
    reserved = (checked.library.names if checked.externals or checked.host_schemas else set()) | {target} | owned_values.worker_names(checked)
    names, serial = {entry: target}, 1
    for name in order[1:]:
        while f'surface_fn_{serial}' in reserved:
            serial += 1
        names[name] = f'surface_fn_{serial}'
        serial += 1
    lines = [*Emitter(checked).import_prefix(), f'# Generated by Vive Surface {PROFILE}; shared scalar procedures.', '']
    mapping = []
    adapters = ByteAdapters(reserved | set(names.values()))
    from .scalar_task_values import TaskWorkers
    tasks = TaskWorkers(checked, reserved | set(names.values()), shared_names=names,
                        temporary_outputs=temporary_outputs, lazy_locals=lazy_locals)
    for name in order:
        emitter = ProcedureEmitter(checked, names, temporary_outputs=temporary_outputs,
                                   lazy_locals=lazy_locals, byte_adapters=adapters)
        emitter.task_workers = tasks
        part, locations = emitter.procedure(
            checked.functions[name], name == entry, private=export_name is not None and name != entry)
        mapping += [{**location, 'core_line': location['core_line'] + len(lines)} for location in locations]
        lines += part
        if len(lines) > 8192:
            fail('S_LIMIT', 'shared emitted program exceeds 8192 lines', fn.token)
    tasks.append(lines, mapping)
    adapters.append(lines, mapping)
    return '\n'.join(lines), mapping
