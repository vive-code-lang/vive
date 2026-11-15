"""Lower bounded scoped children to real joined Core worker procedures."""
from .model import OutcomeType, RecordType, Token, fail
from .readonly_views import is_byte_type


class TaskWorkers:
    def __init__(self, checked, reserved, *, shared_names=None, temporary_outputs=False, lazy_locals=False,
                 worker_emitter=None):
        from .shared import ProcedureEmitter
        self.checked, self.reserved = checked, set(reserved)
        self.worker_emitter = worker_emitter or ProcedureEmitter
        self.shared_names = shared_names or {}
        self.temporary_outputs, self.lazy_locals = temporary_outputs, lazy_locals
        self.names, self.parts = {}, []

    def worker(self, name):
        if name in self.names:
            return self.names[name]
        serial = len(self.names)
        while f'surface_task_{serial}' in self.reserved:
            serial += 1
        target = f'surface_task_{serial}'
        self.reserved.add(target); self.names[name] = target
        names = dict(self.shared_names); names[name] = target
        emitter = self.worker_emitter(self.checked, names,
            temporary_outputs=self.temporary_outputs, lazy_locals=self.lazy_locals)
        emitter.task_workers = self
        part, mapping = emitter.procedure(self.checked.functions[name], False,
                                         private=True, vacant_result=True)
        self.parts.append((part, mapping))
        return target

    def append(self, lines, mapping):
        for part, locations in self.parts:
            offset = len(lines)
            mapping.extend({**loc, 'core_line': loc['core_line'] + offset} for loc in locations)
            lines.extend(part)
            if len(lines) > 8192:
                fail('S_LIMIT', 'task worker program exceeds 8192 lines', Token('',1,1))


def emit(emitter, node, env, result, returned, loop):
    foreground, child, tail = node.children
    descriptor = node.value
    captures = []
    # Source launches child first. Its scalar captures precede foreground reads.
    for call in (child, foreground):
        values = []
        for operand in call.children:
            if is_byte_type(emitter.checked, operand.type.root().name):
                values.append(env[operand.binding])
                continue
            if isinstance(operand.type.root().name, (RecordType, OutcomeType)):
                leaves = emitter.result_value(operand, env)
                saved = tuple(emitter.slot() for _ in leaves)
                emitter.copy_result(saved, leaves, operand.token)
                values.extend(saved)
                continue
            value = emitter.expression(operand, env)
            saved = emitter.slot()
            emitter.emit(f'set {saved} {value}', operand.token)
            values.append(saved)
        captures.append(values)
    right_inputs, left_inputs = captures
    left = env[descriptor.foreground]
    right = env[descriptor.background]
    left = left if isinstance(left, tuple) else (left,)
    right = right if isinstance(right, tuple) else (right,)
    both, left_only, right_only, neither, unstarted = (emitter.label() for _ in range(5))
    # Normal word locals are occupied initially; Core parallel results must be vacant.
    if not emitter.lazy_locals:
        for slot in (*left, *right):
            emitter.emit(f'drop {slot}', node.token)
    registry = emitter.task_workers
    left_worker, right_worker = registry.worker(foreground.value), registry.worker(child.value)
    emitter.emit(f'parallel {left_worker} {" ".join([*left_inputs,*left])} | '
                 f'{right_worker} {" ".join([*right_inputs,*right])} -> '
                 f'{both} {left_only} {right_only} {neither} {unstarted}', node.token)
    outer = emitter.trap
    for label, occupied in ((left_only,left), (right_only,right), (neither,())):
        emitter.mark(label)
        # Re-establish the common lexical word shape before propagating trap.
        for slot in occupied:
            emitter.emit(f'drop {slot}', node.token)
        if not emitter.lazy_locals:
            for slot in (*left, *right):
                emitter.emit(f'set {slot} 0', node.token)
        emitter.emit(f'jump {outer}', node.token)
    emitter.mark(unstarted)
    if not emitter.lazy_locals:
        for slot in (*left, *right):
            emitter.emit(f'set {slot} 0', node.token)
    emitter.copy_result(result, ('1','0'), node.token)
    emitter.emit(f'jump {returned}', node.token)
    emitter.mark(both)
    return emitter.statements(tail, env, result, returned, loop)
