"""Lower bounded scoped children to real joined Core worker procedures."""
from .model import OutcomeType, RecordType, Token, fail
from .readonly_views import is_byte_type, is_word_span_type


class TaskWorkers:
    def __init__(self, checked, reserved, *, shared_names=None, temporary_outputs=False, lazy_locals=False,
                 worker_emitter=None):
        from .shared import ProcedureEmitter
        self.checked, self.reserved = checked, set(reserved)
        self.worker_emitter = worker_emitter or ProcedureEmitter
        self.shared_names = shared_names or {}
        self.temporary_outputs, self.lazy_locals = temporary_outputs, lazy_locals
        self.names, self.parts, self.frames = {}, [], {}

    def span_frame(self, left_worker, right_worker, left_kinds, right_kinds, left_width, right_width, token):
        key = (left_worker, right_worker, tuple(left_kinds), tuple(right_kinds), left_width, right_width)
        if key not in self.frames:
            if len(self.names) + 2*len(self.frames) + 2 > 128:
                fail('S_LIMIT', 'task worker/frame budget exceeds 128 helpers', token)
            serial = len(self.frames)
            while any(f'{prefix}_{serial}' in self.reserved for prefix in ('surface_task_dispatch', 'surface_task_frame')):
                serial += 1
            dispatch, frame = (f'{prefix}_{serial}' for prefix in ('surface_task_dispatch', 'surface_task_frame'))
            self.reserved.update((dispatch, frame))
            from .task_span_frames import render
            part = render(dispatch, frame, left_worker, right_worker, left_kinds, right_kinds,
                          left_width, right_width, token)
            mapping = [dict(core_line=i, line=token.line, column=token.column,
                            **({'source':token.source} if token.source is not None else {}))
                       for i in range(1, len(part)+1)]
            self.parts.append((part, mapping)); self.frames[key] = frame
        return self.frames[key]

    def worker(self, name):
        if name in self.names:
            return self.names[name]
        if len(self.names) + 2*len(self.frames) + 1 > 128:
            fail('S_LIMIT', 'task worker/frame budget exceeds 128 helpers', self.checked.functions[name].token)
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
    captures, capture_kinds = [], []
    # Source launches child first. Its scalar captures precede foreground reads.
    for call in (child, foreground):
        values, kinds = [], []
        for operand in call.children:
            if is_byte_type(emitter.checked, operand.type.root().name) or is_word_span_type(emitter.checked, operand.type.root().name):
                values.append(env[operand.binding])
                kinds.append('span' if is_word_span_type(emitter.checked, operand.type.root().name) else 'bytes')
                continue
            if isinstance(operand.type.root().name, (RecordType, OutcomeType)):
                leaves = emitter.result_value(operand, env)
                saved = tuple(emitter.slot() for _ in leaves)
                emitter.copy_result(saved, leaves, operand.token)
                values.extend(saved)
                kinds.extend('word' for _ in saved)
                continue
            value = emitter.expression(operand, env)
            saved = emitter.slot()
            emitter.emit(f'set {saved} {value}', operand.token)
            values.append(saved)
            kinds.append('word')
        captures.append(values)
        capture_kinds.append(kinds)
    right_inputs, left_inputs = captures
    right_kinds, left_kinds = capture_kinds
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
    if 'span' in left_kinds:
        return emit_span(emitter, node, env, result, returned, loop, left_worker, right_worker,
                         left_inputs, right_inputs, left_kinds, right_kinds, left, right)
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


def emit_span(emitter, node, env, result, returned, loop, left_worker, right_worker,
              left_inputs, right_inputs, left_kinds, right_kinds, left, right):
    """Only status zero exposes result cells as Source values."""
    target = emitter.task_workers.span_frame(left_worker, right_worker, left_kinds, right_kinds,
                                            len(left), len(right), node.token)
    root = left_inputs[left_kinds.index('span')]
    words = [value for values, kinds in ((left_inputs,left_kinds),(right_inputs,right_kinds))
             for value, kind in zip(values,kinds) if kind == 'word']
    status = emitter.slot()
    if not emitter.lazy_locals:
        emitter.emit(f'drop {status}', node.token)
    done, failed, both, other, unstarted, trapped = (emitter.label() for _ in range(6))
    emitter.emit(f'call {target} {" ".join([root,*words,status,*left,*right])} -> {done} {failed}', node.token)
    emitter.mark(failed)
    if not emitter.lazy_locals:
        for slot in (status,*left,*right):
            emitter.emit(f'set {slot} 0', node.token)
    emitter.emit(f'jump {emitter.trap}', node.token)
    emitter.mark(done)
    emitter.emit(f'eq {status} 0 -> {both} {other}', node.token)
    emitter.mark(other)
    emitter.emit(f'eq {status} 4 -> {unstarted} {trapped}', node.token)
    emitter.mark(trapped)
    if emitter.lazy_locals:
        for slot in (*left,*right):
            emitter.emit(f'drop {slot}', node.token)
    emitter.emit(f'jump {emitter.trap}', node.token)
    emitter.mark(unstarted)
    emitter.copy_result(result, ('1','0'), node.token)
    emitter.emit(f'jump {returned}', node.token)
    emitter.mark(both)
    return emitter.statements(node.children[2], env, result, returned, loop)
