"""Finite explicit-duty model; imports neither compiler nor expected states."""
from copy import deepcopy

MUTATIONS = {
    'copy-owner', 'dispose-settles-duty', 'ignore-resource-id', 'retained-error-loses-duty',
    'consumed-error-keeps-owner', 'zero-error-is-success', 'drop-loan-drops-duty',
    'exit-ignores-open-duty', 'terminal-with-live-loan', 'return-with-live-loan',
    'move-keeps-old-binding', 'all-loans-block-terminal', 'retained-error-reuses-old-binding',
    'exit-settles-returned-owner',
    'reject-borrowed-binding-move', 'clear-returned-duty-on-error',
    'ignore-return-instance', 'resolve-output-locally',
}
ARITY = {'acquire': 4, 'terminal': 5, 'move': 2, 'duplicate': 2, 'dispose': 1,
         'borrow': 2, 'drop-loan': 1, 'return-owner': 3, 'exit': 1}


def result(reason=None, value=None):
    return dict(admitted=reason is None, reason=reason, value=value)


def validate(instruction):
    if not isinstance(instruction, list) or not instruction: raise ValueError('invalid instruction')
    op, *args = instruction
    if not isinstance(op, str) or op not in ARITY or len(args) != ARITY[op]:
        raise ValueError('unknown opcode or arity')
    names = args
    if op in ('acquire', 'terminal'):
        names = args[:2]
        kind, code = args[2:4]
        kinds = ('ok', 'err') if op == 'acquire' else ('ok', 'err-retained', 'err-consumed')
        if kind not in kinds or (kind == 'ok' and code is not None) or (
                kind != 'ok' and type(code) is not int): raise ValueError('invalid outcome')
        if op == 'terminal':
            replacement = args[4]
            if kind == 'err-retained': names = names + [replacement]
            elif replacement is not None: raise ValueError('unexpected replacement')
    elif op == 'exit':
        if args[0] not in ('ok', 'err'): raise ValueError('invalid exit')
    if any(not isinstance(name, str) or not name for name in names): raise ValueError('invalid name')
    return op, args


class Duties:
    def __init__(self, resources=1, mutation=None):
        if type(resources) is not int or resources not in (0, 1, 2): raise ValueError('invalid resource count')
        if mutation is not None and mutation not in MUTATIONS: raise ValueError('unknown mutation')
        self.bindings = {chr(97+i): chr(65+i) for i in range(resources)}
        self.duties = {instance: 'local' for instance in self.bindings.values()}
        self.loans, self.outputs, self.events = {}, {}, []
        self.exited, self.mutation = None, mutation

    def snapshot(self):
        return dict(bindings=[list(x) for x in sorted(self.bindings.items())],
                    duties=[list(x) for x in sorted(self.duties.items())],
                    loans=[list(x) for x in sorted(self.loans.items())],
                    outputs=[list(x) for x in sorted(self.outputs.items())],
                    events=deepcopy(self.events), exited=self.exited)

    def apply(self, instruction):
        op, args = validate(instruction)
        if self.exited is not None: return result('scope-ended')
        if op == 'exit':
            if self.loans: return result('live-loan')
            if 'local' in self.duties.values() and self.mutation != 'exit-ignores-open-duty':
                return result('unsettled-duty')
            self.exited = args[0]
            if self.mutation == 'exit-settles-returned-owner' or (
                    self.exited == 'err' and self.mutation == 'clear-returned-duty-on-error'):
                self.duties.clear(); self.outputs.clear()
            return result(value=self.exited)
        if op == 'drop-loan':
            loan, = args
            if loan not in self.loans: return result('missing-loan')
            instance = self.loans.pop(loan)
            if self.mutation == 'drop-loan-drops-duty': self.duties.pop(instance, None)
            return result()
        if op == 'acquire':
            binding, instance, kind, code = args
            if binding in self.bindings: return result('occupied-binding')
            if instance in self.duties: return result('instance-active')
            self.events.append(['acquire', instance, kind, code])
            if kind == 'ok': self.bindings[binding] = instance; self.duties[instance] = 'local'
            return result(value=dict(kind=kind, code=code))
        binding = args[0]
        if binding not in self.bindings:
            if self.mutation == 'resolve-output-locally' and binding in self.outputs:
                self.bindings[binding] = self.outputs[binding]
            else: return result('missing-binding')
        instance = self.bindings[binding]
        borrowed = instance in self.loans.values()
        if op in ('move', 'duplicate'):
            destination = args[1]
            if destination in self.bindings: return result('occupied-binding')
            if op == 'move' and borrowed and self.mutation == 'reject-borrowed-binding-move': return result('live-loan')
            if op == 'duplicate' and self.mutation != 'copy-owner': return result('not-copyable')
            if op == 'move' and self.mutation != 'move-keeps-old-binding': del self.bindings[binding]
            self.bindings[destination] = instance
        elif op == 'dispose':
            if self.mutation != 'dispose-settles-duty': return result('terminal-duty-open')
            del self.bindings[binding]; self.duties.pop(instance)
        elif op == 'borrow':
            loan = args[1]
            if loan in self.loans: return result('occupied-loan')
            self.loans[loan] = instance
        elif op == 'return-owner':
            expected, output = args[1:]
            if instance != expected and self.mutation != 'ignore-return-instance': return result('wrong-instance')
            if borrowed and self.mutation != 'return-with-live-loan': return result('live-loan')
            if output in self.outputs: return result('occupied-output')
            del self.bindings[binding]
            self.outputs[output] = instance; self.duties[instance] = 'result:'+output
            self.events.append(['return', instance, output])
            return result(value=dict(kind='returned', resource=instance))
        elif op == 'terminal':
            expected, kind, code, replacement = args[1:]
            if instance != expected and self.mutation != 'ignore-resource-id': return result('wrong-instance')
            if self.mutation == 'all-loans-block-terminal': borrowed = bool(self.loans)
            if borrowed and self.mutation != 'terminal-with-live-loan': return result('live-loan')
            if kind == 'err-retained' and replacement in self.bindings: return result('occupied-binding')
            if code == 0 and self.mutation == 'zero-error-is-success': kind, code = 'ok', None
            del self.bindings[binding]
            self.events.append(['terminal', instance, kind, code])
            if kind == 'err-retained':
                if self.mutation == 'retained-error-loses-duty': del self.duties[instance]
                else:
                    destination = binding if self.mutation == 'retained-error-reuses-old-binding' else replacement
                    self.bindings[destination] = instance
            elif kind == 'err-consumed' and self.mutation == 'consumed-error-keeps-owner':
                self.bindings[binding] = instance
            else: del self.duties[instance]
            return result(value=dict(kind=kind, code=code))
        return result()
