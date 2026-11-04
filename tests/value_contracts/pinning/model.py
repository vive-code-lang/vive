"""Explicit logical places and handles; imports no oracle or compiler."""

MUTATIONS = {
    'move-handle-relocates-pointee', 'ignore-pin-relocation', 'ignore-loan-relocation',
    'pin-freezes-word', 'ignore-read-loan-write', 'unpin-with-dependent-loan',
    'loan-uses-other-pin', 'drop-with-live-access', 'drop-loan-drops-owner',
    'reuse-live-destination', 'nominally-immovable-handle',
    'reject-borrowed-handle-transfer', 'destroy-checks-pins-only', 'unpin-checks-all-loans',
}
ARITY = {'pin': 2, 'unpin': 1, 'move-handle': 2, 'borrow': 3, 'drop-loan': 1,
         'relocate': 2, 'observe': 1, 'write': 2, 'drop': 1}


def result(reason=None, value=None):
    return dict(admitted=reason is None, reason=reason, value=value)


class Places:
    def __init__(self, objects=1, mutation=None):
        if type(objects) is not int or objects not in (1, 2): raise ValueError('invalid object count')
        if mutation is not None and mutation not in MUTATIONS: raise ValueError('unknown mutation')
        self.handles = {chr(97+i): chr(65+i) for i in range(objects)}
        self.storage = {chr(65+i): ('p'+str(i), 7) for i in range(objects)}
        self.pins, self.loans, self.mutation = {}, {}, mutation

    def snapshot(self):
        return dict(handles=[list(x) for x in sorted(self.handles.items())],
                    storage=[[key, *value] for key, value in sorted(self.storage.items())],
                    pins=[[key, *value] for key, value in sorted(self.pins.items())],
                    loans=[[key, *value] for key, value in sorted(self.loans.items())])

    def apply(self, instruction):
        if not isinstance(instruction, list) or not instruction: raise ValueError('invalid instruction')
        op, *args = instruction
        if not isinstance(op, str) or op not in ARITY or len(args) != ARITY[op]:
            raise ValueError('unknown opcode or arity')
        for index, arg in enumerate(args):
            if op == 'write' and index == 1:
                if type(arg) is not int: raise ValueError('invalid word')
            elif op == 'borrow' and index == 2 and arg is None: pass
            elif not isinstance(arg, str) or not arg: raise ValueError('invalid name')
        if op == 'unpin':
            token, = args
            if token not in self.pins: return result('missing-pin')
            dependent = any(loan[2] == token for loan in self.loans.values())
            if self.mutation == 'unpin-checks-all-loans':
                dependent = any(loan[0] == self.pins[token][0] for loan in self.loans.values())
            if dependent and self.mutation != 'unpin-with-dependent-loan':
                return result('dependent-loan')
            del self.pins[token]
        elif op in ('drop-loan', 'observe'):
            name, = args
            if name not in self.loans: return result('missing-loan')
            obj, place, _ = self.loans[name]
            if op == 'observe':
                if obj not in self.storage or self.storage[obj][0] != place:
                    raise RuntimeError('dangling logical loan')
                return result(value=[obj, place, self.storage[obj][1]])
            del self.loans[name]
            if self.mutation == 'drop-loan-drops-owner':
                del self.storage[obj]
                self.handles = {k: v for k, v in self.handles.items() if v != obj}
        else:
            handle = args[0]
            if handle not in self.handles: return result('missing-handle')
            obj = self.handles[handle]
            place, word = self.storage[obj]
            pinned = any(p[0] == obj for p in self.pins.values())
            borrowed = any(loan[0] == obj for loan in self.loans.values())
            if op == 'pin':
                token = args[1]
                if token in self.pins: return result('occupied-pin')
                self.pins[token] = (obj, place)
            elif op == 'move-handle':
                destination = args[1]
                if destination in self.handles and self.mutation != 'reuse-live-destination':
                    return result('occupied-handle')
                if self.mutation == 'nominally-immovable-handle': return result('immovable-handle')
                if borrowed and self.mutation == 'reject-borrowed-handle-transfer': return result('live-loan')
                del self.handles[handle]; self.handles[destination] = obj
                if self.mutation == 'move-handle-relocates-pointee':
                    self.storage[obj] = ('moved-'+destination, word)
            elif op == 'borrow':
                name, token = args[1:]
                if name in self.loans: return result('occupied-loan')
                if token is not None and (token not in self.pins or self.pins[token] != (obj, place)):
                    if self.mutation != 'loan-uses-other-pin': return result('pin-origin')
                self.loans[name] = (obj, place, token)
            elif op == 'relocate':
                destination = args[1]
                if any(p[0] == destination for p in self.storage.values()): return result('place-occupied')
                if pinned and self.mutation != 'ignore-pin-relocation': return result('live-pin')
                if borrowed and self.mutation != 'ignore-loan-relocation': return result('live-loan')
                self.storage[obj] = (destination, word)
            elif op == 'write':
                if borrowed and self.mutation != 'ignore-read-loan-write': return result('live-loan')
                if pinned and self.mutation == 'pin-freezes-word': return result('live-pin')
                self.storage[obj] = (place, args[1])
            elif op == 'drop':
                live = pinned or borrowed
                if self.mutation == 'destroy-checks-pins-only': live = pinned
                if live and self.mutation != 'drop-with-live-access': return result('live-access')
                del self.handles[handle]; del self.storage[obj]
        return result()
