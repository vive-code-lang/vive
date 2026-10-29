"""Finite owner oracle; imports neither a compiler nor the frozen expectations.

The operations describe ownership observations, not proposed Surface grammar.
Library and inline-model profiles deliberately have different admission rules.
Mutations are test-only incorrect policies for qualifying the corpus.
"""
from copy import deepcopy


class Refusal(ValueError):
    def __init__(self, code):
        super().__init__(code)
        self.code = code


class Machine:
    MUTATIONS = frozenset({
        'consume-refused-input', 'match-keeps-carrier', 'change-payload',
        'active-only-roots', 'active-only-disposal', 'caller-first-fault',
        'implicit-settle-on-refusal', 'omit-library-allocation',
        'library-is-disposable',
    })

    def __init__(self, types, roots, profile, mutation=None):
        if profile not in ('library', 'inline-model'):
            raise Refusal('profile')
        if mutation is not None and mutation not in self.MUTATIONS:
            raise Refusal('mutation')
        self.types = deepcopy(types)
        self.roots = set(roots)
        self.profile, self.mutation = profile, mutation
        self.live, self.acquired = {}, {}
        self.settled = []
        self.carrier_allocations = 0
        self.last = 'start'
        # Validate the entire finite type graph before any owner is acquired.
        for name in self.types:
            self.required(name)

    def required(self, name, trail=()):
        if name not in self.types or name in trail:
            raise Refusal('type')
        spec = self.types[name]
        if 'arms' in spec:
            if len(spec['arms']) != 2:
                raise Refusal('type')
            return set().union(*(self.required(t, (*trail, name)) for t in spec['arms']))
        if set(spec) != {'roots', 'disposable'} or type(spec['disposable']) is not bool:
            raise Refusal('type')
        if not isinstance(spec['roots'], list) or not all(isinstance(r, str) for r in spec['roots']):
            raise Refusal('type')
        return set(spec['roots'])

    def disposable(self, name):
        spec = self.types[name]
        if 'arms' not in spec:
            return spec['disposable']
        if self.profile == 'library' and self.mutation != 'library-is-disposable':
            return False
        return all(self.disposable(t) for t in spec['arms'])

    def value_roots(self, value):
        if self.mutation == 'active-only-roots' and 'arms' in self.types[value[0]]:
            return self.value_roots(value[2])
        return self.required(value[0])

    def value_disposable(self, value):
        if self.mutation == 'active-only-disposal' and 'arms' in self.types[value[0]]:
            return self.value_disposable(value[2])
        return self.disposable(value[0])

    def owners(self, value):
        if 'arms' in self.types[value[0]]:
            return self.owners(value[2])
        return [(value[1], value[2])]

    def get(self, slot):
        if slot not in self.live:
            raise Refusal('vacant')
        return self.live[slot]

    def vacant(self, slot):
        if slot in self.live:
            raise Refusal('occupied')

    def fresh(self, identity, word):
        if not isinstance(identity, str) or identity in self.acquired:
            raise Refusal('identity')
        if type(word) is not int or not 0 <= word < 2**64:
            raise Refusal('word')

    def snapshot(self):
        return deepcopy(dict(live=self.live, settled=self.settled,
                             carrier_allocations=self.carrier_allocations, last=self.last))

    def audit(self):
        remaining = [item for value in self.live.values() for item in self.owners(value)]
        identities = [identity for identity, _ in remaining] + self.settled
        assert len(identities) == len(set(identities)), 'owner duplicated or settled twice'
        assert set(identities) == set(self.acquired), 'owner lost or invented'
        assert all(self.acquired[identity] == word for identity, word in remaining), 'payload changed'

    def step(self, instruction):
        if self.last == 'fault':
            raise Refusal('terminal')
        op, *args = instruction
        if op == 'acquire':
            slot, name, identity, word = args
            self.vacant(slot)
            if name not in self.types or 'arms' in self.types[name]:
                raise Refusal('type')
            if not self.required(name) <= self.roots:
                raise Refusal('root')
            self.fresh(identity, word)
            self.live[slot] = [name, identity, word]
            self.acquired[identity] = word
            self.last = 'ok'
        elif op == 'put':
            source, target, name, arm, deny = args
            payload = self.get(source)
            self.vacant(target)
            if (name not in self.types or 'arms' not in self.types[name] or
                    type(arm) is not int or arm not in (0, 1) or
                    self.types[name]['arms'][arm] != payload[0] or type(deny) is not bool):
                raise Refusal('type')
            if self.profile == 'library' and self.required(name):
                raise Refusal('anchored-generic')
            if not self.required(name) <= self.roots:
                raise Refusal('root')
            allocates = self.profile == 'library' and self.mutation != 'omit-library-allocation'
            if allocates:
                self.carrier_allocations += 1
            if allocates and deny:
                if self.mutation == 'consume-refused-input':
                    del self.live[source]
                self.last = 'refused'
            else:
                del self.live[source]
                self.live[target] = [name, arm, payload]
                self.last = 'ok'
        elif op == 'take':
            source, target = args
            choice = self.get(source)
            self.vacant(target)
            if 'arms' not in self.types[choice[0]]:
                raise Refusal('carrier')
            if self.mutation != 'match-keeps-carrier':
                del self.live[source]
            self.live[target] = deepcopy(choice[2])
            if self.mutation == 'change-payload' and 'arms' not in self.types[choice[2][0]]:
                self.live[target][2] ^= 1
            self.last = 'left' if choice[1] == 0 else 'right'
        elif op == 'settle':
            slot, = args
            value = self.get(slot)
            if 'arms' in self.types[value[0]]:
                raise Refusal('carrier')
            del self.live[slot]
            self.settled.append(value[1])
            self.last = 'ok'
        elif op == 'leave':
            slot, roots = args
            if not self.value_roots(self.get(slot)) <= set(roots):
                raise Refusal('root')
            # Observe a transfer's scope precondition, retaining the same value.
            self.last = 'ok'
        elif op == 'end-root':
            root, = args
            if root not in self.roots:
                raise Refusal('root')
            if any(root in self.value_roots(v) for v in self.live.values()):
                raise Refusal('root-live')
            self.roots.remove(root)
            self.last = 'ok'
        elif op == 'call':
            if args == ['refuse']:
                if self.mutation == 'implicit-settle-on-refusal':
                    self.settled.extend(i for value in self.live.values() for i, _ in self.owners(value))
                    self.live.clear()
                self.last = 'refused'
            elif len(args) == 3 and args[0] == 'fault':
                _, identity, word = args
                self.fresh(identity, word)
                if not all(self.value_disposable(v) for v in self.live.values()):
                    raise Refusal('disposal')
                # The child has one independent heap owner. Native unwind is a
                # separate receiver; this model states the required order only.
                caller = [i for value in reversed(list(self.live.values())) for i, _ in self.owners(value)]
                self.acquired[identity] = word
                order = caller + [identity] if self.mutation == 'caller-first-fault' else [identity] + caller
                self.settled.extend(order)
                self.live.clear()
                self.last = 'fault'
            else:
                raise Refusal('call')
        else:
            raise Refusal('operation')
        self.audit()
        return self.snapshot()


def execute(types, roots, profile, steps, mutation=None):
    machine = Machine(types, roots, profile, mutation)
    return [machine.step(instruction) for instruction in steps]
