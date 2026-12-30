# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Type applications and potential method selections in checked package headers."""
from itertools import count

from .manifest import encode


def _map_args(types, replace):
    result = types
    for i, ty in enumerate(types):
        new = _map(ty, replace)
        if new is not ty:
            if result is types:
                result = list(types)
            result[i] = new
    return result


def _map(ty, replace):
    if not isinstance(ty, dict):
        return ty
    kind, value = next(iter(ty.items()))
    if kind == 'var':
        return replace(value['name'], ty)
    if kind == 'named':
        args = _map_args(value['args'], replace)
        if args is not value['args']:
            return {kind: dict(value, args=args)}
    elif 'elem' in value:
        elem = _map(value['elem'], replace)
        if elem is not value['elem']:
            return {kind: dict(value, elem=elem)}
    return ty


def apply(ty, bindings):
    """Core.Ty.subst is simultaneous: actuals remain in the caller's scope."""
    return _map(ty, bindings.get) if bindings else ty


def normalized(types):
    """AdmissionInstances.canonical: number free names in order of first use."""
    names = {}

    def rename(name, ty):
        if name not in names:
            index = str(len(names))
            names[name] = ty if name == index else {'var': {'name': index}}
        return names[name]

    return _map_args(types, rename)


def _variables(ty):
    if isinstance(ty, dict):
        kind, value = next(iter(ty.items()))
        if kind == 'var':
            yield value['name']
        elif kind == 'named':
            for arg in value['args']:
                yield from _variables(arg)
        elif 'elem' in value:
            yield from _variables(value['elem'])


class _Match(dict):
    """A single assignment for the receiver and all associated arguments."""

    def _resolve(self, name, ty):
        return _map(self[name], self._resolve) if name in self else ty

    def fixed(self, types):
        return _map_args(types, self._resolve) if self else types

    def many(self, left, right):
        return len(left) == len(right) and all(self.unify(a, b) for a, b in zip(left, right))

    def unify(self, a, b):
        if a == b:
            return True
        if isinstance(a, dict) and 'var' in a:
            name = a['var']['name']
            if name in self:
                return self.unify(self[name], b)
            if self:
                b = _map(b, self._resolve)
                if a == b:
                    return True
            # A repeated receiver can demand an infinite type, e.g. X = Box<X>.
            if name in _variables(b):
                return False
            self[name] = b
            return True
        if isinstance(b, dict) and 'var' in b:
            return self.unify(b, a)
        if not isinstance(a, dict) or not isinstance(b, dict):
            return False
        kind, left = next(iter(a.items()))
        if kind not in b:
            return False
        right = b[kind]
        if kind == 'named':
            return left['name'] == right['name'] and self.many(left['args'], right['args'])
        return ('elem' in left and all(left[k] == right[k] for k in left if k != 'elem')
                and self.unify(left['elem'], right['elem']))


class FamilyBudget:
    """Bound inference *backwards* from associated types into an open policy.

    Core bounds specialization of each concrete call. An open policy can
    instead describe infinitely many finite calls: a recursive implementation
    can peel the receiver while wrapping its next associated type. Never
    report an incomplete search as a clean comparison.
    """
    remaining = 65536

    def charge(self, types, depth=1):
        self.remaining -= len(types)
        if self.remaining < 0 or depth > 128:
            raise ValueError('open family cleanup search exceeded its type budget; '
                             'supply a concrete receiver or review the implementation separately')
        for ty in types:
            if isinstance(ty, dict):
                kind, value = next(iter(ty.items()))
                if kind == 'named' and value['args']:
                    self.charge(value['args'], depth + 1)
                elif 'elem' in value:
                    self.charge((value['elem'],), depth + 1)


def _family(types, name, family, budget):
    receiver = types[0]
    params = family['params']
    match = _Match()
    if 'named' in receiver:
        nominal = receiver['named']
        args = nominal['args']
        if nominal['name'] != name or len(args) != len(params):
            return
    elif 'var' in receiver:
        # Family parameters are independent of one another and of caller names.
        used = {v for ty in types for v in _variables(ty)}
        fresh = (str(i) for i in count() if str(i) not in used)
        args = [{'var': {'name': next(fresh)}} for _ in params]
        match[receiver['var']['name']] = {'named': {'name': name, 'args': args}}
    else:
        return
    associated = _map_args(family['associated'], dict(zip(params, args)).get)
    if match.many(associated, types[1:]):
        fixed = match.fixed(types)
        if match:
            budget.charge(fixed[0]['named']['args'])
        return fixed


def routes(rows, types, budget):
    """Return possible redirects for a nonempty application, across suppliers."""
    default = rows[0]['hasDefault']
    paths = []
    overrides = set()
    for row in rows:
        for key, target in row['targets']:
            if key == types:
                return [(target, [])]
            if not default and _Match().many(types, key):
                overrides.add(encode(key))
                paths.append((target, []))
    # An ordinary worker keeps its body until an exact override is fixed.
    if default:
        return []
    receiver = types[0]
    if not isinstance(receiver, dict):
        return paths
    for row in rows:
        for key, target in row.get('receivers', ()):
            match = _Match()
            if match.unify(receiver, key):
                # Fixing the receiver can close the entire tuple, e.g. <P,P>.
                fixed = match.fixed(types)
                if not overrides or encode(fixed) not in overrides:
                    paths.append((target, fixed[1:]))
        for name, family in row['families']:
            fixed = _family(types, name, family, budget)
            if fixed and (not overrides or encode(fixed) not in overrides):
                paths.append((family['target'], fixed[0]['named']['args']))
    return paths
