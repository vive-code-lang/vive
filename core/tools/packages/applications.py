# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Equations and dispatch domains for checked package type applications."""
from collections import defaultdict
from typing import NamedTuple

from .manifest import encode


def _exhausted():
    raise ValueError('open family cleanup search exceeded its type budget; '
                     'supply a concrete receiver or review the implementation separately')


class _Integer(NamedTuple):
    """Nominal identity, carrier range and optional stored refinement."""
    name: str | None
    lower: int
    upper: int
    stored: tuple | None = None
    width: bool = True

    @classmethod
    def read(cls, domain):
        tag, spec = next(iter(domain.items()))
        if tag == 'interval':
            # IntType.storage uses a signed word exactly for negative minima.
            lo, hi = spec['lo'], spec['hi']
            return cls(spec['name'], -(1 << 63) if lo < 0 else 0,
                       (1 << (63 if lo < 0 else 64)) - 1, (lo, hi), False)
        data = spec['domain'] if tag == 'structural' else spec
        rep = data['rep']
        top = 1 << (int(rep['width'][1:]) - rep['signed'])
        stored = (data['lo'], data['hi']) if tag == 'structural' else None
        return cls(spec.get('name'), -top if rep['signed'] else 0, top - 1, stored)


_WORD = _Integer(None, 0, (1 << 64) - 1)
_OCTET = _Integer(None, 0, 255)


class IntegerLimit(NamedTuple):
    operation: str
    value: int | None = None

    @classmethod
    def read(cls, limit):
        if isinstance(limit, str):
            return cls(limit)
        operation, literal = next(iter(limit.items()))
        return cls(operation, literal['value'])

    def accepts(self, ty):
        """Requirements.IntegerLimit.check distinguishes operands from stores."""
        if ty.kind not in ('word', 'octet', 'integer'):
            return False
        domain = _WORD if ty.kind == 'word' else _OCTET if ty.kind == 'octet' else ty.value
        full = domain.lower, domain.upper
        if self.operation == 'width':
            return domain.width
        if self.operation == 'unrestricted':
            return domain.width and (domain.stored is None or domain.stored == full)
        lo, hi = (domain.stored or full) if self.operation == 'stored' else full
        return lo <= self.value <= hi


class _Type:
    """Interned per search. Hash and compare children by identity, not by expansion."""
    __slots__ = 'kind', 'value', 'args', 'open', 'size', 'depth'

    def __init__(self, kind, value, args):
        self.kind, self.value, self.args = kind, value, args
        self.open = kind == 'var' or any(t.open for t in args)
        self.size = 1 + sum(t.size for t in args)
        self.depth = 1 + max((t.depth for t in args), default=0)
        if self.size > 65536 or self.depth > 128:
            _exhausted()


class FamilyBudget:
    """Keep a DAG even for intermediate substitutions, charging the tree size.

    Concrete specialization has a Core growth check. Inverting a family at an
    open receiver can additionally describe infinitely many finite applications.
    """
    def __init__(self):
        self.nodes = {}
        self.atoms = {}
        self.remaining = 65536

    def reserve(self, count):
        if count > self.remaining:
            _exhausted()
        self.remaining -= count

    def node(self, kind, value, args=()):
        key = kind, value, args
        if (node := self.nodes.get(key)) is None:
            # Many individually small alternatives can retain a large DAG.
            # Account for the node and its operand references before interning.
            self.reserve(1 + len(args))
            self.nodes[key] = node = _Type(*key)
        return node

    def operands(self, types, scope=None):
        if len(types) > self.remaining:
            _exhausted()
        return tuple(self.read(t, scope) for t in types)

    def read(self, ty, scope=None, depth=1):
        """Core.Ty.subst is simultaneous: actuals stay in the caller's scope."""
        if depth > 128:
            _exhausted()
        if isinstance(ty, str):
            return self.node(ty, None)
        kind, value = next(iter(ty.items()))
        if kind == 'var':
            return self.node(kind, value['name']) if scope is None else scope[value['name']]
        if kind == 'named':
            if len(value['args']) >= 65536:
                _exhausted()
            args = tuple(self.read(t, scope, depth + 1) for t in value['args'])
            return self.node(kind, value['name'], args)
        if 'elem' in value:
            child = self.read(value['elem'], scope, depth + 1)
            return self.node(kind, value.get('count', value.get('writable')), (child,))
        node = self.node(kind, _Integer.read(value['domain']) if kind == 'integer' else encode(value))
        self.atoms[node] = ty
        return node

    def closed(self, ty):
        """Encode a budgeted ground substitution for the checked-frame reader."""
        if ty.kind == 'named':
            return {'named': {'name': ty.value, 'args': list(map(self.closed, ty.args))}}
        if ty.args:
            data = {'elem': self.closed(ty.args[0])}
            if ty.kind == 'view':
                data['writable'] = ty.value
            elif ty.kind in ('array', 'arrayPrefix'):
                data['count'] = ty.value
            return {ty.kind: data}
        return self.atoms[ty] if ty.value is not None else ty.kind

    def substitute(self, bindings):
        """Memoize one simultaneous substitution across all pending calls."""
        if not bindings:
            return lambda ty: ty
        fixed = {}

        def visit(ty):
            if not ty.open:
                return ty
            if ty.kind == 'var':
                return bindings.get(ty, ty)
            if ty not in fixed:
                fixed[ty] = self.node(ty.kind, ty.value, tuple(map(visit, ty.args)))
            return fixed[ty]

        return visit

    def charge(self, args):
        self.reserve(sum(t.size for t in args))


def variables(types):
    """Free parameters in first-use order, visiting a shared subtree once."""
    seen = set()
    pending = list(reversed(types))
    while pending:
        ty = pending.pop()
        if ty.open and ty not in seen:
            seen.add(ty)
            if ty.kind == 'var':
                yield ty
            else:
                pending.extend(reversed(ty.args))


def _solve(left, right, budget):
    """Unify whole tuples. Neither variable links nor equations expand a type."""
    if len(left) != len(right):
        return None
    links = {}

    def root(ty):
        while ty in links:
            parent = links[ty]
            if parent in links:
                links[ty] = links[parent]
            ty = parent
        return ty

    pending = list(zip(left, right))
    seen = set()
    while pending:
        a, b = pending.pop()
        a, b = root(a), root(b)
        if a is b:
            continue
        if a.kind == 'var':
            links[a] = b
        elif b.kind == 'var':
            links[b] = a
        elif a.kind != b.kind or a.value != b.value or len(a.args) != len(b.args):
            return None
        elif (a, b) not in seen:
            seen.add((a, b))
            pending.extend(zip(a.args, b.args))
    if not any(t.open for t in links.values()):
        return links

    # Postorder doubles as the occurs check. Alias chains don't consume the
    # Python stack; Duo<T,T> adds one node, even when T itself is a Duo.
    fixed = {}
    active = set()
    for start in links:
        stack = [(start, False)]
        while stack:
            ty, closing = stack.pop()
            if ty in fixed:
                continue
            if not ty.open or (ty.kind == 'var' and ty not in links):
                fixed[ty] = ty
            elif closing:
                active.remove(ty)
                fixed[ty] = (fixed[links[ty]] if ty in links else
                             budget.node(ty.kind, ty.value, tuple(map(fixed.__getitem__, ty.args))))
            elif ty in active:
                return None
            else:
                active.add(ty)
                stack.append((ty, True))
                children = (links[ty],) if ty in links else ty.args
                stack.extend((child, False) for child in children)
    return {var: fixed[var] for var in links}


def associated_bindings(claims, budget):
    """One associated tuple per interface and receiver, across all its methods."""
    known = {}
    left, right = [], []
    for sig, types in claims:
        key = sig['origin'], sig['interfaceMember']['protocol'], types[0]
        prior = known.setdefault(key, types)
        if prior != types:
            budget.reserve(len(types))
            left.extend(prior[1:])
            right.extend(types[1:])
    return _solve(left, right, budget) if left else {}


def _fields(kind, record):
    """Fields required by Core.Property.step, or None for a rejected product."""
    fields = record['fields']
    if kind in ('key', 'order'):
        if record['cases']:
            return None
        projection = [f for f in fields if f['isOrderField']]
        if projection:
            return projection if kind == 'order' else None
        if record['isResource'] or record['isHostOwned']:
            return None
    elif kind == 'dispose':
        if record['isResource']:
            return None
        if record['isHostOwned']:
            return () if record['hostBinding'] else None
    elif kind == 'cObject':
        if not record['reprC'] or record['isHostOwned'] or record['cases']:
            return None
    elif record['isHostOwned'] or record['anchor'] or record['pairedFields']:
        return None
    elif kind in ('duplicate', 'forget'):
        if record['isResource'] or kind not in record['derives']:
            return None
    else:
        sharing = kind == 'sharedElement'
        explicit = 'share' in record['derives'] if sharing else record['mobile']
        if not explicit and (record['isPrivate'] or record['isResource']):
            return None
        if record['isHostView'] or record['vtable'] or (sharing and record['allocator']):
            return None
    return fields


def _components(kind, ty, records, budget):
    """Reduce one concrete obligation, preserving simultaneous substitution."""
    if isinstance(kind, IntegerLimit):
        return () if kind.accepts(ty) else None
    if kind == 'client':
        # Clients own fresh nominals, never primitives or existing constructors.
        return None
    if kind == 'floating':
        return () if ty.kind == 'fp' else None
    if ty.kind in ('word', 'octet', 'integer'):
        return ()
    if kind == 'integer':
        return None
    if ty.kind == 'named':
        record = records.get(ty.value)
        if not record or (fields := _fields(kind, record)) is None:
            return None
        scope = dict(zip(record['params'], ty.args))
        return (budget.read(f['ty'], scope) for f in fields)
    if kind in ('key', 'order'):
        return () if ty.kind == 'owner' else None
    if ty.kind in ('boolean', 'fp', 'array'):
        return ty.args
    if kind == 'dispose':
        if ty.kind in ('destination', 'destinations'):
            return None
        if ty.kind in ('arrayPrefix', 'cell', 'buf', 'slots', 'compact'):
            return ty.args
        return ()
    if kind in ('duplicate', 'forget'):
        return () if ty.kind == 'host' else None
    if kind in ('mobile', 'sharedElement') and ty.kind in ('cell', 'buf', 'slots'):
        return ty.args
    if kind == 'mobile' and ty.kind in ('owner', 'destination', 'destinations'):
        return ty.args
    return None


def _bounds(records, requirements, budget):
    """Reduce declared and inferred properties to residual parameter bounds."""
    pending = list(requirements)
    seen, free = set(), defaultdict(set)
    for kind, ty in pending:
        if (kind, ty) in seen:
            continue
        seen.add((kind, ty))
        if ty.kind == 'var':
            kinds = free[ty]
            kinds.add(kind)
            if isinstance(kind, IntegerLimit):
                kinds.add('integer')
            if ('floating' in kinds and not kinds.isdisjoint(('integer', 'key', 'order', 'client'))
                    or 'integer' in kinds and 'client' in kinds):
                return None
        else:
            children = _components(kind, ty, records, budget)
            if children is None:
                return None
            pending.extend((kind, child) for child in children)
    # An open integer can always use a full signed or unsigned word,
    # unless its literals require incompatible representations.
    for kinds in free.values():
        if 'integer' in kinds:
            low = high = 0
            for limit in kinds:
                if isinstance(limit, IntegerLimit) and limit.value is not None:
                    low, high = min(low, limit.value), max(high, limit.value)
            if low < -(1 << 63) or high >= (1 << (63 if low < 0 else 64)):
                return None
    return frozenset((kind, var) for var, kinds in free.items() for kind in kinds)


def _project(excluded, bounds, keep, budget):
    """Existentially forget dead parameters, not individual parts of a tuple.

    An unrestricted parameter can avoid any finite list of exact types. A
    floating parameter has only two choices: eliminate it by pairing the
    clauses that rule out opposite precisions.
    """
    floating = {v for kind, v in bounds if kind == 'floating'}
    live = (floating | keep) - {v for kind, v in bounds if kind == 'client'}
    clauses = {c for c in excluded if all(v in live and (v not in floating or t.kind == 'fp') for v, t in c)}
    for var in floating - keep:
        if not clauses:
            break
        sides = defaultdict(list)
        rest = set()
        for clause in clauses:
            value = next((t for v, t in clause if v is var), None)
            if value is None:
                rest.add(clause)
            else:
                sides[value].append(clause - {(var, value)})
        if len(sides) == 2:
            first, second = sides.values()
            for a in first:
                for b in second:
                    # Elimination can multiply a short list of exact
                    # registrations into a large set of forbidden tuples.
                    budget.charge(t for clause in (a, b) for _, t in clause)
                    merged = a | b
                    if not merged:
                        return None
                    if len(dict(merged)) == len(merged):
                        rest.add(merged)
        clauses = rest
    return frozenset(clauses)


def conditions(records, bounds, excluded, apply, budget):
    """Keep an exact override as one forbidden assignment until it is decided."""
    # Each alternative can retain another copy of a large exclusion table
    # even if its operands introduce no new constructors.
    budget.reserve(len(bounds) + sum(map(len, excluded)))
    free = _bounds(records, ((k, apply(t)) for k, t in bounds), budget)
    if free is None:
        return None
    residual = set()
    for clause in excluded:
        left, right = zip(*clause)
        match = _solve(tuple(map(apply, left)), right, budget)
        if match is not None:
            if not match:
                return None
            residual.add(frozenset(match.items()))
    if residual and any(kind == 'floating' for kind, _ in free) and _project(residual, free, set(), budget) is None:
        return None
    return free, frozenset(residual)


def canonical(tasks, bounds, excluded, budget):
    """Number live variables together across calls, observers and constraints."""
    types = tuple(t for _, _, args in tasks for t in args)
    names = {v: budget.node('var', i) for i, v in enumerate(variables(types))}
    rename = budget.substitute(names)
    calls = tuple((name, mode, tuple(map(rename, args))) for name, mode, args in tasks)
    kept = frozenset((k, names[v]) for k, v in bounds if v in names)
    clauses = _project(excluded, bounds, names.keys(), budget) if excluded else ()
    guards = frozenset(frozenset((names[v], t) for v, t in c) for c in clauses)
    return calls, kept, guards


def routes(rows, types, budget, bounds=()):
    """Yield target, operands, positive equations and higher-priority exclusions.

    None selects the original worker. A forwarded worker is itself dispatched
    at its new operands, so its own exact specializations still take precedence.
    """
    if not rows or ('client', types[0]) in bounds:
        # No installed tuple can match. A policy still has its default
        # body, even before the first registration produces a table row.
        if not rows or rows[0]['hasDefault']:
            yield None, types, {}, frozenset()
        return
    # Stream contributions. An archive can repeat a supplier's rows, and
    # even a single method can have a large product of shallow exact keys.
    excluded = set()
    for row in rows:
        for key, target in row['targets']:
            match = _solve(types, budget.operands(key), budget)
            if match is None:
                continue
            if not match:
                yield target, (), match, frozenset()
                return
            guard = frozenset(match.items())
            if guard not in excluded:
                budget.reserve(1 + len(guard))
                excluded.add(guard)
                yield target, (), match, frozenset()
    guards = frozenset(excluded)
    if rows[0]['hasDefault']:
        yield None, types, {}, guards
        return

    receiver = types[0]
    if receiver.kind not in ('var', 'named') or any(
            v is receiver and kind in ('integer', 'floating') for kind, v in bounds):
        return
    for row in rows:
        for key, target in row.get('receivers', ()):
            match = _solve((receiver,), (budget.read(key),), budget)
            if match is None:
                continue
            guard = frozenset(match.items())
            if guard not in excluded:
                budget.reserve(1 + len(guard))
                excluded.add(guard)
                yield target, types[1:], match, guards
            if not match:
                return
    seen = set()
    for name, family in (item for row in rows for item in row['families']):
        if name in seen:
            continue
        params = family['params']
        if receiver.kind == 'var':
            if len(params) >= 65536:
                _exhausted()
            # Canonical caller names are integers. Family formals are fresh,
            # including with respect to variables visible only to siblings.
            args = tuple(budget.node('var', ('impl', i)) for i in range(len(params)))
        elif receiver.kind == 'named' and receiver.value == name and len(receiver.args) == len(params):
            args = receiver.args
        else:
            continue
        scope = dict(zip(params, args))
        pattern = (budget.node('named', name, args), *(budget.read(t, scope) for t in family['associated']))
        if (match := _solve(types, pattern, budget)) is not None:
            if match:
                budget.charge(map(budget.substitute(match), args))
            seen.add(name)
            yield family['target'], args, match, frozenset(excluded)
