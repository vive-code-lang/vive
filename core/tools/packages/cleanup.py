# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Follow checked storage selections that depend on a caller's type arguments."""
from collections import defaultdict
from typing import NamedTuple

from .applications import FamilyBudget, IntegerLimit, associated_bindings, canonical, conditions, routes, variables
from .images import bounded_worker, selected_workers


def _stored(records, roots, budget):
    """Core.Ty.storedTypes follows instantiated fields, not phantom arguments."""
    pending = list(roots)
    seen = set()
    for ty in pending:
        if ty in seen:
            continue
        seen.add(ty)
        if ty.kind == 'var':
            yield ty
        elif ty.kind == 'named':
            yield ty
            if record := records.get(ty.value):
                scope = dict(zip(record['params'], ty.args))
                pending.extend(budget.read(f['ty'], scope) for f in record['fields'])
        else:
            pending.extend(ty.args)


def _groups(calls, observers, excluded):
    """Only join choices sharing variables, including through a tuple guard."""
    links = {}

    def root(v):
        while v in links:
            if links[v] in links:
                links[v] = links[links[v]]
            v = links[v]
        return v

    def join(items):
        first = next(items, None)
        if first is not None:
            key = root(first)
            for v in items:
                if (other := root(v)) is not key:
                    links[other] = key
        return first

    for clause in excluded:
        join(v for v, _ in clause)
    keys = [join(variables(role[2])) for role, _ in calls]
    groups = defaultdict(list)
    for v, item in zip(keys, calls):
        groups[root(v) if v is not None else item[1]].append(item)
    for role, site in observers:
        if group := groups.get(root(role[2][0])):
            group.append((role, site))
    return groups.values()


# These roles carry equations through pending choices, not worker calls.
_CLAIMS = ('associated', 'supplied', 'default')


class _Check(NamedTuple):
    index: int


class _Projection(NamedTuple):
    observation: str
    inputs: tuple
    fixed: frozenset


class _State:
    """A frontier of applications and unresolved storage in one type scope."""
    def __init__(self, bounds, excluded):
        self.bounds, self.excluded = bounds, excluded
        self.sites = {}
        self.branches = []
        self.storage = []

    def site(self, role, parents, budget):
        if (key := self.sites.get(role)) is None:
            budget.reserve(1 + len(role[2]))
            self.sites[role] = key = role[0], len(parents)
            parents[key] = set()
        return key


def _client_policy(sig):
    if sig['isPrivate'] or not (sig['isMethod'] or sig['policyDefault']):
        return False
    # A declared receiver bound applies before dispatch, even to an
    # override. A nominal owned by the client cannot be a number.
    return not any(kind in ('integer', 'floating') and param == sig['params'][0]
                   for kind, param in sig['bounds'])


class _Search:
    def __init__(self, headers, index, records, hooks, members, storage, parents, facts):
        self.records, self.hooks = records, hooks
        self.index, self.members, self.storage = index, members, storage
        self.parents = parents
        self.budget = FamilyBudget()
        self.queue = []
        self.seen = {}
        # Core.Methods.checkOwner gives the nominal owner both abstract
        # methods and policy defaults. A policy without any registrations
        # has a body but no row in the supplier's method table.
        self.client_policies = {name for name, member in members.items() if _client_policy(member['signature'])}
        # Admission.methodScope uses the authored privacy but registers
        # the empty-suffix principal, not any of the range adapters.
        self.client_policies.update(bounded_worker(s) for header in headers for s in header['slices']
                                    if _client_policy(s['source']))
        self.methods = {name: [] for name in self.client_policies}
        for header in headers:
            for name, row in header['methods']:
                self.methods.setdefault(name, []).append(row)

        # A sibling or descendant can fix a stored parameter even if its
        # selected worker has no storage of its own.
        reverse = defaultdict(set)
        for edges in (index.calls, index.methods):
            for name, children in edges.items():
                for child in children:
                    reverse[child].add(name)
        self.needed = selected_workers(reverse, storage)
        # A summary keeps just one witness for a property. It may come
        # from a replaceable callee even when the caller needs it too.
        self.properties = dict(facts['properties'])
        for name, limits in facts['limits']:
            bounds = self.properties.setdefault(name, [])
            for limit, param in limits:
                bounds.append((IntegerLimit.read(limit), param))
        self.checks = dict(facts['checks'])
        self.ground = defaultdict(list)
        self.faults = set(facts['faults'])
        self.risky = dict(facts['risky']) if facts['held'] else {}
        self.held = {(name, i): ts for name, i, ts in facts['held']}
        self.dispatch = selected_workers(reverse, self.methods)
        self.active = self.needed | self.dispatch | selected_workers(reverse, self.properties.keys() | self.checks.keys())
        if self.held:
            self.active.update(self.risky)
        self.bodies = {}
        self.receivers = self.policy_inputs(reverse)

    def policy_inputs(self, reverse):
        """Only a bare parameter can forward a fresh client receiver."""
        inputs = defaultdict(set)
        pending = []

        def require(name, pos):
            if pos not in inputs[name]:
                self.budget.reserve(1)
                inputs[name].add(pos)
                pending.append((name, pos))

        for name, rows in self.methods.items():
            if not rows:
                require(name, 0)
        for child, pos in pending:
            for parent in reverse[child]:
                member = self.members[parent]
                for target, types in zip(member['calls'], member.get('callTypes', ())):
                    if target != child:
                        continue
                    ty = types[pos]
                    if isinstance(ty, dict) and 'var' in ty:
                        require(parent, member['signature']['params'].index(ty['var']['name']))
        return inputs

    def body(self, name, types, bounds):
        """Project ordinary calls onto the operands of each observation.

        A rotation and a swap can generate every permutation of a worker's
        parameters. If a bound, storage use or selector reads just one of them,
        it has only one projection per parameter. Propagate those demands back
        through ordinary calls, stopping at dispatch. A selector that actually
        compares multiple operands retains their *joint* projection.
        """
        # Specialize only the possibility of a fresh receiver, not the
        # concrete values (or permutations) of unrelated arguments.
        root = name, frozenset(i for i in self.receivers.get(name, ())
                               if types[i].kind != 'var' or ('integer', types[i]) in bounds
                               or ('floating', types[i]) in bounds)
        if root in self.bodies:
            return self.bodies[root]
        building = {root: {}}
        names, masks = [root], []
        incoming = defaultdict(list)

        def project(key, observation, target, mode, args):
            mask = _Projection(observation, tuple(sorted(v.value for v in variables(args))), key[1])
            views = building[key]
            if mask not in views:
                self.budget.reserve(1 + len(mask.inputs))
                masks.append((key, mask))
                views[mask] = {}
            role = target, mode, args
            if role not in views[mask]:
                self.budget.reserve(1 + len(args))
                views[mask][role] = None

        def add(key, target, mode, args, held=()):
            observation = mode.observation if isinstance(mode, _Projection) else mode
            if mode == 'call' and target in self.risky:
                observation = 'fault'
            project(key, observation, target, mode, args)
            if observation == 'fault':
                # A fault can escape to an outer caller. A resident is
                # local to this call, independent of the other residents.
                # Keep the full selector for each, never their product.
                for ty in held:
                    project(key, 'resident', target, mode, args + (ty,))

        for key in names:
            name, fixed = key
            member = self.members[name]
            sig = member['signature']
            scope = {p: self.budget.node('var', i) for i, p in enumerate(sig['params'])}
            if self.held and name in self.faults:
                add(key, name, 'fault', ())
            properties = self.properties.get(name, ())
            numeric = {scope[param].value for kind, param in properties
                       if kind in ('integer', 'floating') or isinstance(kind, IntegerLimit)}
            for kind, param in properties:
                add(key, kind, 'bound', (scope[param],))
            for i, (_, params) in enumerate(self.checks.get(name, ())):
                project(key, 'check', name, _Check(i), tuple(scope[p] for p in params))
            if name in self.storage:
                roots = [self.budget.read(a['ty'], scope) for a in sig['args']]
                roots.extend(self.budget.read(t, scope) for t in member['storageTypes'])
                for ty in _stored(self.records, roots, self.budget):
                    if ty.kind == 'var':
                        add(key, name, 'stored', (ty,))
                    elif hook := self.hooks.get(ty.value):
                        add(key, hook, 'hook', ())

            # Only published call positions carry checked operands. The
            # reachability index also appends resident metadata, not a call.
            sites = member.get('callTypes', ())
            for i, child in enumerate(member['calls']):
                if child not in self.active:
                    continue
                if child in self.risky and i >= self.risky.get(name, 0):
                    # An implicit disposer is a dependency, but its exit
                    # status is discarded. Follow its storage in isolation.
                    if child in self.needed:
                        add(key, child, 'dependency', self.budget.operands(sites[i]) if i < len(sites) else ())
                    continue
                args = self.budget.operands(sites[i], scope) if i < len(sites) else ()
                held = self.budget.operands(self.held.get((name, i), ()), scope)
                if self.methods.get(child) or not any(t.open for t in args):
                    add(key, child, 'call', args, held)
                    continue
                known = frozenset(j for j in self.receivers.get(child, ())
                                  if args[j].kind != 'var' or args[j].value in fixed or args[j].value in numeric)
                if child in self.methods and 0 not in known:
                    add(key, child, 'call', args, held)
                    continue
                # Without registrations a fixed receiver must execute
                # the default. Project it just like an ordinary helper.
                callee = child, known
                if callee in self.bodies:
                    for mask in self.bodies[callee]:
                        add(key, child, mask, tuple(args[j] for j in mask.inputs), held)
                else:
                    self.budget.reserve(1 + len(args) + len(held))
                    incoming[callee].append((key, args, held))
                    if callee not in building:
                        building[callee] = {}
                        names.append(callee)

        for callee, mask in masks:
            for key, args, held in incoming[callee]:
                add(key, callee[0], mask, tuple(args[j] for j in mask.inputs), held)
        self.bodies.update(building)
        return self.bodies[root]

    def enter(self, tasks, bounds=(), excluded=()):
        # Site identities belong to applications, not worker names. Two open
        # applications may share a future only with the same remaining guards,
        # bounds and correlations across all their operands.
        roles = dict.fromkeys(role for role, _ in tasks)
        key = canonical(roles, bounds, excluded, self.budget)
        calls, kept, guards = key
        if (state := self.seen.get(key)) is None:
            self.seen[key] = state = _State(kept, guards)
            self.queue.append(state)
        for role, call in zip(roles, calls):
            roles[role] = state.site(call, self.parents, self.budget)
        for role, caller in tasks:
            if caller is not None:
                self.parents[roles[role]].add(caller)
        return state

    def expand(self, state):
        # Saturate ordinary calls before dispatching. Siblings share the
        # same variables regardless of the order of sites in the body.
        pending = list(state.sites.items())
        claims, decisions = [], {}
        for role, site in pending:
            name, mode, types = role
            if mode == 'associated':
                claims.append((role, site))
            elif mode in ('supplied', 'default'):
                # A later substitution may identify two earlier calls.
                if decisions.setdefault((name, types), mode) != mode:
                    state.branches.append(set())
                    return
        if len(claims) > 1:
            # A later dispatch may have identified two previously distinct
            # receivers. Propagate their equations to every pending observer
            # before forgetting a completed component, even the last one.
            bindings = associated_bindings(((self.members[n]['signature'], ts)
                                            for (n, _, ts), _ in claims), self.budget)
            if bindings is None:
                state.branches.append(set())
                return
            if bindings:
                self.budget.reserve(sum(1 + len(role[2]) for role in state.sites))
                apply = self.budget.substitute(bindings)
                valid = conditions(self.records, state.bounds, state.excluded, apply, self.budget)
                if valid is None:
                    state.branches.append(set())
                    return
                tasks = [((n, mode, tuple(map(apply, ts))), site) for (n, mode, ts), site in pending]
                state.branches.append({self.enter(tasks, *valid)})
                return
        correlated = any(mode != 'stored' and name in self.dispatch for name, mode, _ in state.sites)
        bounds = set(state.bounds)
        dispatch, observers = {}, []

        def follow(role, caller):
            # With no dispatch left, an unbound storage operand cannot acquire
            # a value. Forget renamings before visiting recursive calls, but
            # still check bounds on their original, possibly shared variables.
            _, mode, args = role
            if (not correlated and isinstance(mode, _Projection)
                    and mode.observation not in ('bound', 'fault', 'resident', 'check')
                    and any(t.open for t in args)):
                role, = canonical((role,), (), (), self.budget)[0]
            if role not in state.sites:
                pending.append((role, state.site(role, self.parents, self.budget)))
            self.parents[state.sites[role]].add(caller)

        def select(hook, site):
            state.storage.append((hook, site))
            if hook in self.needed:
                state.branches.append({self.enter([((hook, 'call', ()), site)])})

        def observe(name, types, site):
            for ty in _stored(self.records, types, self.budget):
                if ty.kind == 'var':
                    # Retain only the variable and storage owner. Inverting
                    # every caller's receiver would grow on finite cycles.
                    if correlated:
                        observers.append(((name, 'stored', (ty,)), site))
                elif hook := self.hooks.get(ty.value):
                    select(hook, site)

        for (name, mode, types), site in pending:
            if mode in _CLAIMS:
                continue
            if isinstance(mode, _Check):
                role = name, mode, types
                if any(t.open for t in types):
                    claims.append((role, site))
                else:
                    self.ground[role].append(state)
            elif mode == 'stored':
                observe(name, types, site)
            elif mode in ('body', 'call'):
                sig = self.members[name]['signature']
                arity = len(sig['params'])
                actual, held = types[:arity], types[arity:]
                if mode == 'call' and name in self.methods:
                    # All uses of the same tuple choose the same worker.
                    # A fault there must release every caller's residents.
                    key = name, actual
                    if key not in dispatch:
                        scope = dict(zip(sig['params'], actual))
                        bounds.update((kind, scope[param]) for kind, param in sig['bounds'])
                        dispatch[key] = site, {}
                    first, duties = dispatch[key]
                    if first != site:
                        self.parents[first].add(site)
                    duties.update(dict.fromkeys(held))
                else:
                    for mask in self.body(name, actual, bounds):
                        args = tuple(actual[i] for i in mask.inputs)
                        follow((name, mask, args + held if mask.observation == 'fault' else args), site)
            else:
                # This is a projected body. Keep the original variable
                # identities until every correlated selector has been seen.
                bindings = {self.budget.node('var', i): t for i, t in zip(mode.inputs, types)}
                held = types[len(mode.inputs):]
                apply = self.budget.substitute(bindings)
                steps = self.bodies[name, mode.fixed][mode]
                self.budget.reserve(len(steps))
                for child, action, args in steps:
                    if action == 'dependency':
                        state.branches.append({self.enter([((child, 'call', args), site)])})
                        continue
                    if action == 'fault':
                        bounds.update(('dispose', ty) for ty in held)
                        continue
                    if action == 'bound':
                        bounds.add((child, apply(args[0])))
                    elif action == 'hook':
                        select(child, site)
                    elif action == 'stored':
                        observe(name, (apply(args[0]),), site)
                    else:
                        actual = tuple(map(apply, args)) + held
                        role = child, action, actual
                        if action == 'call' and not any(t.open for t in actual):
                            state.branches.append({self.enter([(role, site)])})
                        else:
                            follow(role, site)

        excluded = state.excluded
        if bounds != state.bounds:
            valid = conditions(self.records, bounds, excluded, self.budget.substitute({}), self.budget)
            if valid is None:
                state.branches.append(set())
                return
            bounds, excluded = valid
        # Remember a public policy decision across deferred dispatch. It
        # matters until the last possible revisit, or while two opposite
        # choices could still be equated by a sibling's substitution.
        if decisions and dispatch:
            future = selected_workers(self.index.calls, (n for n, _ in dispatch), self.index.methods)
            supplied = {n for (n, _), choice in decisions.items() if choice == 'supplied'}
            defaults = {n for (n, _), choice in decisions.items() if choice == 'default'}
            future.update(supplied & defaults)
            claims.extend((role, site) for role, site in pending
                          if role[1] in ('supplied', 'default') and role[0] in future)
        calls = [((n, 'call', args + tuple(duties)), site) for (n, args), (site, duties) in dispatch.items()]
        calls.extend(claims)
        for group in _groups(calls, observers, excluded):
            (name, mode, operands), site = group[0]
            if mode in _CLAIMS or isinstance(mode, _Check):
                continue
            sig = self.members[name]['signature']
            arity = len(sig['params'])
            types, held = operands[:arity], operands[arity:]
            alternatives = set()
            state.branches.append(alternatives)
            width = 1 + sum(len(role[2]) for role, _ in group)
            open_receiver = name in self.client_policies and types[0].kind == 'var'
            decision = decisions.get((name, types))
            if open_receiver and decision != 'default':
                # Core.Methods.registrar: a client can supply this method
                # only for its own nominal. Keep that obligation on the
                # receiver through all siblings; there is no local worker.
                self.budget.reserve(width)
                valid = conditions(self.records, bounds | {('client', types[0])}, excluded,
                                   self.budget.substitute({}), self.budget)
                if valid is not None:
                    tasks = group[1:]
                    if tasks and len(types) > 1 and sig['interfaceMember']:
                        tasks.append(((name, 'associated', types), site))
                    if tasks and sig['policyDefault'] and not decision:
                        tasks.append(((name, 'supplied', types), site))
                    alternatives.add(self.enter(tasks, *valid))

            if decision == 'supplied':
                continue
            for target, args, bindings, guards in routes(self.methods[name], types, self.budget, bounds):
                # Reserve before propagating a choice across the frontier.
                # Individually shallow choices can form a huge product.
                self.budget.reserve(width)
                apply = self.budget.substitute(bindings)
                valid = conditions(self.records, bounds, excluded | guards, apply, self.budget)
                if valid is None:
                    continue
                tasks = [((worker, mode, tuple(map(apply, ts))), parent)
                         for (worker, mode, ts), parent in group[1:]]
                selected = ((name, 'body', args + held) if target is None else
                            (target, 'call', tuple(map(apply, args + held))))
                tasks.append((selected, site))
                if target is None and open_receiver and sig['policyDefault'] and not decision:
                    tasks.append(((name, 'default', types), site))
                alternatives.add(self.enter(tasks, *valid))

    def settle(self, query, paths, failed):
        requests, owners = [], []
        for (name, test, types), states in self.ground.items():
            if all(state in failed for state in states):
                continue
            goal, params = self.checks[name][test.index]
            self.budget.charge(types)
            requests.append((goal, list(zip(params, map(self.budget.closed, types), strict=True))))
            owners.append(states)
        if requests:
            decisions = query('cleanup-checks', [paths, [self.budget.remaining, requests]])
            for states, allowed in zip(owners, decisions, strict=True):
                if not allowed:
                    yield from states

    def run(self, roots, direct, query, paths):
        initial = set()
        for name in self.needed.intersection(roots):
            params = self.members[name]['signature']['params']
            args = tuple(self.budget.node('var', i) for i in range(len(params)))
            initial.add(self.enter([((name, 'call', args), None)]))
        for state in self.queue:
            self.expand(state)

        # A late constraint can invalidate a whole path, including storage
        # encountered before it. Reject a component only when its last choice
        # fails; a closed cycle of compatible applications is not a failure.
        users = defaultdict(list)
        pending = []
        for state in self.queue:
            for choices in state.branches:
                if not choices:
                    pending.append(state)
                for child in choices:
                    users[child].append((state, choices))

        failed = set()

        def reject():
            while pending:
                child = pending.pop()
                if child in failed:
                    continue
                failed.add(child)
                for state, choices in users[child]:
                    choices.remove(child)
                    if not choices:
                        pending.append(state)

        # A missing binding already rules out its entire path. Asking
        # Core to specialize it would reject the other alternatives too.
        reject()
        if self.ground:
            pending.extend(self.settle(query, paths, failed))
            reject()

        reached = initial - failed
        pending = list(reached)
        for state in pending:
            for hook, site in state.storage:
                direct[hook].add(site)
            for choices in state.branches:
                for child in choices:
                    if child not in reached:
                        reached.add(child)
                        pending.append(child)
        if not direct:
            self.parents.clear()
        elif len(reached) != len(self.queue):
            # A reachable application may have incoming edges from rejected
            # paths. They cannot claim its cleanup dependencies.
            for state in self.queue:
                if state not in reached:
                    for site in state.sites.values():
                        del self.parents[site]
            for callers in self.parents.values():
                callers.difference_update([site for site in callers if site not in self.parents])


class CleanupCalls:
    """Keep applied paths separate from the ordinary worker-level call graph."""
    def __init__(self, project, roots, query):
        self.direct = defaultdict(set)
        self.parents = {}
        headers = [project.images.header(pkg) for pkg in project.packages]
        records = {r['name']: r for header in headers for r in header['records']}
        hooks = {n: target for n, r in records.items() if (target := (r['disposer'] or '').partition('via:')[2])}
        if not hooks:
            return
        members = {m['signature']['name']: m for header in headers for m in header['members']}
        storage = {n for n, m in members.items() if 'storageTypes' in m}
        if storage:
            paths = project.images.admission_paths(project.packages, full=True)
            facts = query('cleanup', paths)
            search = _Search(headers, project.call_index, records, hooks, members, storage, self.parents, facts)
            search.run(roots, self.direct, query, paths)

    def affected(self, changed):
        seeds = (site for hook in self.direct.keys() & changed for site in self.direct[hook])
        return (name for name, _ in selected_workers(self.parents, seeds))
