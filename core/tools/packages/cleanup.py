# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Follow checked storage selections that depend on a caller's type arguments."""
from collections import defaultdict

from .applications import FamilyBudget, canonical, conditions, routes, variables
from .images import selected_workers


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


class _State:
    """A frontier of applications and unresolved storage in one type scope."""
    def __init__(self, bounds, excluded):
        self.bounds, self.excluded = bounds, excluded
        self.sites = {}
        self.branches = []
        self.storage = []

    def site(self, role, parents):
        if (key := self.sites.get(role)) is None:
            self.sites[role] = key = role[0], len(parents)
            parents[key] = set()
        return key


class _Search:
    def __init__(self, headers, index, records, hooks, members, storage, parents):
        self.records, self.hooks = records, hooks
        self.members, self.storage = members, storage
        self.parents = parents
        self.budget = FamilyBudget()
        self.queue = []
        self.seen = {}
        self.methods = defaultdict(list)
        for header in headers:
            for name, row in header['methods']:
                self.methods[name].append(row)

        # A sibling or descendant can fix a stored parameter even if its
        # selected worker has no storage of its own.
        reverse = defaultdict(list)
        for edges in (index.calls, index.methods):
            for name, children in edges.items():
                for child in children:
                    reverse[child].append(name)
        self.needed = selected_workers(reverse, storage)
        bounded = {n for n, m in members.items() if m['signature']['bounds']}
        self.restricted = selected_workers(reverse, bounded)
        self.refiners = selected_workers(reverse, self.methods) | self.restricted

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
            roles[role] = state.site(call, self.parents)
        for role, caller in tasks:
            if caller is not None:
                self.parents[roles[role]].add(caller)
        return state

    def expand(self, state):
        # Saturate ordinary calls before dispatching. All sibling call sites
        # see the same bindings, regardless of their order in the body.
        pending = list(state.sites.items())
        inherited = set(state.sites)
        # Without a pending refinement, each callee can forget the caller's
        # parameter names immediately. Keeping all permutations in this
        # frontier would defeat first-use numbering on the next call.
        correlated = any(mode != 'stored' and name in self.refiners for name, mode, _ in inherited)
        bounds = set(state.bounds)
        calls, observers = [], []
        for (name, mode, types), site in pending:
            if mode == 'stored':
                roots = types
            else:
                member = self.members[name]
                sig = member['signature']
                scope = dict(zip(sig['params'], types))
                bounds.update((kind, scope[param]) for kind, param in sig['bounds'])
                if mode == 'call' and name in self.methods:
                    calls.append(((name, mode, types), site))
                    continue
                # Only the published call positions carry checked operands.
                # The index also appends resident metadata, not another call.
                sites = member.get('callTypes', ())
                for i, child in enumerate(member['calls']):
                    if child not in self.needed and child not in self.refiners:
                        continue
                    args = tuple(self.budget.read(t, scope) for t in sites[i]) if i < len(sites) else ()
                    role = child, 'call', args
                    if not correlated or not any(t.open for t in args):
                        if child in self.needed or child in self.restricted:
                            state.branches.append({self.enter([(role, site)])})
                        continue
                    if role not in state.sites:
                        pending.append((role, state.site(role, self.parents)))
                    self.parents[state.sites[role]].add(site)
                if name not in self.storage:
                    continue
                roots = [self.budget.read(a['ty'], scope) for a in sig['args']]
                roots.extend(self.budget.read(t, scope) for t in member['storageTypes'])

            for ty in _stored(self.records, roots, self.budget):
                if ty.kind == 'var':
                    # Retain the variable and its storage owner, not a growing
                    # inverse substitution for every frame on the path.
                    if correlated:
                        observers.append(((name, 'stored', (ty,)), site))
                elif hook := self.hooks.get(ty.value):
                    state.storage.append((hook, site))
                    if hook in self.needed:
                        state.branches.append({self.enter([((hook, 'call', ()), site)])})

        excluded = state.excluded
        if bounds != state.bounds:
            valid = conditions(self.records, bounds, excluded, self.budget.substitute({}), self.budget)
            if valid is None:
                state.branches.append(set())
                return
            bounds, excluded = valid
        for group in _groups(calls, observers, excluded):
            (name, _, types), site = group[0]
            alternatives = set()
            state.branches.append(alternatives)
            width = 1 + sum(len(role[2]) for role, _ in group)
            sig = self.members[name]['signature']
            if sig['isMethod'] and not sig['isPrivate'] and types[0].kind == 'var':
                # Core.Methods.registrar: a client can supply this method
                # only for its own nominal. Keep that obligation on the
                # receiver through all siblings; there is no local worker.
                self.budget.reserve(width)
                valid = conditions(self.records, bounds | {('client', types[0])}, excluded,
                                   self.budget.substitute({}), self.budget)
                if valid is not None:
                    alternatives.add(self.enter(group[1:], *valid))

            for target, args, bindings, guards in routes(self.methods[name], types, self.budget, bounds):
                # Reserve before propagating a choice across the frontier.
                # Individually shallow choices can form a huge product.
                self.budget.reserve(width)
                apply = self.budget.substitute(bindings)
                valid = conditions(self.records, bounds, excluded | guards, apply, self.budget)
                if valid is None:
                    continue
                # Redirect, or run the default under the negation of *every*
                # exact override. A refinement also acts on pending siblings
                # and on the caller's open storage, never on its parent edges.
                tasks = [((worker, mode, tuple(map(apply, ts))), parent)
                         for (worker, mode, ts), parent in group[1:]]
                selected = (name, 'body', args) if target is None else (target, 'call', tuple(map(apply, args)))
                tasks.append((selected, site))
                alternatives.add(self.enter(tasks, *valid))

    def run(self, roots, direct):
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
        failed = set()
        for state in self.queue:
            for choices in state.branches:
                if not choices:
                    failed.add(state)
                for child in choices:
                    users[child].append((state, choices))
        pending = list(failed)
        for child in pending:
            for state, choices in users[child]:
                choices.remove(child)
                if not choices and state not in failed:
                    failed.add(state)
                    pending.append(state)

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
    def __init__(self, project, roots):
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
            search = _Search(headers, project.call_index, records, hooks, members, storage, self.parents)
            search.run(roots, self.direct)

    def affected(self, changed):
        seeds = (site for hook in self.direct.keys() & changed for site in self.direct[hook])
        return (name for name, _ in selected_workers(self.parents, seeds))
