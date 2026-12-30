# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Follow checked storage selections that depend on a caller's type arguments."""
from collections import defaultdict

from .applications import FamilyBudget, apply, normalized, routes
from .images import selected_workers
from .manifest import encode


def _stored(records, member, bindings):
    """Core.Ty.storedTypes follows instantiated fields, not phantom arguments."""
    pending = [apply(a['ty'], bindings) for a in member['signature']['args']]
    pending.extend(apply(t, bindings) for t in member['storageTypes'])
    seen = set()
    for ty in pending:
        if not isinstance(ty, dict):
            continue
        kind, value = next(iter(ty.items()))
        if kind == 'named':
            name, args = value['name'], value['args']
            key = name, encode(args) if args else ''
            if key in seen:
                continue
            seen.add(key)
            yield name
            if record := records.get(name):
                fields = dict(zip(record['params'], args))
                pending.extend(apply(f['ty'], fields) for f in record['fields'])
        elif 'elem' in value:
            pending.append(value['elem'])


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
        if not storage:
            return

        # Only carry operands along paths to parameterized storage. Closed
        # uses already contribute cleanup edges to the published calls.
        index = project.call_index
        reverse = defaultdict(list)
        for edges in (index.calls, index.methods):
            for name, children in edges.items():
                for child in children:
                    reverse[child].append(name)
        needed = selected_workers(reverse, storage)
        methods = defaultdict(list)
        for header in headers:
            for name, row in header['methods']:
                if name in needed:
                    methods[name].append(row)

        pending = []
        budget = FamilyBudget()

        def enter(name, types, caller=None):
            if name not in needed:
                return
            # Renamings cannot select different storage. Keep repeated
            # parameters correlated, including those below a constructor.
            key = name, encode(normalized(types)) if types else ''
            # A recursive application can have several parents but only needs
            # its stored representation and outgoing calls inspected once.
            parents = self.parents.get(key)
            if parents is None:
                self.parents[key] = parents = set()
                pending.append((key, types))
            if caller is not None:
                parents.add(caller)

        for root in roots:
            enter(root, [])
        for key, types in pending:
            name = key[0]
            if rows := methods.get(name):
                if not types:
                    # A published method itself exposes the registered alternatives.
                    for target in index.methods[name]:
                        enter(target, [], key)
                elif choices := routes(rows, types, budget):
                    for target, args in choices:
                        enter(target, args, key)
                    continue
            member = members[name]
            bindings = dict(zip(member['signature']['params'], types))
            if name in storage:
                for record in _stored(records, member, bindings):
                    if hook := hooks.get(record):
                        self.direct[hook].add(key)
                        enter(hook, [], key)
            # Match the published positions, including repeated callees.
            # The reachability index also appends resident metadata; that
            # is not another, untyped application of the adapter's target.
            sites = member.get('callTypes', ())
            for i, child in enumerate(member['calls']):
                if child in needed:
                    args = [apply(t, bindings) for t in sites[i]] if i < len(sites) else []
                    enter(child, args, key)
        if not self.direct:
            self.parents.clear()

    def affected(self, changed):
        seeds = (site for hook in self.direct.keys() & changed for site in self.direct[hook])
        return (name for name, _ in selected_workers(self.parents, seeds))
