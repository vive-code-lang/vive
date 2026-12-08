"""Track definition reads and ABI dependencies separately for each native object."""
from collections import Counter, defaultdict, deque
from functools import cache
import json

from manifest import encode


def unit_key(project, symbol):
    return encode([project, symbol])


def rendered(store, project, unit, previous):
    """Another target can reuse these definitions while its saved revisions survive."""
    prior, revision = previous
    if project == prior:
        return revision == unit["revision"]
    members = revision if isinstance(revision, list) else [(unit["symbol"], revision)]
    if [name for name, _ in members] != unit.get("members", [unit["symbol"]]):
        return False
    for name, generation in members:
        key = unit_key(prior, name)
        if store.expected("plan-unit", key) != generation:
            return False
        if store.get("plan-unit", key) != store.get("plan-unit", unit_key(project, name)):
            return False
    return True


class RecipeText:
    """One header and one line per definition, in gather order, root first."""

    @staticmethod
    def assemble(recipe, terms):
        header, records, bodies = json.loads(recipe)
        types = ",".join(terms[n] for n in records)
        definitions = ",\n".join(terms[n] for n in bodies)
        return f'{header[:-1]},"records":[{types}],"bodies":[\n{definitions}\n]}}\n'

    def __init__(self, text):
        self.text = text
        self.header = text[:text.index("\n")]

    def metadata(self):
        return json.loads(self.header + "]}")

    def spans(self):
        start = len(self.header) + 1
        while self.text[start] == "{":
            end = self.text.index("\n", start)
            yield start, end - 1 if self.text[end - 1] == "," else end
            start = end + 1

    def root(self):
        start, end = next(self.spans())
        return self.text[start:end]

    def find(self, body):
        # The gather visits each name once. Compare whole terms without
        # materializing unrelated definitions or their embedded strings.
        for start, end in self.spans():
            if end - start == len(body) and self.text.startswith(body, start):
                return start, end
        return None

    @staticmethod
    def replace(text, span, body):
        start, end = span
        return "".join((text[:start], body, text[end:]))


def read(path):
    """Retain the compact plan across refresh rounds. Expand each recipe once."""
    result = json.loads(path.read_bytes())
    with path.with_name(path.name + ".parts").open(encoding="utf-8") as rows:
        terms = [row.removesuffix("\n") for row in rows]
    with path.with_name(path.name + ".recipes").open(encoding="utf-8") as rows:
        result["recipes"] = (RecipeText.assemble(row, terms) for row in list(rows))
    return result


def fp_companions(units, linked, pack):
    """Close strict calls over the final plan, including unchanged worker recipes."""
    if pack:
        return {name for name, unit in units.items() if unit["fpWorker"]}
    pending = [n for unit in units.values() if unit["strict"] for n in unit["fpCalls"]]
    # An installed object can call either entry of a local worker.
    pending.extend(n for _, _, obj in linked.values() for n in obj["calls"])
    protected = set()
    while pending:
        name = pending.pop()
        if name in protected or name not in units or not units[name]["fpWorker"]:
            continue
        protected.add(name)
        pending.extend(units[name]["fpCalls"])
    return protected


def worker_frames(units):
    """Use one layout per worker across the final set of recipe revisions."""
    offers = defaultdict(Counter)
    for unit in units.values():
        for target, positions in unit["uses"].get("frames", ()):
            offers[target][tuple(positions)] += 1
    plans = defaultdict(dict)
    if not offers:
        return plans
    # Pick the most frequent layout. A site offering more slots can also use it.
    frames = {}
    for target, choices in offers.items():
        if target in units and not units[target]["host"]:
            positions = max(choices, key=lambda p: (choices[p], len(p), p))
            plans[target][target] = frames[target] = positions
    for name, unit in units.items():
        for target, positions in unit["uses"].get("frames", ()):
            if target in frames and set(frames[target]).issubset(positions):
                plans[name][target] = frames[target]
    return plans


def computed_rows(plan, units):
    """One emitted definition owns the data for all compiled and header copies."""
    @cache
    def imports(name):
        return set(units[name]["imports"])

    readers, providers, public = defaultdict(dict), {}, set()
    for obj in plan:
        for name in obj.get("members", [obj["symbol"]]):
            for data, supplied, header in units[name].get("rows", ()):
                readers[data].setdefault(obj["symbol"], name)
                if supplied:
                    # Prefer the definition to a caller that imported a copy.
                    current = providers.get(data)
                    if current is None or units[name]["root"] in imports(current):
                        providers[data] = name
                if header:
                    public.add(data)
    bindings = defaultdict(dict)
    for data, provider in providers.items():
        # Grouped members share one translation unit. Its first reader
        # can define private storage before the rest of the group.
        internal = len(readers[data]) == 1 and provider in readers[data].values() and data not in public
        for reader in readers[data]:
            bindings[reader][data] = (provider, internal)
    return bindings, sorted(public & providers.keys())


def joined_unit(first, group):
    return dict(first, members=[u["symbol"] for u in group],
                revision=[[u["symbol"], u["revision"]] for u in group],
                runtime=any(u["runtime"] for u in group),
                calls=sorted({n for u in group for n in u["calls"]}))


def worker_groups(plan, together):
    """Only combine live workers. Admission and refresh still track each member."""
    units = {u["symbol"]: u for u in plan}
    for names in together:
        group = [units[n] for n in names if n in units]
        if len(group) < 2:
            continue
        if any(u["host"] or u["states"] or "members" in u for u in group):
            raise ValueError("native.together cannot move a host or a shared disposer")
        first = group[0]
        units[first["symbol"]] = dict(joined_unit(first, group), together=True,
                                      imports=sorted({n for u in group for n in u["imports"]}))
        for unit in group[1:]:
            del units[unit["symbol"]]
    return list(units.values())


def objects(link):
    """Keep planning and dependencies per entry, even for a shared disposer."""
    owners, parents = {}, {}

    def root(name):
        while name in parents:
            parent = parents[name]
            parents[name] = parents.get(parent, parent)
            name = parents[name]
        return name

    # One entry can connect otherwise separate groups of store users.
    for name in link["order"]:
        for state in link["units"][name]["states"]:
            first = owners.setdefault(encode(state), name)
            left, right = root(name), root(first)
            if left != right:
                parents[left] = right
    groups = {}
    for name in link["order"]:
        groups.setdefault(root(name), []).append(link["units"][name])
    for group in groups.values():
        # A handle lender and its host entries share a disposer. Keep
        # their public header even if the lender came first in the plan.
        first = next((unit for unit in group if unit["host"]), group[0])
        if len(group) == 1:
            yield first
        else:
            yield joined_unit(first, group)


def linked_plan(link, installed, *, pack):
    """Follow host and header calls through source groups and installed objects.

    An archive keeps source and installed workers for future links. At either
    boundary a source definition takes precedence over an installed one.
    """
    plan = list(objects(link))
    owners = {name: unit for unit in plan for name in unit.get("members", [unit["symbol"]])
              if not link["units"][name]["host"]}
    live, pending = set(), list(installed) if pack else []

    def include(unit):
        if unit["symbol"] not in live:
            live.add(unit["symbol"])
            pending.extend(unit["calls"])

    for unit in plan:
        if pack or unit["host"]:
            include(unit)
    linked = {}
    while pending:
        name = pending.pop()
        if name in owners:
            include(owners[name])
        elif name not in linked:
            linked[name] = installed[name]
            pending.extend(installed[name][2]["calls"])
    return [unit for unit in plan if unit["symbol"] in live], linked


def anchors(nodes):
    # A generic worker is instantiated from its nearest concrete caller.
    roots = {n: row["source"] for n, row in nodes.items() if row["concrete"]}
    pending = deque(roots)
    while pending:
        name = pending.popleft()
        for callee in nodes[name]["calls"]:
            if callee not in roots:
                roots[callee] = roots[name]
                pending.append(callee)
    return roots


def _interface(body):
    decl = json.loads(body)["decl"]
    del decl["body"], decl["labels"]
    # Repeated occurrences of the same type need only one layout.
    decl["locals"] = list(dict.fromkeys(encode(s["ty"]) for s in decl["locals"]))
    return decl


def _copy_readers(old, bodies, pending):
    """Only explicit local units open whole workers without applying an import budget."""
    if len(bodies) != 1 or len(pending) < 2:
        return []
    target, = bodies
    units = old["units"]
    if target not in pending or not old["nodes"][target]["concrete"] or not units[target]["uses"].get("opened"):
        return []
    readers = sorted(pending - {target})
    if all(units[n]["uses"]["localCopies"] and target in units[n]["imports"] for n in readers):
        return readers
    return []


def _replace_copies(result, units, target, readers, saved):
    """Retain placement only when each recipe holds the exact same definition."""
    if result["uses"] != [[target, units[target]["uses"]]]:
        return False
    new, = result["recipes"]
    result["recipes"] = (new,)
    previous, current = RecipeText(saved(target)), RecipeText(new)
    before, after = previous.root(), current.root()
    if previous.header != current.header or _interface(before) != _interface(after):
        return False
    reachable = {n for n, _ in result["nodes"]}
    spans = {}
    for name in readers:
        source = RecipeText(saved(name))
        header = source.metadata()
        # Initializers can require the original, unsubstituted code. Preparing
        # a frame can depend on calls through several forwarding workers.
        if (not reachable.isdisjoint(header["directCalls"]) or
                any(b["decl"]["name"] == target for b in (header.get("initializers") or {}).get("bodies", ()))):
            return False
        span = source.find(before)
        if span is None:
            return False
        spans[name] = span

    def recipes():
        yield new
        for name, span in spans.items():
            yield RecipeText.replace(saved(name), span, after)

    result["recipes"] = recipes()
    result["units"].extend(units[n] for n in readers)
    result["uses"].extend([n, units[n]["uses"]] for n in readers)
    return True


def refresh(old, changed, compile_plan, previous_fact, inline, saved=None):
    nodes = old["nodes"]
    if not changed <= {row["source"] for row in nodes.values()}:
        return None
    roots = anchors(nodes)
    bodies = {n for n, row in nodes.items() if row["source"] in changed}
    boundaries = []
    clients = defaultdict(set)
    prices = defaultdict(set)
    pending = set()
    unread = set(bodies)
    for name, unit in old["units"].items():
        if not unit["host"]:
            boundaries.append(name)
        uses = unit["uses"]
        if not bodies.isdisjoint(uses["bodies"]):
            pending.add(name)
            unread.difference_update(uses["bodies"])
        for callee in uses["boundaries"]:
            clients[callee].add(name)
            # A header supplies the local import policy of its outlined
            # store workers. Replan one through that header's source.
            if name in inline and callee != unit["root"] and nodes[callee]["changesStore"]:
                roots[callee] = nodes[unit["root"]]["source"]
        for callee in uses["prices"]:
            prices[callee].add(name)
    # Archive roots can include foreign declarations without a recipe. Their
    # grants must still be checked if the declarations change.
    if unread:
        return None

    copies = _copy_readers(old, bodies, pending) if saved is not None else []
    pending.difference_update(copies)
    results, done = [], set()
    while pending:
        requested = sorted({roots[old["units"][n]["root"]] for n in pending})
        selection = dict(roots=requested, boundaries=boundaries, selected=sorted(pending),
                         bankRoots=old["bankRoots"], singleUses=old["singleUses"])
        try:
            result = compile_plan(selection)
        except ValueError:
            # An edit may make a former root unreachable or generic. Recheck
            # the actual exports before reporting a specialization error.
            return None
        # An ordinary slice can reuse checked source bodies even when another
        # root needs specialization. Worker identities are rebased in either
        # case. A switch to specialization in an ordinary link needs new placement.
        if result["specialized"] and not old["specialized"]:
            return None
        # Changed ownership, provider selection or saved banks require a new
        # global placement. Unchanged placement lets a body edit stop at an
        # opaque call unless the concrete worker's boundary facts also changed.
        results.append(result)
        done.update(pending)
        pending = set()
        # A sole host can retain its worker after an edit changes its
        # forwarding shape. Both plans must establish independent ownership.
        owned = {old["units"][symbol]["root"] for symbol, uses in result["uses"]
                 if uses["ownsEntry"] and old["units"][symbol]["uses"]["ownsEntry"]}
        for n, row in result["nodes"]:
            before = nodes.get(n)
            if before == row:
                continue
            if before is None:
                return None
            entry = row["directEntry"] if n in owned else before["directEntry"]
            if dict(before, price=row["price"], directEntry=entry) != row:
                return None
            nodes[n] = row
            pending.update(prices[n] - done)
            # Changing whether a transfer is transparent affects callers outside loops too.
            if (before["price"] == 0) != (row["price"] == 0):
                pending.update(clients[n] - done)
        for n, fact in result["facts"]:
            if clients[n] and previous_fact(n) != fact:
                pending.update(clients[n] - done)
        if copies:
            target, = bodies
            # A change in placement or ABI takes the ordinary refresh path.
            if (not pending and result["facts"] == [[target, previous_fact(target)]] and
                    _replace_copies(result, old["units"], target, copies, saved)):
                return results
            pending.update(copies)
            copies = []
    return results


def update(store, project, compile_plan, changed, stats, inline, *, located=False):
    def saved(name):
        return store.get("plan-unit", unit_key(project, name))

    def fact(name):
        return store.json("plan-facts", unit_key(project, name))

    results = None
    if changed is not None:
        plan = store.json("link-plan", project)
        results = refresh(plan, changed, compile_plan, fact, inline, None if located else saved)
    if results is None:
        result = compile_plan(None)
        plan = dict(nodes=dict(result["nodes"]), specialized=result["specialized"],
                    bankRoots=result["bankRoots"], singleUses=result["singleUses"], reads=result["reads"], units={},
                    order=[r["symbol"] for r in result["units"]])
        results = [result]
    for result in results:
        for name, boundary in result["facts"]:
            key = unit_key(project, name)
            value = encode(boundary)
            if store.get("plan-facts", key) != value:
                store.save("plan-facts", key, value)
        uses = dict(result["uses"])
        for unit, value in zip(result["units"], result["recipes"], strict=True):
            name = unit["symbol"]
            stats["planned"].append(name)
            key = unit_key(project, name)
            if store.get("plan-unit", key) != value:
                store.save("plan-unit", key, value)
            plan["units"][name] = dict(unit, uses=uses[name], revision=store.expected("plan-unit", key))
    store.save("link-plan", project, encode(plan))
    return plan
