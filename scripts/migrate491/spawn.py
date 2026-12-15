"""Declare authority for public callers that can reach a draft worker launch."""
from collections import defaultdict

from .products import name_end
from .signatures import declaration_name, headers


def _local_calls(src):
    """Resolve unselected storage calls to unique declarations in their source file."""
    if not src.skipped_calls:
        return
    sites = defaultdict(list)
    for h in headers(src):
        if h.kind == "proc":
            sites[h.name].append(f"{src.path}:{h.tokens[0].line}")
    private = {site for _, (site, hidden) in src.call_graph[0] if hidden}
    expanded = defaultdict(set)
    for line, (_, words) in src.trace("inactive_worker"):
        if len(words) > 1:
            expanded[line].add(words[1].partition("(")[0].partition("<")[0])
    for line, row in src.skipped_calls:
        if row[0].text.partition(".")[0] not in {"invoke", "call", "tail"}:
            continue
        end = name_end(row)
        written = next((declaration_name(row, i) for i, t in enumerate(row) if t.start >= end), "")
        names = expanded[row[0].line]
        if not names or "{" in written:
            names = names | {written}
        for name in names:
            targets = sites.get(name, ())
            if len(targets) == 1 and targets[0] not in private:
                yield f"{src.path}:{line}", targets[0]


def propagate(files):
    """A public launch bound applies even to a caller of a specialization without a launch."""
    edges = {"fork": "->", "parallel": "|"}
    skipped = {f"{src.path}:{line}" for src in files.values() for line, row in src.skipped_calls
               if row[0].text in edges and any(t.text == edges[row[0].text] for t in row)}
    reached = skipped | {site for src in files.values() for site in src.spawn}
    if not reached:
        return
    callers = defaultdict(set)
    graphs = {id(src.call_graph): src.call_graph for src in files.values()}
    declared = set(reached)
    for sites, calls in graphs.values():
        # Public instances share one authored bound. Private instances and
        # method nodes retain their individual checked edges.
        nodes = defaultdict(object, {n: site for n, (site, private) in sites if not private or site in skipped})
        declared.update(nodes.values())
        for caller, target in calls:
            callers[nodes[target]].add(nodes[caller])
    for src in files.values():
        for caller, target in _local_calls(src):
            declared.add(caller)
            callers[target].add(caller)
    pending = list(reached)
    while pending:
        for caller in callers[pending.pop()] - reached:
            pending.append(caller)
            reached.add(caller)
    declared.intersection_update(reached)
    for src in files.values():
        src.spawn = declared


def rewrite(src):
    if not src.spawn:
        return
    for h in headers(src):
        if (h.public or h.kind == "method") and f"{src.path}:{h.tokens[0].line}" in src.spawn:
            src.replace(h.end, h.end, " !{spawn}", order=1)
