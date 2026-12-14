"""Declare authority for public callers that can reach a draft worker launch."""
from collections import defaultdict

from .signatures import headers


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
