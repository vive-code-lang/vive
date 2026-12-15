"""Declare authority for public callers that can reach a draft worker launch."""
from collections import Counter, defaultdict

from .calls import skipped_target_indices
from .signatures import declaration_name, headers
from .templates import expand_name


def _skipped_calls(files, workers):
    """Follow local and instantiated workers without merging checked private instances."""
    for src in files.values():
        if not src.skipped_calls:
            continue
        private = Counter(site for _, (site, hidden) in src.call_graph[0] if hidden)
        expanded = defaultdict(set)
        for line, (_, words) in src.trace("inactive_worker"):
            if len(words) > 1:
                expanded[line].add(words[1].partition("(")[0].partition("<")[0])
        for line, row in src.skipped_calls:
            if row[0].text.partition(".")[0] not in {"invoke", "call", "tail"}:
                continue
            caller = f"{src.path}:{line}"
            written = next((declaration_name(row, i) for i in skipped_target_indices(row)), "")
            for scope, env in workers.scopes(src, caller):
                _, name = expand_name(written, env)
                names = expanded[row[0].line]
                # Different importers can select different workers on this row.
                if not names or name in names:
                    names = {name}
                elif "{" in name:
                    names = names | {name}
                for target in names:
                    if (site := workers.site(scope, target)) and private[site] < 2:
                        yield caller, site


def propagate(files, workers):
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
    for caller, target in _skipped_calls(files, workers):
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
