"""Supply the new inputs of a fragment selected from the bundled SDK."""
from collections import defaultdict
from itertools import groupby
from pathlib import Path
import re

from .captures import Fragment, operands, worker_sites
from .draft import _run
from .template_inputs import insert_inputs


def _apply(src, row, gap, before, after, slots, rebound):
    name = before["name"]
    if after is None:
        src.review(row[0].start, f"the standard library no longer exports the fragment {name}")
        return set()
    old, new = before["parameters"], after["parameters"]
    keys, names = [p["name"] for p in old], [p["name"] for p in new]
    first = 2 if row[0].text == "expand" else 1
    whole = [t.text for t in row[first:]] in ([".."], ["(", "..", ")"])
    if keys != names[:len(keys)]:
        if whole and set(keys) <= set(names) and all("default" not in p for p in old):
            return set(names) - set(keys)
        src.review(row[0].start, f"pass {name}'s inputs in 1.0 order ({', '.join(names)})")
        return set()

    # Some draft defaults read the caller's place of the same name. A
    # trailing range preserves it when that input became required.
    required = {p["name"] for p, q in zip(old, new)
                if p.get("default") == p["name"] and "default" not in q} - rebound
    added = new[len(old):]
    optional = {p["name"] for p in added if "default" in p}
    extra = [p["name"] for p in added if "default" not in p or optional & slots]
    if not extra and not required:
        return set()
    if not gap and not optional:
        insert_inputs(src, row, first, [".."], False)
    elif extra and (not whole or required or optional):
        insert_inputs(src, row, first, extra, False)
    return set(extra) | required


def _observations(files, calls):
    # Map a checked target to the caller's name for it, including closures.
    aliases = {key: name for key, name, _ in worker_sites(files)}
    workers, local = {}, {}
    for src in files.values():
        for p in src.procedures:
            key = p["sourceName"], p["location"]
            name = aliases.get(key, p["sourceName"].rsplit(".", 1)[-1])
            workers[p["name"]] = name
            local[p["origin"], p["sourceName"]] = name
    bodies = {}
    for path, uses in calls.items():
        starts = {line for _, _, line in uses}
        header = None
        for line, text in enumerate(path.read_text().splitlines(), 1):
            if line in starts:
                header = line
            elif header and text and not text[0].isspace():
                header = None
            elif header:
                bodies[f"{path}:{line}"] = (path, header), text
    slots = {str(path): set() for path in calls}
    literal = defaultdict(set)
    # A draft selection such as `calls Short: min` leaves Short_min in
    # the checked body. The expression reader still saw the SDK's min.
    spellings = defaultdict(set)
    for src in files.values():
        for site, name in src.trace("external_workers"):
            spellings[site].add(name)
    for src in files.values():
        for proc in src.procedures:
            names = {s["name"] for s in proc["args"] + proc["locals"]}
            for op in proc["body"]:
                site = op["location"]
                path = site.rpartition(":")[0]
                if path in slots:
                    slots[path].update(names & operands(op))
                if op["targets"] and site in bodies:
                    header, text = bodies[site]
                    called = {name for target in op["targets"]
                              if (name := local.get((proc["origin"], target), workers.get(target)))}
                    if called:
                        called.update(spellings[site])
                        literal[header].update(called.intersection(re.findall(r"\w+", text)))
    return slots, literal


def bind(files, signature):
    calls = defaultdict(dict)
    for src in files.values():
        for call, (provider, (line, bindings)) in src.trace("fragment_use"):
            path = Path(src.locate(provider))
            if path.is_relative_to(src.draft / "core/std"):
                rebound = calls[path].setdefault((src, call, line), set())
                rebound.update(name for name, value in bindings if value != name)
    if not calls:
        return []

    # Only count slots used by the draft expansion. For example, UlebGroup
    # read the caller's policies only when its diagnostic branch was active.
    slots, literal = _observations(files, calls)
    sources = {src for uses in calls.values() for src, _, _ in uses}
    rows = {(src, line): list(ts) for src in sources
            for line, ts in groupby(src.tokens, key=lambda t: t.line)}
    gaps = {(src, line) for src in sources for line, *_ in src.trace("template_ranges")}
    expansions = []
    for path, uses in calls.items():
        draft = next(iter(uses))[0].draft
        before, _ = _run(draft, "surfaceCompiler", "signature", path)
        old = {t["declaration"]["line"]: t for t in before["templates"] if t["scope"] == "local"}
        new = {t["name"]: t for t in signature(path.relative_to(draft))["templates"] if t["public"]}
        for (src, call, line), rebound in uses.items():
            if line not in old:
                continue  # Assembly rows have no fragment signature.
            selected = old[line]
            target = new.get(selected["name"])
            added = _apply(src, rows[src, call], (src, call) in gaps, selected, target, slots[str(path)], rebound)
            workers = literal[path, line]
            if target and workers:
                syntax = {p["name"] for p in target["parameters"] if p["mode"] == "syntax"}
                for worker in sorted(workers - syntax):
                    src.review(src.offset(call), f"draft {selected['name']} called your {worker}. "
                               "Put that calculation in a local fragment with an explicit syntax input.")
            expansions.append(Fragment(callers={f"{src.path}:{call}"}, slots=slots[str(path)],
                                       inputs=added, syntax=workers))
    return expansions
