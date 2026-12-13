"""Expose the caller places and workers used by checked draft fragment expansions."""
from collections import defaultdict
from dataclasses import dataclass, field
from itertools import groupby
from pathlib import Path
import re


@dataclass
class Fragment:
    callers: set = field(default_factory=set)
    bound: set = field(default_factory=set)
    rebound: set = field(default_factory=set)
    slots: set = field(default_factory=set)
    workers: set = field(default_factory=set)
    inputs: set = field(default_factory=set)
    conflicts: set = field(default_factory=set)

    def observe(self, slots, workers, written, forwarded):
        self.conflicts.update(self.rebound & forwarded & slots)
        required = ((written | forwarded) & (slots | workers)) - self.bound
        changed = bool(required - self.inputs or slots - self.slots or workers - self.workers)
        self.inputs.update(required)
        self.slots.update(slots)
        self.workers.update(workers)
        return changed


def insert_inputs(src, row, first, values, front):
    parens = first < len(row) and row[first].text == "(" and row[first].start == row[first-1].end
    if parens:
        gap = ", " if len(row) > first + 2 else ""
        text = ", ".join(values)
        pos = row[first].end if front else row[-1].start
        text = text + gap if front else gap + text
    else:
        pos = row[first-1].end if front else row[-1].end
        text = " " + " ".join(values)
    src.replace(pos, pos, text, order=-2 if front else 1)


def _expose(fragment, src, row, rows, gaps):
    for name in sorted(fragment.conflicts):
        src.review(row[0].start, f"the draft selected the caller's place {name}. "
                   f"Rename the fragment input {name} and pass the caller's place separately.")
    names = sorted(fragment.inputs)
    if not names:
        return
    first = next(i for i, t in enumerate(row) if t.text == "fragment") + 2
    end = next((i for i in range(first, len(row)) if row[i].text == "local"), len(row))
    # Required inputs precede defaults. Keep the old positional bindings
    # intact by supplying a prefix in this case, or a same-name suffix.
    front = any(t.text == "=" for t in row[first:end])
    inputs = [("syntax " if name in fragment.workers else "place ") + name for name in names]
    insert_inputs(src, row[:end], first, inputs, front)
    for site in fragment.callers:
        caller, args = rows[site]
        if not front and site in gaps:
            last = args[-2] if args[-1].text == ")" else args[-1]
            if last.column == gaps[site]:
                continue
        first = 2 if args[0].text == "expand" else 1
        insert_inputs(caller, args, first, names if front or site in gaps else [".."], front)


def operands(op):
    # A frame window contains its base, offset and count.
    arguments = set(op["words"][1:]) - set(op["targets"])
    return {n for arg in arguments for n in re.split(r"[\[\],]", arg)}


def rewrite(files, sdk=()):
    fragments = defaultdict(Fragment)
    for src in files.values():
        for call, (provider, (line, bindings)) in src.trace("fragment_use"):
            path = Path(src.locate(provider))
            if path not in files:
                continue
            f = fragments[f"{path}:{line}"]
            f.callers.add(f"{src.path}:{call}")
            for name, value in bindings:
                f.bound.add(name)
                if value != name:
                    f.rebound.add(name)
    if not fragments:
        return

    rows, owner, words, gaps = {}, {}, {}, {}
    forwarded = defaultdict(set)
    for src in files.values():
        active = None
        for line, ts in groupby(src.tokens, key=lambda t: t.line):
            row = list(ts)
            site = f"{src.path}:{line}"
            rows[site] = src, row
            if active and row[0].column > margin:
                owner[site] = active
                labels = [t.text for t in row]
                words[site] = set(labels)
                if ":=" in labels:
                    active.bound.update(labels[:labels.index(":=")])
                elif labels[0] == "let":
                    active.bound.update(labels[:labels.index("=")] if "=" in labels else labels)
            elif site in fragments and any(t.text == "fragment" for t in row[:2]):
                active, margin = fragments[site], row[0].column
            else:
                active = None
        for line, col, _, required, optional in src.trace("template_ranges"):
            site = f"{src.path}:{line}"
            gaps[site] = col
            if site in owner:
                words[site].update(required + optional)
        for pos, names in src.trace("fragment_roles"):
            forwarded[f"{src.path}:{src.position(pos)[0]}"].update(names)
        for pos, (kind, fields) in src.trace("forwarding"):
            site = f"{src.path}:{src.position(pos)[0]}"
            for name, override in fields:
                if kind in ("scope", "frame") and override != "":
                    forwarded[site].add(name)
                elif kind == "mixed" and override and override.split()[-1].lstrip("&") == name:
                    forwarded[site].add(name)

    declarations = {(target, f"{src.path}:{src.position(pos)[0]}"): name
                    for src in files.values() for pos, (target, name) in src.trace("worker")}
    origins = {src: dict(src.bindings["origins"]) for src in files.values()}
    for src in files.values():
        # A caller can compile a local worker written in an imported fragment.
        workers = {p["name"]: (name, owner.get(p["location"])) for p in src.procedures
                   if (name := declarations.get((p["sourceName"], p["location"])))}
        for proc in src.procedures:
            slots = {s["name"]: owner.get(s["at"]) for s in proc["args"] + proc["locals"]}
            for op in proc["body"]:
                site = op["location"]
                if fragment := owner.get(site):
                    outer = {n for n in operands(op) if n in slots and slots[n] is not fragment}
                    called = {workers[target][0] for target in op["targets"]
                              if target in workers and workers[target][1] is not fragment}
                    provider = rows[site][0]
                    if provider is not src:
                        called.update(name for name in op["targets"]
                                      if name in origins[src] and origins[src][name] != origins[provider].get(name))
                    fragment.observe(outer, called, words[site], forwarded[site])

    # A nested call also needs any caller bindings forwarded implicitly.
    pending = [*fragments.values(), *sdk]
    while pending:
        inner = pending.pop()
        for site in inner.callers:
            if (outer := owner.get(site)) and outer.observe(
                    inner.slots, inner.workers, words[site], forwarded[site] | inner.inputs):
                pending.append(outer)
    for site, fragment in fragments.items():
        if fragment.inputs or fragment.conflicts:
            _expose(fragment, *rows[site], rows, gaps)
