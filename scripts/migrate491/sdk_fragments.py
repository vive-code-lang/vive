"""Supply the new inputs of templates selected from the bundled SDK."""
from collections import defaultdict
import re

from .captures import Fragment, operands, worker_sites
from .collections import ROW_FAMILIES
from .draft import _run
from .numbers import instance_arguments, observed_instance
from .template_inputs import insert_inputs


def _apply(src, row, gap, before, after, slots, rebound, children):
    name = before["name"]
    if after is None:
        src.review(row[0].start, f"the standard library no longer exports the {before['kind']} {name}")
        return set()
    old, new = before["parameters"], after["parameters"]
    keys, names = [p["name"] for p in old], [p["name"] for p in new]
    first = 2 if row[0].text in ("expand", "instantiate") else 1
    whole = [t.text for t in row[first:]] in ([".."], ["(", "..", ")"])
    first_old = names.index(keys[0]) if keys and keys[0] in names else 0
    leading = names[:first_old]
    if keys != names[first_old:first_old + len(keys)]:
        if whole and set(keys) <= set(names) and all("default" not in p for p in old):
            return set(names) - set(keys)
        src.review(row[0].start, f"pass {name}'s inputs in 1.0 order ({', '.join(names)})")
        return set()

    new = new[first_old:]
    # Some draft defaults read the caller's place of the same name. A
    # trailing range preserves it when that input became required.
    required = {p["name"] for p, q in zip(old, new)
                if p.get("default") == p["name"] and "default" not in q} - rebound
    added = new[len(old):]
    optional = {p["name"] for p in added if "default" in p}
    extra = [p["name"] for p in added if "default" not in p or optional & slots]
    role = "store" if "store" in names else "child"
    if role in names and any(len(places) > 1 for places in children.values()):
        src.review(row[0].start, f"{name}'s workers used different first places. "
                   "Give each worker its own input in a local fragment.")
        return set()
    selected = set().union(*children.values())
    moved = role in leading + extra and any(n != role for n in selected)
    explicit = []
    if moved:
        if len(selected) == 1:
            child, = selected
        else:
            request = (row[0].start, "frame_storage", children)
            child = instance_arguments(src, {role: request}, caller_scope=True, unused="_").get(role)
            if child is None:
                return set()
        if role in leading:
            leading[leading.index(role)] = child
        else:
            i = extra.index(role)
            extra[i] = child
            explicit = extra[:i + 1]
    if leading and (not whole or moved):
        # A single leading range leaves all existing positional inputs intact.
        positional = not moved and not gap and not added and all("default" not in p for p in old)
        insert_inputs(src, row, first, [".."] if positional else leading, True)
    if not extra and not required:
        return set(leading)
    if not gap and not optional:
        insert_inputs(src, row, first, [*explicit, ".."], False)
    elif extra and (not whole or required or optional or explicit):
        insert_inputs(src, row, first, extra, False)
    return set(leading + extra) | required


def _observations(files, calls):
    # Map a checked target to the caller's name for it, including closures.
    aliases = {key: name for key, name, _ in worker_sites(files)}
    workers, local = {}, {}
    providers = {str(path) for path in calls if path.name in ROW_FAMILIES}
    for src in files.values():
        for p in src.procedures:
            # Instantiated SDK workers inherit the caller's origin.
            if p["location"].rpartition(":")[0] in providers:
                continue
            key = p["sourceName"], p["location"]
            name = aliases.get(key, p["sourceName"].rsplit(".", 1)[-1])
            workers[p["name"]] = name
            local[p["origin"], p["sourceName"]] = name
    bodies, indexed = {}, {}
    for path, uses in calls.items():
        starts = {line for _, _, line in uses}
        header = None
        for line, text in enumerate(path.read_text().splitlines(), 1):
            if path.stem in {"indexed_sort", "indexed_heap", "indexed_select"}:
                if arg := re.match(r"\s*\w+\s+(\.\.|child)\s", text):
                    indexed[f"{path}:{line}"] = arg[1]
            if line in starts:
                header = line
            elif header and text and not text[0].isspace():
                header = None
            elif header:
                bodies[f"{path}:{line}"] = (path, header), text
    slots = {str(path): set() for path in calls}
    literal, forwarded = defaultdict(set), defaultdict(set)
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
                if site in indexed and op["words"][0] == "call":
                    _, target, child, *_ = op["words"]
                    forwarded[proc["origin"], site, target].add(child)
                if op["targets"] and site in bodies:
                    header, text = bodies[site]
                    called = {name for target in op["targets"]
                              if (name := local.get((proc["origin"], target), workers.get(target)))}
                    if called:
                        called.update(spellings[site])
                        literal[header].update(called.intersection(re.findall(r"\w+", text)))
    # Indexed workers used to forward their entire input prefix by name.
    # The SDK now passes the first place explicitly.
    children = defaultdict(lambda: defaultdict(set))
    if indexed:
        for src in files.values():
            parameters = {s["name"]: s["parameters"] for s in src.signatures}
            for i, (column, (target, _)) in src.trace("worker_target"):
                at = str(src.path), i
                path, line, _ = src.authored(*at, column)
                site = f"{path}:{line}"
                places = forwarded.get((at[0], site, target))
                # Exclusive slice calls split the first argument into several
                # physical slots. Leading '..' used the logical input name.
                if not places and indexed.get(site) == ".." and (args := parameters.get(target)):
                    places = {args[0]["name"]}
                if places:
                    _, use = observed_instance(src, *at)
                    while use and use.site:
                        children[use.site][use.parent].update(places)
                        use = use.parent
    return slots, literal, children


def _family_workers(files):
    """Pass the selected draft workers as explicit SDK family inputs."""
    roles = {"into_sequence.vive": ("pop_front", "pop_back", "len", "release_empty"),
             "map_projections.vive": ("release_empty",),
             "int32_rows_api.vive": (),
             "byte_lookup_api.vive": ("byte_translate", "translate_row_blocks")}
    sites = {(src.path, n): (src, path) for src in files.values()
             for n, (provider, _) in src.trace("family_use")
             if src.bundled(path := src.path_for(provider)) in roles}
    if not sites:
        return
    bodies = {p: p.read_text().splitlines() for p in {path for _, path in sites.values()}}
    choices = defaultdict(set)
    for src in files.values():
        for i, (col, (target, rows)) in src.trace("worker_target"):
            path, line, column = src.authored(str(src.path), i, col)
            if path in bodies:
                # A draft prefix can redirect the name written at this SDK call.
                written = bodies[path][line - 1][column - 1:]
                if path.name == "int32_rows_api.vive":
                    if not written.startswith("int32_{provider}_integer_layout"):
                        continue
                    name = dict(rows[-1][1][1])["provider"]
                else:
                    name = re.match(r"(?:invoke\s+)?(\w+)", written)[1]
                _, use = observed_instance(src, str(src.path), i)
                choices[use.site, name].add(src.qualified_symbols.get(target, target))
    for site, (src, path) in sites.items():
        row = src.rows[site[1]]
        # Int32Rows takes complete layout names in the existing provider list.
        layouts = [t for t in row[2:] if (site, t.text) in choices] if path.name == "int32_rows_api.vive" else []
        workers = []
        for name in roles[path.name] or [t.text for t in layouts]:
            targets = choices[site, name]
            if len(targets) != 1:
                src.review(row[0].start, f"pass {row[1].text} the selected {name} worker")
                break
            workers.extend(targets)
        else:
            src.worker_imports.update(workers)
            if path.name == "int32_rows_api.vive":
                for token, worker in zip(layouts, workers):
                    src.replace(token.start, token.end, worker)
                continue
            if path.name == "into_sequence.vive":
                prefix = workers[0].removesuffix("_pop_front")
                if workers != [prefix + "_" + role for role in roles[path.name]]:
                    src.review(row[0].start, "IntoSequence needs one prefix for " + ", ".join(workers))
                    continue
                workers = [prefix]
            insert_inputs(src, row, 2, workers, False)


def bind(files, signature):
    _family_workers(files)
    calls = defaultdict(dict)
    for src in files.values():
        for kind in ("fragment_use", "family_use"):
            for call, (provider, (line, bindings)) in src.trace(kind):
                path = src.path_for(provider)
                module = src.bundled(path)
                if module and (kind == "fragment_use" or module in ROW_FAMILIES):
                    rebound = calls[path].setdefault((src, call, line), set())
                    rebound.update(name for name, value in bindings if value != name)
    return _expansions(files, signature, calls) if calls else ()


def _introduced(files):
    # A worker output first bound inside an SDK fragment can now be a
    # required place input. Declare it in the original procedure's frame.
    outputs = defaultdict(list)
    for src in files.values():
        bindings = defaultdict(dict)
        for at, (worker, name) in src.trace("sdk_local"):
            file, (line, _) = at
            _, use = observed_instance(src, file, line)
            if use.site:
                bindings[worker.partition("<")[0]][name] = at, use.site
        for proc in src.procedures:
            if not (local := bindings.get(proc["sourceName"])):
                continue
            file, _, line = proc["location"].rpartition(":")
            if not (owner := files.get(src.path_for(file))):
                continue
            for slot in proc["locals"]:
                if binding := local.get(slot["name"]):
                    at, site = binding
                    place = dict(site=at, name=slot["name"], type=slot["type"],
                                 lexical=False, shared=True, earlier=True)
                    outputs[site].append((owner, int(line), place))
    return outputs


def _expansions(files, signature, calls):
    # Resolve the SDK inputs once the enclosing template scopes are known.
    # Only count slots used by the draft expansion. For example, UlebGroup
    # read the caller's policies only when its diagnostic branch was active.
    slots, literal, children = _observations(files, calls)
    outputs = _introduced(files)
    sources = {src for uses in calls.values() for src, _, _ in uses}
    gaps = {(src, line) for src in sources for line, *_ in src.trace("template_ranges")}
    for path, uses in calls.items():
        caller = next(iter(uses))[0]
        before, _ = _run(caller.draft, "surfaceCompiler", "signature", path)
        if "templates" not in before:  # The SDK file contains only assembly rows.
            continue
        old = {t["declaration"]["line"]: t for t in before["templates"] if t["scope"] == "local"}
        new = {t["name"]: t for t in signature("core/std/" + caller.bundled(path)).get("templates", ()) if t["public"]}
        for (src, call, line), rebound in uses.items():
            if line not in old:
                continue  # Assembly rows have no fragment signature.
            selected = old[line]
            target = new.get(selected["name"])
            added = _apply(src, src.rows[call], (src, call) in gaps, selected, target,
                           slots[str(path)], rebound, children[src.path, call])
            params = {p["name"]: p["mode"] for p in target["parameters"]} if target else {}
            for owner, header, slot in outputs.get((src.path, call), ()):
                if slot["name"] in added and params.get(slot["name"]) == "place":
                    owner._traces.setdefault("assignments", []).append((owner.offset(header), slot))
            if target and target["requires_body"] and not selected["requires_body"]:
                src.required_sdk_blocks.add(call)
            workers = literal[path, line]
            syntax = {name for name, mode in params.items() if mode == "syntax"}
            if target and workers:
                for worker in sorted(workers - syntax):
                    src.review(src.offset(call), f"draft {selected['name']} called your {worker}. "
                               "Put that calculation in a local fragment with an explicit syntax input.")
            yield Fragment(callers={f"{src.path}:{call}"}, slots=slots[str(path)], inputs=added,
                           syntax=workers | (syntax & added))
