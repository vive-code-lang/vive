"""Preserve standard library call names, positions and shared reads."""
from collections import Counter, defaultdict
from pathlib import Path

from . import interfaces, packages
from .calls import after_type_args
from .edits import Source, fresh


_NAMES = {
    "slice_join.vive": {"slice_join_words": "slice_join_copy"},
    "slice_clone.vive": {"slice_repeat_word": "vector_from_slice", "slice_to_vec_word": "vector_from_slice"},
    "sequence_resize.vive": {"vector_resize_words": "vector_resize_copy"},
    "owned_vector.vive": {"vector_order_at": "vector_compare_at", "vector_resize_to": "vector_resize_exact",
                          "vector_read_word": "vector_copy_at", "vector_replace_word": "vector_replace"},
    "linked_list.vive": {"list_len_ref": "list_len"},
    **dict.fromkeys(("deque_storage.vive", "owned_deque.vive"), {
        "deque_len_ref": "deque_len", "deque_capacity_ref": "deque_capacity",
        "deque_resize_words": "deque_resize_copy",
    }),
    **dict.fromkeys(("heap_storage.vive", "binary_heap.vive"), {
        "heap_len_ref": "heap_len", "heap_capacity_ref": "heap_capacity",
    }),
    "btree.vive": {
        "btree_read_len": "btree_len",
        "btree_get_word": "btree_copy",
        "btree_take": "btree_remove_entry",
    },
    "btree_set.vive": {"btree_set_read_len": "btree_set_len"},
    "byte_copy.vive": {"byte_copy_into": "byte_copy"},
    # Both public providers reexport the storage workers.
    **dict.fromkeys(("owned_map_storage.vive", "owned_map_core.vive", "owned_hash_map.vive"), {
        "map_remove_ref": "map_remove",
        "map_take_entry": "map_remove_entry",
        "map_insert": "map_insert_if_absent",
        "map_get_or_insert": "map_copy_or_insert",
        "map_capacity_ref": "map_capacity",
    }),
    "owned_hash_set.vive": {
        "set_take_ref": "set_take",
        "set_erase_ref": "set_erase",
        "set_insert": "set_insert_if_absent",
        "set_capacity_ref": "set_capacity",
    },
    "hash_policy.vive": {"policy_set_insert": "policy_set_insert_if_absent"},
    "map.vive": {
        "insert": "insert_if_absent",
        "get": "copy",
        "get_bytes": "copy_bytes",
        "borrow_get": "get",
        "borrow_bytes": "get_bytes",
        "borrow_text": "get_text",
        "take_key": "remove",
        "take_bytes": "remove_bytes",
        "next": "scan_next",
    },
}


def renamed(src, origin, name):
    """Look up an export in its defining SDK file before applying local aliases."""
    path = Path(origin)
    sdk = src.draft / "core/std"
    if path.parent != sdk:
        return name
    return _NAMES.get(path.name, {}).get(name, name)


def local_name(src, name):
    """Keep a local alias where a draft export or unresolved use needs it."""
    return src.collection_locals.get(name, name)


_LABELS = {
    "len": {"count": "size"}, "next": {"cursor": "next"},
    "iter": {"cursor": "iter"}, "iter_next": {"cursor": "iter"},
    "iter_len": {"cursor": "iter", "count": "n"},
    **{name: {"held": "drain"} for name in ("drain", "drain_next", "drain_close", "drain_finish_empty")},
}


def _arguments(ts, i, separators=()):
    """Locate written operands, leaving each nested expression intact."""
    if i == len(ts):
        return
    parens = ts[i].text == "("
    start = i + parens
    depth = 0
    for j in range(start, len(ts)):
        t = ts[j]
        if not depth:
            if (t.text == ")" if parens else t.line != ts[i].line or t.text in ("?", "else", "->", ";")):
                if j > start:
                    yield ts[start:j]
                return
            if t.text == ",":
                yield ts[start:j]
                start = j + 1
            elif j > start and (t.start in separators if parens else t.start > ts[j - 1].end):
                yield ts[start:j]
                start = j
        depth += (t.text in ("(", "[")) - (t.text in (")", "]"))
    if start < len(ts):
        yield ts[start:]


def _borrowed_workers(src, sdk, origins):
    # A caller instantiates the family under its own name. The checked
    # declaration still points into the SDK, unlike the binding origin.
    families = {sdk / "sha_stream.vive", sdk / "sha2_rounds.vive", sdk / "native/flushed_f32.vive"}
    for old in src.signatures:
        path = Path(old["declaration"]["file"])
        if path not in families or old["kind"] != "logical" or not old["public"]:
            continue
        params = [dict(p, mode="read") if p["type"] == "mutbytes" and p["mode"] == "edit" else p
                  for p in old["parameters"]]
        if params != old["parameters"]:
            name = old["name"]
            origins.setdefault(name, path.relative_to(sdk).as_posix())
            src.shared_roles[name] = dict(old, parameters=params)


def _ordered(src, sdk, origins):
    """Recover a standard family's caller-supplied role from its checked worker."""
    families = {"StableRadixRows": sdk / "radix_rows.vive", "OrderedBound": sdk / "ordered_bound.vive"}
    workers = {s["name"]: s for s in src.signatures if s["scope"] == "local"
               and Path(s["declaration"]["file"]) in families.values()}
    if not workers:
        return {}
    # A static list can generate several worker names at one written operand.
    sites = defaultdict(set)
    for (file, line, _), (_, (owner, row, col)) in src.arguments.items():
        if owner == src.path and file in src.origins:
            provider, _, _, _, values = src.origins[file][line - 1]
            name = values.get("name", values.get("operation"))
            if name in workers and workers[name]["declaration"]["file"] == provider:
                sites[row, col].add(name)
    renamed = {}
    ts = src.tokens
    for i, t in enumerate(ts):
        if t.text not in families or not i or ts[i - 1].line != t.line:
            continue
        if ts[i - 1].text != "instantiate" and [part.text for part in ts[i - 2:i]] != ["defaults", ".."]:
            continue
        args = list(_arguments(ts, i + 1))
        head = args[0][0]
        names = sites[head.line, head.column] or {"".join(part.text for part in args[0])}
        slots = {n: workers[n]["parameters"][0] for n in names if n in workers
                 and Path(workers[n]["declaration"]["file"]) == families[t.text]}
        if not slots:
            continue
        types = {slot["type"] for slot in slots.values()}
        if len(types) != 1:
            src.review(t.start, f"pass the data type to {t.text} for each generated worker")
            continue
        ty, = types
        origins.update(dict.fromkeys(slots, families[t.text].name))
        if t.text == "StableRadixRows":
            if not ty.startswith("mutview<"):
                src.review(t.start, f"specify the row type of {ty}")
                continue
            src.replace(args[1][0].start, args[1][-1].end, ty[len("mutview<"):-1])
            renamed.update((n, slot["name"]) for n, slot in slots.items() if slot["name"] != "rows")
        elif ty not in ("slice<T>", "T[]"):
            if ty.startswith("ref<"):
                ty = "&" + ty[4:-1]
            end = args[3][-1].end
            src.replace(end, end, (", " if ts[i + 1].text == "(" else " ") + ty)
    return renamed


def _init(src, t, args):
    if len(args) == 1:
        return  # The logical input is still the reserve.
    if len(args) == 2 and len(args[1]) == 1 and args[1][0].text.isidentifier():
        first, last = args[0][0], args[0][-1]
        dest = args[1][0]
        src.replace(first.start, dest.end, lambda render:
                    render(dest.start, dest.end) + render(last.end, dest.start) + render(first.start, last.end))
    else:
        src.review(t.start, "put the vacant map before the reserve in the explicit init frame")


def _slice_copy(src, name, args, physical, sep):
    one = name != "slice_repeat_word"
    named = any(len(a) > 1 and a[1].text == ":" for a in args)
    for pos, arg in enumerate(args):
        if not arg or arg[0].text != "..":
            continue
        if named or len(arg) != 1:
            src.review(arg[0].start, "pass the slice and copy count explicitly")
            args[pos] = []
            return
        # Expand the original roles before adding a count to the frame.
        roles = ["src" if name == "vector_from_slice" else "data"]
        if not one:
            roles.append("copies")
        if physical:
            roles.append("1" + sep + "vec" if one else "vec")
        count = len(roles) + 1 - len(args)
        src.replace(arg[0].start, arg[0].end, sep.join(roles[pos:pos + count]))
        args[pos] = []
    if one and physical and len(args) == 2 and args[1]:
        dest = args[1][0].start
        src.replace(dest, dest, ("copies:1" if named else "1") + sep)


def tree_results(files, manifests):
    """Give stored tree results a single nominal issuer and private constructors."""
    generated = {}

    def issue(src):
        if not generated:
            path = packages.adapter_path(files, manifests, src, src.path.parent, "btree_set_result")
            carrier = generated[path] = Source(path, "")
            if manifests:
                carrier.manifest, carrier.adapter = src.manifest, True
            carrier.replace(0, 0, "pub sealed variant BTreeSetReplace<K> = Inserted | Displaced key:K | Refused key:K derive copy forget\n")
        carrier, = generated.values()
        if src.stored_replacement:
            carrier.replace(0, 0, "import std.btree_set (BTreeSet, btree_set_replace)\n\n", order=-1)
            carrier.replace(0, 0, """
pub fn btree_set_store<K>(edit set:BTreeSet<K>, take key:K) -> result:BTreeSetReplace<K> ! key
  match try btree_set_replace<K>(edit set, move key)
    ok(displaced) =>
      match displaced
        None => return Inserted()
        Some(old) => return Displaced(move old)
    err(offered) => return Refused(move offered)
""", order=1)
        if not manifests:
            return {"path": str(carrier.path)}
        module = packages.adapter_module(manifests, src, carrier)
        return {"path": module, "module": module}

    for source in files.values():
        source.tree_result = issue
    return generated


def tree_import(src, selected, types, public, exports):
    """Redirect just the retired standard type and workers that store it."""
    name = "BTreeSetReplace"
    row = None
    if src.stored_replacement:
        row = src.tree_result(src)
        selected[row["path"]].add("btree_set_store as " + src.stored_replacement)
    for path in ("std.btree_set", str(src.draft / "core/std/btree_set.vive")):
        names = {n for n in selected.get(path, ()) if n.partition(" as ")[0] == name}
        heads = {n for n, (_, head) in types.get(path, {}).items() if head.startswith(name + "<")}
        exposed = name in public.get(path, ()) or name in exports.get(path, ())
        if not (names or heads or exposed):
            continue
        row = row or src.tree_result(src)
        unit = row["path"]
        selected[unit].update(names)
        selected[path].difference_update(names)
        for n in heads:
            types[unit][n] = types[path].pop(n)
        if exposed:
            public[unit].add(name)
            public[path].discard(name)
            if path in exports:
                exports[path].discard(name)
        if "module" in row:
            if name not in heads:
                src.dependency_names[name] = unit + "." + name
            if exposed:
                src.native_exports[src.module_prefix + name] = unit + "." + name
    return row


def _hash_replacement(src, t, i):
    """Fuse a physical replacement and the sole reader of its returned key."""
    ts = src.tokens
    call = next(j for j, x in enumerate(ts) if x.line == t.line)
    if [x.text for x in ts[call:call + 2]] != ["call", "set_replace"]:
        return False
    match [x.text for x in ts[i:i + 6] if x.line == t.line]:
        case [_, key, slot, "->", inserted, outcome]:
            pass
        case _:
            return False
    provider = dict(src.bindings["origins"]).get("set_replace_result")
    if provider != str(src.draft / "core/std/owned_hash_set.vive"):
        return False
    start = next((j for j in reversed(range(call)) if ts[j].text in ("proc", "end")), call)
    end = next((j for j in range(i, len(ts)) if ts[j].text == "end"), len(ts))
    uses = [j for j in range(start, end) if ts[j].text == slot]
    if ts[start].text != "proc" or len(uses) != 3 or uses[1] != i + 2:
        return False
    decl, _, read = uses
    row = next(x for x in ts[start:decl + 1] if x.line == ts[decl].line)
    if row.text != "locals" or [x.text for x in ts[decl + 1:decl + 4]] != [":", "HashSetReturned", "<"]:
        return False
    head = next(j for j in range(i, read + 1) if ts[j].line == ts[read].line)
    if [x.text for x in ts[head - 2:head + 2]] != [outcome, ":", "call", "set_replace_result"]:
        return False
    tail = [x for x in ts[read + 1:read + 5] if x.line == ts[read].line]
    match [x.text for x in tail]:
        case [old, "->", displaced, refused]:
            denied = outcome
            body = (f"move {key} {old}\n  " if old != key else "") + f"jump {refused}"
        case [old, "else", denied]:
            displaced = outcome
            body = ""
            if old != key:
                displaced = fresh({x.text for x in ts[start:end]}, outcome + "_displaced")
                body = f"move {key} {old}\n  jump {denied}\n{displaced}:"
                denied = outcome
        case _:
            return False
    src.replace(ts[call].start, ts[call].start, "match ")
    src.replace(ts[i + 2].start, ts[i + 5].end,
                f"else {denied} with None -> {inserted} | Some {old} -> {displaced}")
    src.replace(ts[head].start if body else src.offset(ts[head].line), tail[-1].end, body)
    last = after_type_args(ts, decl + 3)
    only = ts[decl - 1].text == "locals" and ts[last].line != ts[decl].line
    src.replace(ts[decl - 1].start if only else ts[decl - 1].end, ts[last - 1].end, "")
    src.bindings["used"] = [n for n in src.bindings["used"] if n not in ("HashSetReturned", "set_replace_result")]
    return True


def _replace_set(src, name, t, i):
    if name == "set_replace" and _hash_replacement(src, t, i):
        return
    if name == "btree_set_replace":
        row = []
        while i < len(src.tokens) and src.tokens[i].line == t.line:
            row.append(src.tokens[i])
            i += 1
        match [x.text for x in row]:
            case [_, key, "else", refused, "with", "Inserted", "->", _, "|",
                  "Displaced", _, "->", _, "|", "Refused", returned, "->", label] if (key, refused) == (returned, label):
                src.replace(row[5].start, row[5].end, "None")
                src.replace(row[9].start, row[9].end, "Some")
                src.replace(row[12].end, row[-1].end, "")
                return
        if "BTreeSetReplace" in src.bindings["used"]:
            if not src.stored_replacement:
                src.stored_replacement = fresh({t.text for t in src.tokens}, "store_replacement")
            src.replace(t.start, t.end, src.stored_replacement)
            return
    src.review(t.start, "match None on insertion and Some(old) on replacement. "
               "Handle refusal on the error exit, which keeps the offered key")


def _shared(src, module, name, inputs, i):
    # A former edit of an owner may now borrow that owner. An edit of
    # an existing reference already supplied the required loan.
    if module == "ordered_bound.vive":
        return ""  # The generated worker reads both data and key.
    selected = _NAMES.get(module, {}).get(name, name)
    if selected in src.shared_roles:
        after = src.shared_roles[selected]["parameters"]
    else:
        signatures = src.standard(Path("core/std") / module)["signatures"]
        after = next((s["parameters"] for s in signatures
                      if s["name"] == selected and s["kind"] in ("logical", "foreign")), ())
    if i < len(after) and after[i]["mode"] in ("read", "val"):
        loan = after[i]["type"].startswith("&") and not inputs[i]["type"].startswith(("ref<", "&"))
        return "&" if loan else ""


def _discard_count(src, site, i, args, physical):
    ts = src.tokens
    if physical:
        # Empty parentheses already expand to the draft's leading frame.
        end = args[-1][-1].end if args else ts[i + 1].start
        src.replace(end, end, ", count: _" if ts[i].text == "(" else " _")
    elif site and ts[site - 1].text == "return":
        # A bare statement discards the new result. Keep an early return.
        ret = ts[site - 1]
        prefix = src.text[src.offset(ret.line):ret.start]
        indent = prefix[:len(prefix) - len(prefix.lstrip())]
        inline = prefix != indent
        newline = "\n" + indent + ("  " if inline else "")
        src.replace(ts[site - 2].end if inline else ret.start, ts[site].start, newline if inline else "")
        tail = iter(ts[i:])
        close = next(t for t in tail if t.start >= args[-1][-1].end and t.text == ")")
        mark = next(tail, close)
        src.replace(close.end, mark.end if mark.text == "?" else close.end, "?" + newline + "return")


def _call(src, i, name, module, qualified, physical, inputs):
    ts = src.tokens
    t = ts[i]
    start = i - 2 if qualified else i
    site = ts[start]
    i += 1
    generic = i < len(ts) and ts[i].text == "<" and (
        ts[i].start == t.end or (ts[i].start, True) in src.trace("applications"))
    if generic:
        i = after_type_args(ts, i)
    if not physical and (i == len(ts) or ts[i].text != "("):
        return False
    selected = _NAMES.get(module, {}).get(name, name)
    if qualified and name != selected:
        src.replace(t.start, t.end, selected)
    if generic and name == "btree_get_word":
        close = ts[i - 1].end - 1
        src.replace(close, close, ",word")
    if name in ("set_replace", "btree_set_replace"):
        _replace_set(src, name, t, i)
    labels = _LABELS.get(name, {}) if module == "map.vive" else {}
    if name in ("map_contains", "map_remove", "map_take_entry"):
        labels = {"key": "query", "out": "value"}
    if selected == "vector_from_slice" and name != selected:
        labels = {"data": "src"}
    length = physical and name in ("list_len_ref", "deque_len_ref")
    if length:
        labels = {"len": "count" if name == "list_len_ref" else "size"}
    if inputs or labels or module == "map.vive" and name == "init":
        positions = {p["name"]: i for i, p in enumerate(inputs)}
        args = list(_arguments(ts, i, src.separators))
        if selected == "byte_copy" and name != selected:
            _discard_count(src, start, i, args, physical)
        if selected == "vector_from_slice":
            _slice_copy(src, name, args, physical, ", " if ts[i].text == "(" else " ")
        if name == "vector_order_at":
            if (not physical and len(args) == 4 and args[-1][-1].text.isidentifier()
                    and [p.text for p in args[-1][:-1]] in (["edit"], ["order", ":", "edit"])):
                dest = args.pop()[-1]
                src.replace(site.start, site.start, dest.text + " = ")
                src.replace(args[-1][-1].end, dest.end, "")
            else:
                src.review(site.start, "assign vector_compare_at(&vec, a, b)? to order on success")
        if module == "map.vive" and name == "init":
            _init(src, t, args)
        if length and args and [t.text for t in args[-1]] == [".."]:
            # The frame has one view and one vacant output. Keep the old destination.
            gap, = args[-1]
            sep = ", " if ts[i].text == "(" else " "
            src.replace(gap.start, gap.end, (".." + sep if len(args) == 1 else "") + "len")
        previous = None
        for position, arg in enumerate(args):
            j = position
            if len(arg) > 1 and arg[1].text == ":":
                label = arg[0].text
                j = positions.get(label, len(inputs))
                if label in labels:
                    src.replace(arg[0].start, arg[0].end, labels[label])
                arg = arg[2:]
            if arg and arg[0].text == ".." and labels and not length:
                src.review(arg[0].start, "name the collection and result places explicitly")
            if j >= len(inputs) or not arg:
                continue
            if module == "slice_clone_by.vive" and name == "clone_resident_from" and j == 0 and not physical:
                if len(arg) == 1 and arg[0].text.isidentifier():
                    src.replace(arg[0].start, arg[0].start, "edit ")
                elif arg[0].text not in ("edit", ".."):
                    src.review(arg[0].start, "bind the clone policy to a local and pass it with edit")
                continue
            inherited = src.separators.get(arg[0].start) == "edit"
            if not inherited and not (len(arg) > 1 and arg[0].text == "edit"):
                continue
            marker = _shared(src, module, name, inputs, j)
            if inherited:
                # Keep each run with the same role together. A new loan
                # needs its own & even if the previous input was a loan.
                if marker != previous or marker == "&":
                    end = args[position - 1][-1].end
                    src.replace(end, end, ",")
                    if marker != "":
                        src.replace(arg[0].start, arg[0].start, marker or "edit ")
            elif marker is not None:
                src.replace(arg[0].start, arg[1].start, marker)
            previous = marker
    return True


def rewrite(src, bindings):
    src.collection_locals = {}
    src.stored_replacement = None
    sdk = src.draft / "core/std"
    origins = {n: p.relative_to(sdk).as_posix() for n, path in src.bindings["origins"]
               if (p := Path(path)).is_relative_to(sdk)}
    _borrowed_workers(src, sdk, origins)
    methods, providers = interfaces.borrowed(src, sdk)
    origins.update(methods)
    origins.update((n, methods[member]) for n, member in providers.items())
    sorters = _ordered(src, sdk, origins)
    if not origins:
        return
    # A mixed package reports linked symbols instead of file imports.
    symbols = src.request({"operation": "migration"}).get("symbols", {}) if src.braced else {}
    written = {}
    calls = defaultdict(set)
    for proc in src.procedures:
        for op in proc["body"]:
            for target in op["targets"]:
                target = src.bindings["workers"].get(target, target)
                if module := origins.get(target):
                    file, _, line = op["location"].rpartition(":")
                    if src.locate(file) == str(src.path):
                        if target in symbols:
                            spelling = symbols[target]
                            written[spelling] = module
                            name = spelling.rsplit(".", 1)[-1]
                        else:
                            name = target.removeprefix("module_10_std_2e_map_") if module == "map.vive" else target
                        calls[int(line)].add((module, name))
    # Generated member names may have no writable site in the original text.
    # In particular, a surviving "get" would change a copy into a live loan.
    pending = {(line, name) for line, entries in calls.items() for module, name in entries
               if module == "map.vive" and name in _NAMES[module] or name in ("set_replace", "btree_set_replace")}
    aliases = {r["alias"]: p.relative_to(sdk).as_posix() for r in src.imports
               if r["alias"] and (p := Path(r["path"])).is_relative_to(sdk)}
    selected = {n: target for kind, n, target in src.bindings["selected"] if kind == "calls"}
    selected.update((n, target) for n, (kind, target) in bindings.items() if kind == "calls")
    ts = src.tokens
    inferred = {pos for pos, form in src.trace("calls") if form == "invoke"}
    receivers = {pos for pos, _ in src.trace("methods")}
    inputs = {s["name"]: s["parameters"] for s in src.signatures if s["kind"] in ("logical", "foreign")}
    plain = defaultdict(list)
    for i, t in enumerate(ts):
        qualified = i >= 2 and ts[i - 1].text == "."
        name = t.text if qualified else selected.get(t.text, t.text)
        if qualified:
            qualifier = ts[i - 2].text
            module = written.get(qualifier + "." + name, aliases.get(qualifier))
            if (member := qualifier + "_" + name) in methods:
                module, name = methods[member], member
        else:
            module = origins.get(name)
        if (module, name) not in calls.get(t.line, ()):
            continue
        if name in sorters:
            args = list(_arguments(ts, i + 1))
            named = next((a[0] for a in args if len(a) > 1 and a[1].text == ":"), None)
            if named:
                src.replace(named.start, named.end, "rows")
            elif args and args[0][0].text == "..":
                arg = args[0]
                source = "".join(token.text for token in arg[1:])
                place = (source + "." if source else "") + sorters[name]
                src.replace(arg[0].start, arg[-1].end, "edit " + place)
            continue
        start = i - 2 if qualified else i
        site = ts[start].start
        if site in receivers:
            continue
        physical = site in inferred or (start > 0 and ts[start - 1].text in ("invoke", "call", "try"))
        spelling = qualifier + "." + name if qualified else t.text
        member = name if qualified else providers.get(name, name)
        if _call(src, i, member, module, qualified, physical, inputs.get(spelling, inputs.get(name, ()))):
            pending.discard((t.line, name))
            if not qualified and name == t.text and module in _NAMES:
                plain[name].append(t)
    if plain and src.imports and not receivers and not any(r["kind"] == "publish" for r in src.imports):
        # A module path can contain the new worker's name.
        imports = {r["line"] for r in src.imports if r["kind"] == "plain" and not r["alias"]}
        counts = Counter(t.text for t in ts if t.line not in imports)
        for name, sites in plain.items():
            names = _NAMES[origins[name]]
            new = names.get(name)
            if new is None:
                continue
            provider = "owned_vector.vive" if new == "vector_from_slice" else origins[name]
            same = new not in names and origins.get(new) == provider and len(plain.get(new, ())) == counts[new]
            if len(sites) == counts[name] and (new not in counts or same):
                src.collection_locals[name] = new
                for t in sites:
                    src.replace(t.start, t.end, new)
    for line, name in sorted(pending):
        src.review(src.offset(line), "write the selected collection operation explicitly for " + name)
