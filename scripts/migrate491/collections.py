"""Preserve the selected collection operation and its operands."""
from collections import Counter, defaultdict
from pathlib import Path


_NAMES = {
    "linked_list.vive": {"list_len_ref": "list_len"},
    **dict.fromkeys(("deque_storage.vive", "owned_deque.vive"), {"deque_len_ref": "deque_len"}),
    **dict.fromkeys(("deque_iter_mut.vive", "deque_mut_slices.vive", "deque_search.vive"), {}),
    **dict.fromkeys(("slice.vive", "slice_compare.vive", "slice_match.vive", "slice_order_by.vive",
                     "slice_search.vive", "slice_search_by.vive", "vector_search.vive"), {}),
    "btree.vive": {
        "btree_read_len": "btree_len",
        "btree_get_word": "btree_copy",
        "btree_take": "btree_remove_entry",
    },
    "btree_set.vive": {"btree_set_read_len": "btree_set_len"},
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


# Replacements for written edits, in receiver and query order. An explicit
# invoke without modes already borrows an owner to fill a reference role.
_EDITS = {
    **dict.fromkeys(("slice_first", "slice_last", "slice_get", "slice_sub", "slice_is_empty",
                     "slice_split_first", "slice_split_last", "slice_split_at", "slice_is_sorted",
                     "slice_binary_search_by", "slice_search_probe", "slice_partition_answer",
                     "deque_partition_answer", "vector_as_slice", "vector_slice"), ("",)),
    **dict.fromkeys(("slice_equal_words", "slice_contains", "slice_starts_with", "slice_ends_with",
                     "slice_strip_prefix", "slice_strip_suffix", "slice_is_sorted_by",
                     "slice_lower_bound", "slice_upper_bound", "slice_binary_search"), ("", "")),
    **dict.fromkeys(("vector_lower_bound", "vector_upper_bound", "vector_binary_search"), ("", None, None, "")),
    "slice_search_key_answer": ("", None, "", ""),
    **{f"{seq}_{op}": ("",) for seq in ("list", "deque")
       for op in ("front", "back", "iter", "iter_next", "iter_next_back")},
    **dict.fromkeys(("deque_get", "deque_range", "deque_runs", "deque_binary_search_by", "deque_search_probe",
                     "deque_filter_probe", "deque_iter_mut_len", "deque_mut_slices_lengths", "list_cursor_current"), ("",)),
    **dict.fromkeys(("deque_contains", "deque_lower_bound", "deque_upper_bound", "deque_binary_search"), ("", "")),
    **dict.fromkeys(("deque_iter_len", "deque_run_len", "list_iter_len"), (None, "")),
    **dict.fromkeys(("deque_binary_search_by_key", "deque_binary_search_by_key_with_settlement"), ("", None, "")),
    "deque_run_get": ("", "", ""),
    "list_contains": ("&", "&"),
    **dict.fromkeys(("map_into_len", "set_into_len"), ("",)),
    **dict.fromkeys(("iter_len", "map_projection_len", "map_projection_clone", "map_iter_len", "set_iter_len"),
                    ("", "")),
    **dict.fromkeys(("btree_iter_len", "btree_set_iter_len"), ("",)),
    **dict.fromkeys(("map_contains", "set_contains", "btree_contains", "btree_set_contains",
                     "btree_get_word"), ("&", "&")),
    **dict.fromkeys(("map_remove", "map_take_entry", "set_take", "set_erase", "btree_take",
                     "btree_set_take"), (None, "&")),
    **dict.fromkeys(("map_get", "map_get_key_value", "map_copy", "map_get_bytes", "map_get_key_value_bytes",
                     "set_get", "set_get_bytes", "btree_get", "btree_get_key_value", "btree_copy",
                     "btree_set_get"), ("", "")),
    **dict.fromkeys(("map_remove_ref", "map_remove_entry", "map_remove_bytes", "map_remove_entry_bytes",
                     "set_take_ref", "set_erase_ref", "set_take_bytes", "set_erase_bytes",
                     "btree_remove", "btree_remove_entry"), (None, "")),
    **{f"{prefix}_{op}": ("",) for prefix in ("map", "set", "btree", "btree_set")
       for op in ("iter", "iter_next", "iter_next_back", "keys", "keys_next",
                  "values", "values_next", "scan_next", "bound", "range", "range_next", "range_next_back")},
}
_LABELS = {
    "len": {"count": "size"}, "next": {"cursor": "next"},
    "iter": {"cursor": "iter"}, "iter_next": {"cursor": "iter"},
    "iter_len": {"cursor": "iter", "count": "n"},
    **{name: {"held": "drain"} for name in ("drain", "drain_next", "drain_close", "drain_finish_empty")},
}


def _arguments(ts, i):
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
            elif not parens and j > start and t.start > ts[j - 1].end:
                yield ts[start:j]
                start = j
        depth += (t.text in ("(", "[")) - (t.text in (")", "]"))
    if start < len(ts):
        yield ts[start:]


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


def _replace_set(src, name, t, i):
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
    src.review(t.start, "match None on insertion and Some(old) on replacement. "
               "Handle refusal on the error exit, which keeps the offered key")


def _call(src, i, name, module, qualified, physical, positions):
    ts = src.tokens
    t = ts[i]
    i += 1
    generic = i < len(ts) and ts[i].text == "<" and ts[i].start == t.end
    if generic:
        depth = 1
        i += 1
        while i < len(ts) and depth:
            depth += ts[i].text.count("<") - ts[i].text.count(">")
            i += 1
    if not physical and (i == len(ts) or ts[i].text != "("):
        return False
    if qualified and (new := _NAMES[module].get(name)):
        src.replace(t.start, t.end, new)
    if generic and name == "btree_get_word":
        close = ts[i - 1].end - 1
        src.replace(close, close, ",word")
    if name in ("set_replace", "btree_set_replace"):
        _replace_set(src, name, t, i)
    labels = _LABELS.get(name, {}) if module == "map.vive" else {}
    if name in ("map_contains", "map_remove", "map_take_entry"):
        labels = {"key": "query", "out": "value"}
    length = physical and name in ("list_len_ref", "deque_len_ref")
    if length:
        labels = {"len": "count" if name == "list_len_ref" else "size"}
    edits = _EDITS.get(name, ())
    if edits or labels or module == "map.vive" and name == "init":
        args = list(_arguments(ts, i))
        if module == "map.vive" and name == "init":
            _init(src, t, args)
        if length and args and [t.text for t in args[-1]] == [".."]:
            # The frame has one view and one vacant output. Keep the old destination.
            gap, = args[-1]
            sep = ", " if ts[i].text == "(" else " "
            src.replace(gap.start, gap.end, (".." + sep if len(args) == 1 else "") + "len")
        for j, arg in enumerate(args):
            if len(arg) > 1 and arg[1].text == ":":
                label = arg[0].text
                j = positions.get(label, len(edits))
                if label in labels:
                    src.replace(arg[0].start, arg[0].end, labels[label])
                arg = arg[2:]
            if arg and arg[0].text == ".." and labels and not length:
                src.review(arg[0].start, "name the collection and result places explicitly")
            if j < len(edits) and edits[j] is not None and len(arg) > 1 and arg[0].text == "edit":
                src.replace(arg[0].start, arg[1].start, edits[j])
    return True


def rewrite(src):
    src.collection_locals = {}
    sdk = src.draft / "core/std"
    origins = {n: p.name for n, path in src.bindings["origins"]
               if (p := Path(path)).parent == sdk and p.name in _NAMES}
    if not origins:
        return
    # A mixed package reports linked symbols instead of file imports.
    symbols = src.request({"operation": "migration"}).get("symbols", {}) if src.braced else {}
    written = {}
    calls = defaultdict(set)
    for proc in src.procedures:
        for op in proc["body"]:
            for target in op["targets"]:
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
    aliases = {r["alias"]: Path(r["path"]).name for r in src.imports
               if r["alias"] and Path(r["path"]).parent == sdk}
    selected = {n: target for kind, n, target in src.bindings["selected"] if kind == "calls"}
    ts = src.tokens
    inferred = {pos for pos, form in src.trace("calls") if form == "invoke"}
    receivers = {pos for pos, _ in src.trace("methods")}
    positions = {s["name"]: {p["name"]: i for i, p in enumerate(s["parameters"])}
                 for s in src.signatures if s["kind"] == "logical"}
    plain = defaultdict(list)
    for i, t in enumerate(ts):
        qualified = i >= 2 and ts[i - 1].text == "."
        name = t.text if qualified else selected.get(t.text, t.text)
        if qualified:
            qualifier = ts[i - 2].text
            module = written.get(qualifier + "." + name, aliases.get(qualifier))
        else:
            module = origins.get(name)
        if (module, name) not in calls.get(t.line, ()):
            continue
        start = i - 2 if qualified else i
        site = ts[start].start
        if site in receivers:
            continue
        physical = site in inferred or (start > 0 and ts[start - 1].text in ("invoke", "call", "try"))
        spelling = qualifier + "." + name if qualified else t.text
        if _call(src, i, name, module, qualified, physical, positions.get(spelling, positions.get(name, {}))):
            pending.discard((t.line, name))
            if not qualified and name == t.text and name in _NAMES[module]:
                plain[name].append(t)
    if plain and src.imports and not receivers and not any(r["kind"] == "publish" for r in src.imports):
        counts = Counter(t.text for t in ts)
        for name, sites in plain.items():
            new = _NAMES[origins[name]][name]
            if len(sites) == counts[name] and new not in counts:
                src.collection_locals[name] = new
                for t in sites:
                    src.replace(t.start, t.end, new)
    for line, name in sorted(pending):
        src.review(src.offset(line), "write the selected collection operation explicitly for " + name)
