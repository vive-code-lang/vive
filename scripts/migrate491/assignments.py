"""Preserve draft procedure slots across lexical bindings and jumps."""
from collections import defaultdict


def _private_key(name, caller):
    for key, value in caller.items():
        if value.startswith("vvlocal_") and name == "#`local_" + value[8:] + "i":
            return key
    return None


def relocate(src, events):
    """Route a forwarded private slot to the fragment that supplied it."""
    owners = {}
    for key, site, slot in events:
        if key == "assignments" and slot["name"].startswith("#`local_"):
            file, (row, _) = site
            origins = src.origins[file]
            _, _, _, flags, arguments = origins[row - 1]
            name = _private_key(slot["name"], arguments)
            if not flags.get(name):
                if file not in owners:
                    symbols = {}
                    for i, (_, _, _, declared, caller) in enumerate(origins, 1):
                        for local in declared:
                            if declared[local]:
                                symbols.setdefault(caller[local], i)
                    owners[file] = symbols
                if origin := owners[file].get(arguments.get(name)):
                    site = [file, [origin, 1]]
                    slot = {**slot, "site": site, "exposed": True}
        yield key, site, slot


def _body_start(rows, header):
    opening = rows[header]
    depth = 0
    for line, tokens in rows.items():
        if line < header:
            continue
        if line > header and not depth and tokens[0].text != "codes":
            return tokens[0] if tokens[0].column > opening[0].column else None
        for token in tokens:
            depth += (token.text == "(") - (token.text == ")")


def _assignments(src, rows):
    for offset, slot in src.trace("assignments"):
        file, (row, col) = slot["site"]
        file = src.locate(file)
        path, line, _ = src.authored(file, row, col)
        origins = src.origins.get(file)
        caller = origins[row - 1][4] if origins else {}
        name = slot["name"]
        if name.startswith("#`local_"):
            name = _private_key(name, caller)
            if name is None:
                src.review(offset, "declare the local in its defining fragment")
                continue
            # Private storage cannot escape the defining fragment.
            header = next((n for n in reversed(rows) if n < line and
                           "fragment" in [t.text for t in rows[n][:2]]), None)
            if header is None:
                src.review(offset, f"locate the fragment declaring {name}")
                continue
            if slot.get("exposed"):
                line = header
        else:
            header = src.position(offset)[0]
            if path != src.path or line <= header or not src.braced and any(
                    header < n <= line and rows[n][0].column <= rows[header][0].column for n in rows):
                # A fragment wrote a supplied argument. Allocate it in the caller.
                line = header
        if slot["earlier"]:
            line = header
        yield header, line, name, slot["type"], slot["shared"]


def _group_types(src, tokens, types, end, pad):
    names = []
    for t in tokens:
        # A name can contain a fragment substitution or end in a vacant marker.
        if names and (names[-1].end == t.start or t.text == "?"):
            n = names[-1]
            names[-1] = n._replace(text=n.text + t.text.rstrip("?"), end=t.end)
        else:
            names.append(t)
    first = names[0]
    split = len(set(types)) > 1 or first.text == "view" and len(names) > 1
    if not split:
        if types:
            src.replace(names[-1].end, names[-1].end, ":" + types[0])
        return
    # A draft group could copy a narrow result into a wider sibling.
    # "view x := ..." would instead be read as a host capture.
    if types and len(names) != len(types) or pad.strip():
        src.review(first.start, "split the grouped initializer into separate binds")
        return
    annotations = [":" + ty for ty in types] if types else [""] * len(names)
    src.replace(first.end, names[-1].end, annotations[0])
    siblings = zip(names[1:], annotations[1:])
    copies = "".join(f"\n{pad}{t.text}{ty} := {first.text}" for t, ty in siblings)
    src.replace(end, end, copies)


def initializers(src, statements):
    indices = {t.start: i for i, t in enumerate(src.tokens)}
    # A jump can reach a read above the draft declaration. The slot
    # moves to the header, but its initializer must stay on its path.
    late = set()
    for _, slot in src.trace("assignments"):
        if slot["lexical"]:
            file, (line, col) = slot["site"]
            path, line, col = src.authored(file, line, col)
            if path == src.path:
                late.add(src.offset(line, col))
    for pos, _ in src.trace("vacancy"):
        mark = indices.get(pos)
        if mark and src.tokens[mark-1].start in late:
            continue
        if src.text[pos:pos+1] == "?":
            src.replace(pos, pos+1, "")
    for offset, groups in src.trace("initializers"):
        head = indices.get(offset)
        if head is None or src.tokens[head].text != "let":
            continue  # A fragment capture has no authored declaration.
        if len(groups) == 1 and src.tokens[head+1].start in late:
            continue
        pad = "" if src.braced else src.text[src.offset(src.position(offset)[0]):offset]
        if len(groups) > 1 and pad.strip():
            src.review(offset, "split the local initializers inside this statement")
            continue
        previous = False
        for i, ((file, (line, col)), initialized, types, last) in enumerate(groups):
            _, row, column = src.authored(file, line, col)
            start = indices[src.offset(row, column)]
            name = src.tokens[start]
            if i == 0 and initialized:
                src.replace(offset, name.start, "")
            elif i > 0 and (initialized or previous):
                split = "\n" + pad + ("" if initialized else "let ")
                src.replace(src.tokens[start-1].start, name.start, split)
            if initialized:
                eq = next(j for j in range(start, len(src.tokens)) if src.tokens[j].text == "=")
                if types or name.text == "view":
                    stop = next((j for j in range(start, eq) if src.tokens[j].text == ":"), eq)
                    _, r, c = src.authored(file, *last)
                    end = src.tokens[indices[src.offset(r, c)]].end
                    _group_types(src, src.tokens[start:stop], types, end, pad)
                src.replace(src.tokens[eq].start, src.tokens[eq].end, ":=")
            previous = initialized

    for ts in statements:
        # A draft brace block can put a label and a binding between
        # consecutive semicolons.
        if late and src.braced and len(ts) > 2 and ts[1].text == ":" and ts[0].start not in late and (
                ts[2].start in late or ts[2].text == "let"):
            ts = ts[2:]
        words = [t.text for t in ts]
        first = 1 if words[0] == "let" else 0
        if late and first < len(ts) and ts[first].start in late:
            eq = next((i for i, w in enumerate(words) if w in ("=", ":=")), len(ts))
            if first or eq < len(ts):
                after = first + (2 if words[first+1:first+2] == ["?"] else 1)
                if eq > after and words[after] != ":":
                    src.review(ts[first].start, "split the group read before its declaration")
                elif eq == len(ts):
                    src.replace(ts[0].start, ts[-1].end, "")
                else:
                    src.replace(ts[0].start, ts[eq].end, words[first] + " =")
                continue
        if words[0] not in ("let", "using"):
            continue
        if "=" not in words:
            continue
        eq = words.index("=")
        if words[0] == "let" and (words[eq+1:eq+2] == ["fn"] or words[eq+1:eq+3] == ["move", "fn"]):
            src.replace(ts[0].start, ts[1].start, "")
        elif words[0] != "using" or ":" not in words[:eq]:
            continue
        src.replace(ts[eq].start, ts[eq].end, ":=")


def rewrite(src):
    rows = defaultdict(list)
    for token in src.tokens:
        rows[token.line].append(token)
    initializers(src, rows.values())
    calls = {src.position(offset)[0] for offset, _ in src.trace("tuple_calls")}
    groups = defaultdict(set)
    locations = defaultdict(set)
    for header, line, name, ty, shared in _assignments(src, rows):
        groups[header, line].add((name, ty, shared))
        locations[header, name].add(line)

    vacant = defaultdict(dict)
    declared = {}
    for (header, line), slots in sorted(groups.items()):
        ts = rows[line]
        words = [t.text for t in ts]
        names = {name for name, _, _ in slots}
        shared = any(escapes or len(locations[header, name]) > 1 for name, _, escapes in slots)
        if line != header and not shared:
            if "=" not in words and "for" not in words:
                continue  # A primitive, read or explicit frame supplies a lexical output.
            if "=" in words:
                eq = words.index("=")
                lhs = words[:eq]
                if lhs[:1] == ["using"]:
                    lhs = lhs[3:] if lhs[1:3] == ["on", "fail"] else lhs[1:]
                rhs = words[eq+1:]
                # Tuple and spread assignments may widen a narrow value to word.
                scalar = len(lhs) == 1 and set(lhs) == names
                call = line in calls and set(lhs) - {","} == names
                if call or scalar and rhs and rhs[0] != ".." and "=" not in rhs and "=>" not in rhs:
                    src.replace(ts[eq].start, ts[eq].end, ":=")
                    continue
        start = _body_start(rows, header)
        if start is None:
            src.review(src.offset(header), "declare " + ", ".join(sorted(names)) + " in the function body")
            continue
        if line > header:
            start = next((rows[i][0] for i in reversed(rows) if start.line <= i <= line and
                          rows[i][0].column == start.column and not any(t.text == "else" for t in rows[i][:2])), start)
        for name, ty, _ in sorted(slots):
            if (header, name) not in declared:
                declared[header, name] = ty
                vacant[start][name] = ty
            elif declared[header, name] != ty:
                src.review(start.start, f"specializations disagree on the type of {name}")

    for start, slots in vacant.items():
        types = defaultdict(list)
        for name, ty in slots.items():
            types[ty].append(name)
        fields = ", ".join(f"{' '.join(names)}:{ty}" for ty, names in types.items())
        at = src.offset(start.line)
        src.replace(at, at, f"{src.text[at:start.start]}let {fields}\n")
