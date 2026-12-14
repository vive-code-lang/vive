"""Move draft package units and standard imports to a single source library."""
import json
from pathlib import Path
import re
import tomllib

from .edits import Source, fresh
from .products import declarations, name_end


def _files(value):
    if isinstance(value, str):
        return [n if Path(n).suffix else n + ".vive" for n in value.split()]
    return value


def _key(name):
    return rf"""({name}|'{name}'|"{name}")"""


def _field(section, key, value):
    """Find the original key and string or array, including multiline values."""
    match = re.search(rf"(?m)^[ \t]*{_key(key)}[ \t]*=[ \t]*", section)
    if not match:
        raise ValueError(f"cannot locate {key} in this TOML table")
    start = match.end()
    delimiter = "]" if isinstance(value, list) else section[start]
    if isinstance(value, str) and section.startswith(delimiter * 3, start):
        delimiter *= 3
    first = start + len(delimiter)
    for end in re.finditer(re.escape(delimiter), section[first:]):
        stop = first + end.end()
        try:
            parsed = tomllib.loads("value = " + section[start:stop])
        except tomllib.TOMLDecodeError:
            continue
        if parsed.get("value") == value:
            return match.span(1), (start, stop)
    raise ValueError(f"cannot locate the complete {key} value")


def _combine(section, table, keys, sources=None):
    names = [k for k in keys if k in table]
    if not names or names == ["sources"] and sources is None:
        return
    fields = [_field(section, n, table[n]) for n in names]
    values = [table.pop(n) for n in names]
    key, value = fields[0]
    if names[0] != "sources":
        yield (*key, "sources")
    table["sources"] = values[0]
    if len(values) > 1 or sources is not None:
        files = sources if sources is not None else list(dict.fromkeys(f for v in values for f in _files(v)))
        if files != _files(values[0]):
            table["sources"] = files
            yield (*value, json.dumps(files, ensure_ascii=False))
        for (start, _), (_, stop) in fields[1:]:
            yield start, stop, ""


# A prefixed selector named a distinct draft value module. The physical
# selectors (for example, "vector") keep their exact identity.
VALUE_PROVIDERS = {
    "std.bytes": "byte_ranges", "std.vector": "owned_vector", "std.deque": "owned_deque",
    "std.hashmap": "map", "std.hashset": "set", "std.search": "search", "std.utf8": "utf8",
}
VALUE_EXPRESSIONS = {
    "std.order": "min, max and comparisons", "std.words": "a loop over the word span",
    "std.le": "little-endian byte fields", "std.be": "big-endian byte fields",
}


def _standard(before, additions, relocated):
    names = before.split() if isinstance(before, str) else before
    after = list(dict.fromkeys(VALUE_PROVIDERS.get(n, n.removeprefix("std.").replace("/", "."))
                               for n in names if n not in VALUE_EXPRESSIONS and n not in relocated))
    after.extend(n for n in additions if n not in after)
    if after == names:
        return before
    return " ".join(after) if isinstance(before, str) else after


def _selection(src, data, path, value):
    """Find the source span of a selector, even if another table has the same value."""
    group, name, field = path
    before = data[group][name][field]
    if before == value:
        return
    replacement = json.dumps(value, ensure_ascii=False)
    for key in re.finditer(rf"{_key(field)}[ \t]*=", src.text):
        at = key.start()
        try:
            _, (lo, hi) = _field(src.text[at:], field, before)
            lo, hi = at + lo, at + hi
            edited = tomllib.loads(src.text[:lo] + replacement + src.text[hi:])
        except ValueError:
            continue
        if edited[group][name][field] == value:
            src.replace(lo, hi, replacement)
            return
    src.review(0, f"cannot locate {group}.{name}.{field}")


def public_siblings(manifest, roots, units, files, features):
    """The draft exposed public types, frames, input groups and layouts through file imports."""
    if not files:
        return [], {}
    # Listing a named module's sibling in that module would rename the
    # sibling's draft exports. Only explicitly listed files had a prefix.
    named = [file for unit in units for key in ("core", "surface", "sources", "interface")
             for file in _files(unit.get(key, []))]

    def reachable(paths, public):
        visited = set()
        pending = [(manifest.parent / path).resolve() for path in paths]
        while pending:
            path = pending.pop()
            source = files.get(path)
            if not source or source.manifest != manifest or path in visited:
                continue
            visited.add(path)
            pending.extend(Path(row["path"]) for row in source.imports
                           if not public or row["kind"] == "publish")
        return visited

    def exposed(src):
        file = str(src.path)
        body = src.bindings
        own = set(dict(body["exports"]).get(file, ()))
        return (body["declaresLayout"]
                or any(owner == file for owner, _ in body["publishedInputs"].values())
                or any(s["public"] and s["scope"] == "local" for s in src.signatures)
                or any(name in own and (site.rpartition(":")[0] if isinstance(site, str) else site[0]) == file
                       for name, site in body["syntax"].items()))

    def exports(paths):
        return sorted(path.relative_to(manifest.parent).as_posix() for path in paths
                      if not files[path].module_prefix and exposed(files[path]))

    common = reachable(roots + named, False)
    optional = {}
    for name, sources in features.items():
        extra = exports(reachable(sources, False) - reachable(sources, True) - common)
        if extra:
            optional[name] = sources + extra
    return exports(common - reachable(roots, True)), optional


def _catalog_roots(manifest, paths, files):
    """Export an opaque type without assigning its private members the package's code name."""
    from .imports import _visible

    codes, variants = set(), {}
    for i, file in enumerate(paths):
        src = files[(manifest.parent / file).resolve()]
        names = {}
        for row, k, _ in declarations(src):
            kind = row[k].text
            if kind == "codes":
                codes.add(row[k+1].text)
            if kind == "variant" and row[0].text == "private":
                head = row[k+1:]
                names[head[0].text] = src.text[head[0].start:name_end(head)]
        if names:
            variants[i] = src, names

    for i, (src, names) in variants.items():
        shared = names.keys() & codes
        if not shared:
            continue
        occupied = {p.stem for p in src.path.parent.glob("*.vive")} | {p.stem for p in files}
        target = src.path.with_name(fresh(occupied, src.path.stem + "_exports") + ".vive")
        body = src.bindings
        exported = _visible(str(src.path), dict(body["exports"]), dict(body["reexports"])).keys()
        alias = fresh(exported | codes, "origin")
        filename = json.dumps(src.path.name, ensure_ascii=False)
        line = f"import {filename} as {alias}"
        if others := sorted(exported - shared):
            line = f"pub {line} ({', '.join(others)})"
        rows = [line, *(f"pub type {names[n]} = {alias}.{names[n]}" for n in sorted(shared))]
        src.dependency_names.update((n, src.private_prefix + n) for n in shared)
        files[target] = source = Source(target, "")
        source.replace(0, 0, "\n".join(rows) + "\n")
        paths[i] = target.relative_to(manifest.parent).as_posix()
    return paths


def manifest(src, additions=(), files=None, dependencies=(), relocated=(), *, features=()):
    """Rewrite only affected fields. Other manifest edits can use the same spans."""
    data = tomllib.loads(src.text)
    units = iter(data.get("module", []))
    adapters = [s for s in (files or {}).values() if s.adapter and s.manifest == src.path]
    std = data.get("dependencies", {}).get("std")
    header = r"""(?m)^[ \t]*(\[\[?)[ \t]*["']?([\w.-]+)["']?[ \t]*(\]\]?)[ \t]*(?:#.*)?\r?$"""
    headers = list(re.finditer(header, src.text))
    for i, h in enumerate(headers):
        name, base = h[1] + h[2] + h[3], h.end()
        section = src.text[base:headers[i + 1].start() if i + 1 < len(headers) else None]
        if name == "[package]":
            table = data["package"]
            newline = "\r\n" if src.text[base - 1] == "\r" else "\n"
            if "language" not in table:
                src.replace(base + 1, base + 1, 'language = "1"' + newline)
                data["package"]["language"] = "1"
            templates = _files(table.get("templates", []))
            default = [] if templates or data.get("module") else ["lib.vive"]
            roots = _files(table.get("sources", default)) + templates
            selected = {key: _files(data["features"][key].get("sources", [])) for key in features}
            extra, optional = public_siblings(src.path, roots, data.get("module", []), files, selected)
            for feature, sources in optional.items():
                _selection(src, data, ("features", feature, "sources"), sources)
            paths = list(dict.fromkeys(roots + extra))
            if files:
                paths = _catalog_roots(src.path, paths, files)
            if paths != roots and "sources" not in table and "templates" not in table:
                src.replace(base + 1, base + 1, "sources = " + json.dumps(paths, ensure_ascii=False) + newline)
            changes = _combine(section, table, ["sources", "templates"], paths if paths != roots else None)
        elif name == "[[module]]":
            table = next(units, None)
            if table is None:
                src.review(base, "cannot identify this module table")
                return
            changes = _combine(section, table, ["core", "surface"])
        else:
            continue
        try:
            for start, stop, replacement in changes:
                src.replace(base + start, base + stop, replacement)
        except ValueError as e:
            src.review(base, str(e))
            return
    nl = "\r\n" if "\r\n" in src.text else "\n"
    for adapter in adapters:
        file = adapter.path
        rows = ["", "[[module]]", f'name = "{file.stem}"', f'sources = ["{file.name}"]', ""]
        src.replace(len(src.text), len(src.text), nl.join(rows))
    if isinstance(std, dict) and "modules" in std:
        modules = _standard(std["modules"], additions, relocated)
        _selection(src, data, ("dependencies", "std", "modules"), modules)
    edges = dict(dependencies)
    if additions:
        edges["std"] = {"modules": additions}
    _add_dependencies(src, data.get("dependencies", {}), edges, nl)
    if "language" not in data.get("package", {}):
        src.review(0, 'declare language = "1" in a [package] table')
    if "templates" in data.get("package", {}) or any(
            "core" in m or "surface" in m for m in data.get("module", [])):
        src.review(0, "use a [package] or [[module]] table for the draft source list")


def _add_dependencies(src, declared, edges, nl):
    names = sorted(edges.keys() - declared.keys())
    if not names:
        return
    rows = {}
    for name in names:
        key = name if re.fullmatch(r"[a-zA-Z0-9_-]+", name) else json.dumps(name, ensure_ascii=False)
        rows[key] = [f"{k} = {json.dumps(v, ensure_ascii=False)}" for k, v in edges[name].items()]
    # TOML inline tables cannot be extended with a later table header.
    inline = rf"(?m)^[ \t]*{_key('dependencies')}[ \t]*=[ \t]*\{{[ \t]*"
    for match in re.finditer(inline, src.text):
        at = match.end()
        fields = ", ".join(key + " = { " + ", ".join(items) + " }" for key, items in rows.items())
        insertion = fields + (", " if declared else "")
        try:
            edited = tomllib.loads(src.text[:at] + insertion + src.text[at:])
        except tomllib.TOMLDecodeError:
            continue
        if names[0] in edited.get("dependencies", {}):
            src.replace(at, at, insertion)
            return
    for key, items in rows.items():
        src.replace(len(src.text), len(src.text), nl.join(["", f"[dependencies.{key}]", *items, ""]))
