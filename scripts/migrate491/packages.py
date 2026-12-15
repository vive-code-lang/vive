"""Move draft package units and standard imports to a single source library."""
from collections import defaultdict
from itertools import groupby
import json
from pathlib import Path
import re
import tomllib

from .edits import Source, fresh


def _files(value):
    if isinstance(value, str):
        return [n if Path(n).suffix else n + ".vive" for n in value.split()]
    return value


def _key(name=None):
    # Double-quoted keys can spell letters with Unicode escapes.
    bare = name or r"[A-Za-z0-9_-]+"
    literal = name or r"[^'\n]*"
    return rf"""({bare}|'{literal}'|"(?:[^"\\\n]|\\.)*")"""


def _field(section, key, value):
    """Find the original key and its complete value."""
    # The prefix must end in an assignment, even if a multiline string
    # contains an example of this same key and value.
    field = rf"(?m)^[ \t]*{_key(key)}[ \t]*=[ \t]*"
    for match in re.finditer(field, section):
        start = match.end()
        try:
            before = tomllib.loads(section[:start] + "false")
        except tomllib.TOMLDecodeError:
            continue
        if before.get(key) is False:
            return match.span(1), (start, _value_end(section, start, value))
    raise ValueError(f"cannot locate {key} in this TOML table")


def _value_end(section, start, value):
    delimiter = {"[": "]", "{": "}"}.get(section[start], section[start])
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
            return stop
    raise ValueError("cannot locate the complete TOML value")


def _combine(section, table, keys, sources=None):
    names = [k for k in keys if k in table]
    if not names or names == ["sources"] and sources is None:
        return
    fields = [_field(section, n, table[n]) for n in names]
    values = [table[n] for n in names]
    key, value = fields[0]
    if names[0] != "sources":
        yield (*key, "sources")
    if len(values) > 1 or sources is not None:
        files = sources if sources is not None else list(dict.fromkeys(f for v in values for f in _files(v)))
        if files != _files(values[0]):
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
    def lookup(table):
        for key in path:
            table = table[key]
        return table

    field = path[-1]
    before = lookup(data)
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
        if lookup(edited) == value:
            src.replace(lo, hi, replacement)
            return at
    src.review(0, "cannot locate " + ".".join(map(str, path)))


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


def bind_catalogs(files, manifests):
    """A variant and a public code family may share a name across modules."""
    codes, variants = {}, {}
    for path, src in files.items():
        if src.adapter:
            continue
        file = str(path)
        for name in dict(src.bindings["exports"]).get(file, ()):
            if src.bindings["syntax"].get(name) == [file, name]:
                group = variants if name in src.bindings["variantTags"] else codes
                group[src.manifest, name] = file
    pairs = {(p, n): codes[m, n] for (m, n), p in variants.items() if (m, n) in codes}
    for src in files.values():
        for (path, name), owner in pairs.items():
            choices = src.dependency_routes.get(name, {})
            if path not in choices or owner not in choices:
                continue
            module, package = choices[path]
            if module != choices[owner][0]:
                key = manifests[src.manifest].keys[package["identity"]]
                choices[path] = choices[owner] = key, package
            site = src.bindings["syntax"].get(name)
            if isinstance(site, str) and site.rpartition(":")[0] == path and src.hidden_catalogs.get(name) in (None, owner):
                src.hidden_catalogs.pop(name, None)
    from .interfaces import public_aliases
    for manifest, selection in manifests.items():
        selection.interfaces = public_aliases(files, manifest)
    return pairs


def _module_names(selection):
    return {u["name"].partition(".")[0] for u in selection.package["logicalModules"]} | set(selection.keys.values())


def dependency_alias(taken, name):
    """Choose a source identifier while keeping the original package identity."""
    alias = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not alias or alias[0].isdigit():
        alias = "_" + alias
    return fresh(taken, alias)


def adapter_path(files, manifests, src, directory, name):
    root = src.manifest.parent if manifests else directory
    occupied = {p.stem for p in root.glob("*.vive")} | {p.stem for p in files if p.parent == root}
    if manifests:
        occupied.update(_module_names(manifests[src.manifest]))
    return root / (fresh(occupied, name) + ".vive")


def adapter_module(manifests, client, src):
    """Share the first issuer in dependency order, even across independent users."""
    module = src.path.stem
    if src.manifest == client.manifest:
        return module
    provider = manifests[src.manifest].package
    selection = manifests[client.manifest]
    key = provider["identity"]
    if key not in selection.keys:
        alias = selection.keys[key] = dependency_alias(_module_names(selection), provider["name"])
        client.package_aliases[alias] = provider["name"]
    module = selection.keys[key] + "." + module
    selection.use(provider, module)
    return module


def _export_file(files, anchor, entries, aliases, *, kind="path", unit=None, stem="header_types"):
    """Publish selected members, using a type alias for a variant with separate codes."""
    from .imports import _provider
    root = anchor.path
    occupied = {p.stem for p in root.parent.glob("*.vive")} | {p.stem for p in files}
    if unit:
        occupied.update(_module_names(unit))
    name = stem if unit else root.stem + "_exports"
    target = root.with_name(fresh(occupied, name) + ".vive")
    taken = {n.rsplit(" as ", 1)[-1] for _, n in entries}
    for source in files.values():
        if not source.adapter and getattr(source, "manifest", None) == root:
            taken.update(source.bindings["syntax"])
    rows = []
    for path, group in groupby(entries, key=lambda item: item[0]):
        label, default = _provider(anchor, {kind: path})
        alias = fresh(taken, default)
        if alias != default:
            label += " as " + alias
        members = list(group)
        names = ", ".join(n for p, n in members if (p, n) not in aliases)
        rows.append(f"pub import {label} ({names})" if names else f"import {label}")
        for key in members:
            if head := aliases.get(key):
                rows.append(f"pub type {head} = {alias}.{head}")
    files[target] = source = Source(target, "")
    source.replace(0, 0, "\n".join(rows) + "\n")
    if unit:
        source.manifest, source.adapter = root, True
    return target


def native_exports(src, selection, files):
    """Publish the linked workers and their nominal C types at the root."""
    def members(owners):
        rows = []
        for name, path in owners.items():
            if entry := selection.routes.get(name, {}).get(path):
                module, package = entry
                selection.use(package, module)
                rows.append((module, name))
        return sorted(rows)

    # A module can publish one declaration per name. Keep the C
    # procedure at the root and reexport a same-named type in its own unit.
    if roles := members(selection.shared_types):
        path = _export_file(files, src, roles, {}, kind="module", unit=selection)
        selection.published.update((path.stem + "." + n, module + "." + n) for module, n in roles)
    remaining = members({n: p for n, p in selection.native.items() if n not in selection.published})
    if not remaining:
        return []
    # Preserve the authored root declaration when only the C worker is linked.
    local = {name for s in files.values() if not s.adapter and getattr(s, "manifest", None) == src.path
             and not s.module_prefix for name in s.local_exports}
    linked = local & selection.exports
    conflicts = [(m, n) for m, n in remaining if n in linked]
    if conflicts:
        path = _export_file(files, src, conflicts, {}, kind="module", unit=selection, stem="header_workers")
        for _, n in conflicts:
            selection.frames.setdefault(n, (path.stem + "." + n, False))
    return [(m, n) for m, n in remaining if n not in linked]


def _sibling_calls(src):
    """An imported file needs to select sibling workers it used implicitly at the root."""
    from .imports import _provider, _insert

    targets = {t for p in src.procedures for op in p["body"] for t in op["targets"]}
    siblings = defaultdict(set)
    for name, path in src.bindings["origins"]:
        if name in targets and path not in src.qualifiers and (owner := src.files.get(Path(path))):
            if owner is not src and owner.manifest == src.manifest and name in owner.local_exports:
                siblings[path].add(name)
    for path, workers in sorted(siblings.items()):
        label, _ = _provider(src, {"path": path})
        _insert(src, f"import {label} ({', '.join(sorted(workers))})")


def _export_roots(manifest, groups, files, pairs, interfaces, prefix=""):
    """Keep each public name in its original module and feature groups."""
    from .imports import _visible

    def members(file):
        body = files[file].bindings
        exports = dict(body["exports"]) | {str(file): files[file].local_exports}
        scope = _visible(str(file), exports, dict(body["reexports"]))
        return {(p, n) for n, origins in scope.items() for p in origins}

    roots = [{(manifest.parent / name).resolve(): [name] for name in group} for group in groups]
    scopes = {p: members(p) for group in roots for p in group}
    # Named units of a draft package contributed codes and types to its
    # unqualified callers, but a worker kept the prefix of its own unit.
    forwarded = set()
    if not prefix:
        for (path, name), owner in pairs.items():
            src, provider = files[Path(path)], files[Path(owner)]
            if src.manifest != manifest or src.module_prefix == provider.module_prefix:
                continue
            for issuer in (src, provider):
                if issuer.module_prefix:
                    forwarded.add((str(issuer.path), name))
    exposed = forwarded.union(*scopes.values())
    aliases = {}
    for (path, name), owner in pairs.items():
        if (path, name) not in exposed or (owner, name) not in exposed:
            continue
        src = files[Path(path)]
        if src.module_prefix == prefix:
            src.dependency_names[name] = src.private_prefix + name
        aliases[path, name] = src.bindings["typeHeads"][name]

    # Export common names once. Group the rest by the features that
    # publish them, preserving the original issuer of each name.
    owners = defaultdict(list)
    anchors = {}
    common = {(p, n) for p, n in exposed if (p, n) not in forwarded
              and (src := files.get(Path(p))) and src.manifest == manifest and src.module_prefix != prefix}
    if not aliases and not common and not exposed & interfaces.keys():
        return groups
    for i, group in enumerate(roots):
        scope = set().union(*(scopes[p] for p in group))
        omitted = common | aliases.keys() | interfaces.keys()
        kept = set()
        for p, paths in group.items():
            if scopes[p] & omitted:
                anchors.setdefault(i, p)
                if scopes[p] & interfaces.keys():
                    _sibling_calls(files[p])
                paths.clear()
            else:
                kept.update(scopes[p])
        if i == 0 and forwarded:
            scope.update(forwarded)
            first = anchors.setdefault(i, Path(min(forwarded)[0]))
            group.setdefault(first, [])
        for member in scope - common - kept:
            owners[member].append(i)
        if i == 0:
            common.update(scope)

    for features, entries in groupby(sorted(owners, key=owners.get), key=owners.get):
        root = anchors[features[0]]
        published = []
        for p, n in sorted(entries):
            if move := interfaces.get((p, n)):
                name, workers = move
                published.extend((p, key) for key in [f"{n} as {name}", *workers])
            else:
                published.append((p, n))
        target = _export_file(files, files[root], published, aliases)
        for i in features:
            roots[i][anchors[i]].append(target.relative_to(manifest.parent).as_posix())
    return [[name for paths in group.values() for name in paths] for group in roots]


def _parts(text, separator, *, array=False):
    """Only a complete TOML value can end at an inline comma or newline."""
    first = 0
    for sep in re.finditer(separator + r"|\Z", text):
        part = text[first:sep.start()].removesuffix("\r")
        try:
            item = tomllib.loads("value = [" + part + "]") if array else tomllib.loads(part)
        except tomllib.TOMLDecodeError:
            continue
        yield part.strip(), item["value"] if array else item, first, sep.end()
        first = sep.end()


def _expand_root(src, body, nl, original):
    """Promote root package and module assignments to regular table sections."""
    package, modules = [], []
    kept = []

    def fields(raw):
        return [field for field, data, _, _ in _parts(raw[1:-1], ",") if data]

    for line, row, start, stop in _parts(body, "\n"):
        key = next(iter(row), None)
        if key not in ("package", "module") or not row[key]:
            kept.append(body[start:stop])
            continue
        if "." in line.partition("=")[0]:
            package.append(line.partition(".")[2].lstrip())
            continue
        _, (lo, hi) = _field(line, key, row[key])
        value, comment = line[lo:hi], line[hi:].strip()
        if key == "package":
            package.extend(fields(value))
            package.append(comment)
            continue
        for unit, data, _, _ in _parts(value[1:-1], ",", array=True):
            if not data:
                modules.append(unit)
                continue
            # Keep comments around each inline table, including after the last comma.
            lo = re.search(r"(?m)^[ \t]*\{", unit).end() - 1
            hi = _value_end(unit, lo, data[0])
            modules.extend([unit[:lo].strip(), "[[module]]", *fields(unit[lo:hi]), unit[hi:].strip()])
        modules.append(comment)
    if package or modules:
        tables = (["[package]", *package] if package else []) + modules
        prefix = "".join(kept)
        if prefix and not prefix.endswith("\n"):
            prefix += nl
        expanded = prefix + nl.join(filter(None, tables)) + nl + src.text[len(body):]
        if tomllib.loads(expanded) == original:
            return Source(src.path, expanded)


def _sections(text):
    """A table header cannot interrupt a TOML value or multiline string."""
    for part, data, start, end in _parts(text, r"\n(?=[ \t]*\[)"):
        source = text[start:end]
        if part.startswith("["):
            header, _, body = source.partition("\n")
            yield tomllib.loads(header.strip()), end - len(body), body
        elif data.keys() & {"package", "module"}:
            yield None, start, source


def _extend_aliases(src, group, index, at, additions, nl):
    """Keep placement on the same group, including inline or quoted TOML tables."""
    original = group.get("aliases", {})
    entries = [f"{json.dumps(key)} = {json.dumps(symbol)}" for key, symbol in additions.items()]

    def positions():
        for sep in (nl, ", "):
            yield at, "".join("aliases." + row + sep for row in entries)
        for match in re.finditer(_key("aliases") + r"[ \t]*=[ \t]*\{", src.text):
            yield match.end(), ", ".join(entries) + (", " if original else "")
        for table, pos, _ in _sections(src.text):
            if table == {"exports": {"aliases": {}}}:
                yield pos, nl.join(entries) + nl

    for pos, text in positions():
        try:
            edited = tomllib.loads(src.text[:pos] + text + src.text[pos:])
        except ValueError:
            continue
        if edited["exports"][index].get("aliases") == original | additions:
            src.replace(pos, pos, text)
            return
    src.review(at, "keep the original C symbols for " + ", ".join(additions))


def _procedures(src, data, selection, nl):
    """Keep each original C symbol and its placement when the target moves."""
    selected, expansions, local = set(), {}, []
    if not isinstance(groups := data.get("exports"), list):
        return selected, local
    for i, group in enumerate(groups):
        before = group.get("procedures", [])
        names = before.split() if isinstance(before, str) else before
        after, additions = [], {}
        prefix = group.get("prefix", "vive_")
        for name in names:
            members = selection.selectors.get(name, [name])
            moved = selection.frames.keys() & set(members)
            if not moved:
                after.append(name)
                continue
            selected.update(moved)
            for n in members:
                target, generated = selection.frames.get(n, (n, False))
                if generated:
                    additions[target] = prefix + n.rpartition(".")[2]
                else:
                    after.append(target)
            if name in selection.selectors:
                expansions[prefix + name] = [prefix + n.rpartition(".")[2] for n in members]
        if after != names:
            value = " ".join(after) if isinstance(before, str) else after
            at = _selection(src, data, ("exports", i, "procedures"), value)
            if additions and at is not None:
                _extend_aliases(src, group, i, at, additions, nl)
                if "local" not in group and "native" not in data:
                    local.extend(additions.values())
    for field in ("inline", "local", "call_sites", "bound_calls"):
        if symbols := data.get("native", {}).get(field):
            names = [n for s in symbols for n in expansions.get(s, [s])]
            _selection(src, data, ("native", field), names)
    return selected, local


def _alias_keys(text, names):
    """Locate the last component of each key, including dotted and inline assignments."""
    keys = defaultdict(list)
    for key in re.finditer(r"(?:^|[\s.,{])" + _key() + r"[ \t]*=", text):
        try:
            name, = tomllib.loads(key[1] + "=0")
        except ValueError:
            continue
        if name in names:
            keys[name].append(key.span(1))
    return keys


def _aliases(data):
    exports = data.get("exports", {})
    groups = [{"aliases": exports}] if isinstance(exports, dict) else exports
    return {name: (symbol, "local" in group) for group in groups
            for name, symbol in group.get("aliases", {}).items()}


def _redirect(src, data, selection, nl):
    """Retarget native exports without changing their C symbols."""
    selected, local = _procedures(src, data, selection, nl)
    remaining = {n: move for n, move in selection.frames.items() if n not in selected}
    aliases = _aliases(data)
    locations = _alias_keys(src.text, remaining)
    for name, (target, generated) in remaining.items():
        if name not in aliases:
            src.review(0, f"route the native export of {name} through {target}")
            continue
        symbol, explicit = aliases[name]
        if generated and not explicit and "native" not in data:
            local.append(symbol)
        replacement = json.dumps(target, ensure_ascii=False)
        matches = locations[name]
        for lo, hi in matches:
            # The same name may occur in a comment, example, or another table.
            if len(matches) > 1:
                try:
                    changed = _aliases(tomllib.loads(src.text[:lo] + replacement + src.text[hi:]))
                except ValueError:
                    continue
                if name in changed or changed.get(target) != aliases[name]:
                    continue
            src.replace(lo, hi, replacement)
            break
        else:
            src.review(0, f"change the native alias of {name} to {target}")
    if local:
        src.replace(len(src.text), len(src.text),
                    f"{nl}[native]{nl}local = {json.dumps(sorted(local))}{nl}")


def manifest(src, additions=(), files=None, dependencies=(), relocated=(), *,
             features=(), pairs=None, forwarded=(), native=None):
    """Migrate the package sources and selected dependencies in ordinary table sections."""
    data = tomllib.loads(src.text)
    nl = "\r\n" if "\r\n" in src.text else "\n"
    units = iter(data.get("module", []))
    declared = False
    interfaces = native.interfaces if native else {}
    scope_exports = files and (pairs or data.get("module") or interfaces)
    adapters = [s for s in (files or {}).values() if s.adapter and s.manifest == src.path]
    std = data.get("dependencies", {}).get("std")
    for name, base, section in _sections(src.text):
        if name is None and (expanded := _expand_root(src, section, nl, data)):
            manifest(expanded, additions, files, dependencies, relocated,
                     features=features, pairs=pairs, forwarded=forwarded, native=native)
            src.replace(0, len(src.text), expanded.apply())
            src.issues.extend(expanded.issues)
            return
        if name == {"package": {}}:
            if native and native.frames:
                _redirect(src, data, native, nl)
            declared = True
            table = data["package"]
            newline = "\r\n" if src.text[base - 2:base] == "\r\n" else "\n"
            if "language" not in table:
                src.replace(base, base, 'language = "1"' + newline)
            templates = _files(table.get("templates", []))
            default = [] if templates or data.get("module") else ["lib.vive"]
            roots = _files(table.get("sources", default)) + templates
            selected = {key: _files(data["features"][key].get("sources", [])) for key in features}
            extra, optional = public_siblings(src.path, roots, data.get("module", []), files, selected)
            groups = [list(dict.fromkeys(roots + extra)), *(selected | optional).values()]
            if native and native.lexical_roots:
                groups = [[p for p in group if p not in native.lexical_roots] for group in groups]
            paths, *groups = _export_roots(src.path, groups, files, pairs, interfaces) if scope_exports else groups
            if forwarded:
                paths.append(_export_file(files, src, forwarded, {}, kind="module").name)
            for feature, sources in zip(selected, groups):
                if sources != selected[feature]:
                    _selection(src, data, ("features", feature, "sources"), sources)
            if (paths != roots or adapters and default) and "sources" not in table and "templates" not in table:
                src.replace(base, base, "sources = " + json.dumps(paths, ensure_ascii=False) + newline)
            changes = _combine(section, table, ["sources", "templates"], paths if paths != roots else None)
        elif name == {"module": [{}]}:
            table = next(units, None)
            if table is None:
                src.review(base, "cannot identify this module table")
                return
            keys = ["core", "surface", "sources"]
            roots = list(dict.fromkeys(f for k in keys for f in _files(table.get(k, []))))
            paths = _export_roots(src.path, [roots], files, pairs, interfaces, table["name"] + ".")[0] if scope_exports else roots
            changes = _combine(section, table, keys, paths if paths != roots else None)
        else:
            continue
        try:
            for start, stop, replacement in changes:
                src.replace(base + start, base + stop, replacement)
        except ValueError as e:
            src.review(base, str(e))
            return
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
    if not declared:
        src.review(0, 'declare language = "1" in a [package] table')
    if next(units, None) is not None:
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
