"""Keep the draft caller's file selections, including transitive providers."""
from collections import defaultdict
from itertools import groupby
import json
import os
from pathlib import Path
import re

from . import braced, collections, packages, products, providers
from .names import type_names
from .values import fresh


def used_names(src):
    names = set(src.bindings["used"]) | src.worker_imports
    for _, (_, ty, _, _) in src.trace("alias_binding"):
        names.update(type_names(ty))
    # A shared inferred slot becomes a typed declaration before its branch.
    for _, slot in src.trace("assignments"):
        if slot["shared"]:
            names.update(type_names(slot["type"]))
    return names


def _visible(root, exports, edges):
    names = defaultdict(set)
    pending, seen = [root], set()
    while pending:
        file = pending.pop()
        if file in seen:
            continue
        seen.add(file)
        for name in exports.get(file, ()):
            names[name].add(file)
        pending.extend(edges.get(file, ()))
    return names


def _provider(src, row):
    if module := row.get("module"):
        return module, module.rsplit(".", 1)[-1]
    path = Path(row["path"])
    for layer in ("core", "surface"):
        if name := src.bundled(path, layer):
            key = Path(name).with_suffix("")
            return "std." + ".".join(key.parts), key.name
    name = row.get("name", "")
    if row.get("alias") and not name.endswith(".vive") and "/" not in name and not name.startswith("std."):
        return name, name.rsplit(".", 1)[-1]
    label = os.path.relpath(path, src.path.parent)
    return json.dumps(label, ensure_ascii=False), path.stem


def _selections(src):
    """Preserve exact suffix bindings and only names used under a wildcard."""
    used = set(src.bindings["used"])
    selected = [("types" if k == "selector" else k, n, target)
                for k, n, target in src.bindings["selected"] if k != "selector" or n in used]
    bindings = {}
    directives = set()
    for line, tokens in src.rows.items():
        words = [t.text for t in tokens]
        if tokens[0].column != 1:
            continue
        if words[0] in ("types", "calls") and ":" in words:
            split = words.index(":")
            kind = words[0]
            stem = "".join(words[1:split]) + ("_" if kind == "calls" else "")
            names = words[split + 1:]
            if names == ["*"]:
                names = [n for k, n, target in selected if kind == k and target == stem + n and n not in bindings]
            for name in names:
                bindings[name] = kind, stem + name
        elif words[:2] == ["namespace", "types"]:
            stem = words[2]
            for k, name, target in selected:
                if k == "types" and target == stem + name:
                    bindings[name] = k, target
        else:
            continue
        directives.add(line)
        src.replace(tokens[0].start, tokens[-1].end, "")
    return bindings, directives


def _local(src, directives, local, imports=()):
    """Keep short type names as file-local aliases so fields and binders are unchanged."""
    if not local:
        return
    decls = {row[k+1].text: (row[k].text, row[k+1:]) for row, k, _ in src.declarations()}
    aliases = []
    for name, (kind, target) in list(local.items()):
        if kind != "types":
            continue
        data, tokens = decls.get(target, decls.get(name, (None, ())))
        if not data or data == "codes":
            continue
        first = tokens[0]
        if first.text == name:
            src.replace(first.start, first.end, target)
        params = src.text[first.end:products.name_end(tokens)]
        aliases.append(f"type {name}{params} = {target}{params}")
        site = src.bindings["syntax"].get(name)
        if data == "variant" and isinstance(site, list) and site[1] == target and name not in src.hidden_catalogs:
            tags = src.bindings["variantTags"][target][0]
            aliases.append(f"codes {name} = {' '.join(tags)}")
        if prefix := getattr(src, "private_prefix", ""):
            src.dependency_names[name] = prefix + name
        del local[name]
    if aliases:
        pos = src.offset(min(directives))
        src.replace(pos, pos, "\n".join(sorted(aliases)) + "\n")
    # A template parameter, a row binder or an observed lexical call
    # can shadow the file selection. Preserve the checked target there.
    observed = {pos for kind in ("worker_alias", "value_ops") for pos, _ in src.trace(kind)}
    observed.update(row[k + 1].start for row, k, _ in src.declarations({"fn", "proc"}))
    formals = {(h, name) for h, (name, _) in src.trace("template_formal")}
    formals.update(src.exposed_inputs)
    for frame in src.selectors:
        bound = {name.strip("{}") for name in frame["fields"]}
        observed.update(t.start for t in src.tokens[frame["first"]:frame["stop"]] if t.text in bound)
    ignored = directives | {row["line"] for row in imports}
    for line, tokens in src.rows.items():
        if line in ignored:
            continue
        for i, token in enumerate(tokens):
            if token.text not in local:
                continue
            kind, target = local[token.text]
            if kind == "calls" and (token.start in observed or (src.template_lines.get(line), token.text) in formals):
                continue
            before = tokens[i - 1].text if i else ""
            after = tokens[i + 1].text if i + 1 < len(tokens) else ""
            if before == "." or (kind == "calls" and after not in ("(", "<")
                                   and before not in ("invoke", "call", "tail")):
                continue
            src.replace(token.start, token.end, target)


def members(src, alias):
    return {b.text for a, dot, b in zip(src.tokens, src.tokens[1:], src.tokens[2:])
            if a.text == alias and dot.text == "."}


def scalar_sdk(src, module, calls):
    """Only erase a value wrapper if all uses keep their original scalar meaning."""
    if not calls:
        return True
    members = {
        "std.order": {"min", "max", "same", "less", "within"},
        "std.utf8": {"valid"},
        "std.bytes": {"equal"},
    }
    if module not in members:
        return False
    if calls - members[module]:
        return False
    if module == "std.order" and (names := calls & {"min", "max"}):
        tree = src.request({"operation": "migration"})["tree"]
        bound = {d["name"]["text"] for d in tree["declarations"]} | {s["name"] for s in src.signatures}
        if names & bound:
            return False
    # The package driver registers the SDK's own providers. Standalone
    # sources can select a different worker with --core-library.
    if module != "std.order" and not hasattr(src, "manifest"):
        worker, file = ("utf8_validate", "utf8") if module == "std.utf8" else ("byte_equal", "byte_order")
        owners = {Path(p) for p, names in src.bindings["exports"] if worker in names}
        if owners != {(src.sdk.core_std / (file + ".vive")).resolve()}:
            return False
    return True


def _groups(src):
    physical = {n: list(rs) for n, rs in groupby(src.imports, key=lambda r: r["line"])}
    routes = getattr(src, "module_routes", {})
    declarations = braced.declarations(src.tokens) if src.braced else src.rows.values()
    for tokens in declarations:
        line = tokens[0].line
        if tokens[0].text == "import" and (routes or src.labels):
            path = [t.text for t in tokens[1:] if t.text != ";"]
            split = path.index("as") if "as" in path else len(path)
            name = "".join(path[:split])
            module = routes.get(name)
            alias = path[-1] if split != len(path) else name.rsplit(".", 1)[-1]
            old = src.value_modules.get(name)
            if old and scalar_sdk(src, old, calls := members(src, alias)):
                src.scalar_calls.update((alias + "." + n, n) for n in calls)
                if old != "std.utf8" or not calls:
                    src.replace(tokens[0].start, tokens[-1].start, "")
                    end = tokens[-1].end
                    if src.text[end:end + 1] == "\n":
                        src.replace(end, end + 1, "")
                    continue
                module = old
            elif old:
                if provider := packages.VALUE_PROVIDERS.get(old):
                    module = "std." + provider
                    suggestion = "the checked workers in " + module
                else:
                    suggestion = packages.VALUE_EXPRESSIONS[old]
                src.review(tokens[1].start, f"the draft {old} value wrapper is retired. Use {suggestion}. "
                           "Check the old results and refusals. See docs/migration.md.")
            elif name in getattr(src, "lexical_imports", ()) or (not module and name.startswith("std.")):
                # A flat source can shadow a named module or the SDK.
                label = name.replace(".", "/") + ".vive"
                if file := src.labels.get(label):
                    yield tokens, [{"kind": "module", "path": file, "name": label, "alias": alias, "line": line}]
                    continue
            if module:
                yield tokens, [{"kind": "module", "path": module, "module": module, "alias": alias, "line": line}]
                continue
        if line not in physical:
            continue
        if src.braced:
            if tokens[0].text == "import" and physical[line]:
                yield tokens, [physical[line].pop(0)]
        else:
            yield tokens, physical[line]


def _insert(src, text):
    pos = next(t.end for t in src.tokens if t.text == ";") if src.braced else src.tokens[0].start
    src.replace(pos, pos, "\n" + text if src.braced else text + "\n", order=-2)


def qualify(src, path, member, names):
    """Name a public member used by a generated slot adapter."""
    key = str(path)
    if key not in src.qualifiers:
        label, default = _provider(src, {"path": key})
        names.update(src.qualifiers.values())
        alias = fresh(names, default)
        _insert(src, "import " + label + (" as " + alias if alias != default else ""))
        src.qualifiers[key] = alias
    return src.qualifiers[key] + "." + member


def export_worker(src, worker):
    """Expose a slot adapter through the same package roots as its value."""
    if not hasattr(src, "package_members"):
        src.local_exports.add(worker)
        return src.module_prefix + worker
    path = str(src.path)
    for root in src.files.values():
        if root.manifest == src.manifest and not root.module_prefix and path in root.qualifiers:
            label, default = _provider(root, {"path": path})
            alias = root.qualifiers[path]
            if alias != default:
                label += " as " + alias
            _insert(root, f"pub import {label} ({worker})")
            root.local_exports.add(worker)
    return worker


def _local_types(src):
    """Select a type hidden by a local worker or codes only if read or reexported."""
    info = src.bindings
    local = dict(info["localTypes"])
    here = str(src.path)
    for name, worker in info["origins"]:
        site = info["syntax"].get(name)
        if worker == here and isinstance(site, str) and (file := site.rpartition(":")[0]) != here:
            local.setdefault(name, file)
    if not local:
        return {}
    visible = _visible(here, dict(info["exports"]), dict(info["reexports"]))
    terms = {n for _, (_, ty) in src.type_reads for n in type_names(ty)}
    # A physical slot can carry the nominal without a Surface type read.
    terms.update(n for p in src.procedures for slot in p["args"] + p["locals"]
                 for n in type_names(slot["type"]))
    result = {}
    for name, path in local.items():
        published = path in visible.get(name, ())
        if published or name in terms and name not in src.selected_types.values():
            result[name] = path, published
    return result


def prepare(src):
    """Resolve abbreviations before choosing package and file imports."""
    bindings, directives = _selections(src)
    src.type_aliases = {name: target for name, (kind, target) in bindings.items() if kind == "types"}
    # A selected type can share a catalog name or yield its spelling to a public worker.
    renamed = src.type_aliases.keys() & set(src.selected_types.values())
    for name in renamed:
        del bindings[name]
    for name in src.type_aliases.keys() - renamed - set(src.bindings["sharedCodes"]):
        src.catalog_aliases.pop(name, None)
    for alias, (target, _) in src.catalog_aliases.items():
        if bindings.get(alias) == ("calls", target):
            del bindings[alias]
    src.local_types = _local_types(src)
    src.file_selection = bindings, directives


def _reads_catalog(src, name):
    """A template may read the caller's argument inside another file."""
    return (any(n == name for _, n in src.trace("selector_reads"))
            or any(n == name for _, (_, (n, _)) in src.trace("bare_members"))
            or any(n == name and home.locate(path) == str(src.path)
                   for home in src.files.values() for _, ((path, _), n) in home.trace("selected_catalog_read")))


def rewrite(src):
    written = src.qualifiers = {}
    src.scalar_calls = {}
    bindings, directives = src.file_selection
    collections.rewrite(src, bindings)
    for tokens in src.rows.values():
        if len(tokens) == 2 and tokens[0].text == "import" and tokens[1].text in ("channel", "publication", "transaction"):
            src.replace(tokens[1].start, tokens[1].end, "std." + tokens[1].text)
    groups = list(_groups(src))
    imports = [r for _, rows in groups for r in rows]
    dependencies = getattr(src, "dependency_imports", {})
    dependency_exports = getattr(src, "dependency_exports", {})
    if not (imports or dependencies or src.libraries or src.provider_plans or src.catalog_aliases or src.local_types):
        _local(src, directives, bindings)
        return
    info = src.bindings
    exports = dict(info["exports"])
    for path, names in exports.items():
        if provider := src.files.get(Path(path)):
            # A caller can select the public method worker by its own name.
            extra = {key for key, protocol in provider.bindings["protocols"] if protocol in names}
            if extra:
                exports[path] = [*names, *sorted(extra - set(names))]
    edges = dict(info["reexports"])
    originals = dict(info["origins"])
    own = set(exports.get(str(src.path), ())) | src.local_types.keys() | src.local_inputs
    own.update(n for pair in info["protocols"] for n in pair)
    own.update(src.private_types.difference(src.selected_types.values()))
    own.update(info["privateTables"])
    needed = used_names(src) - own - src.catalog_aliases.keys()
    if src.braced:
        # The caller owns these names. The provider plan selects its
        # physical storage and result types separately through its qualifier.
        declarations = src.request({"operation": "migration"})["tree"]["declarations"]
        needed.difference_update(d["name"]["text"] for d in declarations if d["kind"] in ("resource", "sum"))
    available = {row["path"]: _visible(row["path"], exports, edges) for row in imports}
    selected = defaultdict(set, dependencies)
    public = defaultdict(set)
    published = set()
    for row in imports:
        if row["kind"] == "publish":
            path = row["path"]
            public[path] = available[path].keys() - own - published
            published.update(public[path])
    aliases = {row["alias"]: row["path"] for row in imports if row["alias"]}
    extra = {}
    if getattr(src, "lexical_imports", ()) and not src.module_prefix:
        # A value import with physical declarations also published its
        # generated types and workers, even through another file.
        for path in src.labels.values():
            if members := getattr(src.files.get(Path(path)), "package_members", {}):
                src.local_exports.update(members.values())
                dependency_exports[path].update(n if n == key else f"{n} as {key}" for n, key in members.items())
                if path not in available:
                    extra[path] = {"path": path}

    def provider(name, origin=None):
        if not origin:
            origin = originals.get(name)
            if not origin and isinstance(site := info["syntax"].get(name), list):
                origin = site[0]
            if name in own or origin == str(src.path):
                return None
        direct = [p for p, members in available.items()
                  if name in members and (not origin or origin in members[name])]
        if direct:
            return direct[0]
        candidates = [p for p, names in exports.items() if name in names and (not origin or origin == p)]
        if len(candidates) > 1:
            src.review(0, f"select the defining file of {name}")
        elif candidates:
            path = candidates[0]
            extra[path] = {"path": path, "kind": "plain"}
            return path

    def spelling(path, target, local):
        member = collections.renamed(src, path, target)
        local = collections.local_name(src, local)
        return member if member == local else f"{member} as {local}"

    for alias, (name, origin) in src.catalog_aliases.items():
        path = provider(name, origin)
        selected[path].add(spelling(path, name, alias))

    tags = info["variantTags"]
    ordinals, types = defaultdict(dict), defaultdict(dict)
    # A local table can share its short name with an imported variant.
    # The draft allowed the variant's codes even without a type read.
    for name, origin in info["localTypes"]:
        if name in tags and _reads_catalog(src, name):
            ordinals[provider(name, origin)][name] = tags[name][0]

    def select(path, target, name):
        if name in src.type_aliases and name != target:
            src.selected_types[name] = target
            # A sibling can publish codes with the short type name.
            if path in dependencies and any(name in group for group in exports.values()):
                own.add(name)
        if target in tags and name not in own:
            members, hidden = tags[target]
            split = any(p != path and target in group for p, group in exports.items())
            if split or hidden and _reads_catalog(src, name):
                ordinals[path][name] = members
        else:
            split = name in own or src.hidden_catalogs.get(target, path) != path
        if split and (head := info["typeHeads"].get(target)):
            types[path][name] = name + head.removeprefix(target), head
            if name in dependency_exports.get(path, ()):
                dependency_exports[path].remove(name)
                public[path].add(name)
            if prefix := getattr(src, "private_prefix", ""):
                src.dependency_names[name] = prefix + name
        else:
            selected[path].add(spelling(path, target, name))

    for name, (file, publish) in src.local_types.items():
        if file not in available and (route := src.dependency_routes.get(name, {}).get(file)):
            path, _ = route
            selected[path].discard(name)
        else:
            path = file
            if path not in available:
                extra[path] = {"path": path, "kind": "plain"}
        # A package publishes the corresponding type in its manifest roots.
        if publish and not getattr(src, "manifest", None):
            public[path].add(name)
        select(path, name, name)

    local = {}
    words = src.unquoted_names() | src.worker_imports
    # A composed call such as Route_{suffix} also needs the full import.
    words.update(name for _, (_, (name, _)) in src.trace("worker_alias"))
    for name, (kind, target) in bindings.items():
        qualifier, _, member = target.rpartition(".")
        path = aliases.get(qualifier) if qualifier else provider(target)
        if not path and dependencies:
            unit, _, declaration = src.dependency_names.get(target, "").rpartition(".")
            if unit in dependencies:
                path, member = unit, declaration
        if path:
            select(path, member, name)
            if target not in words and not src.trace("methods"):
                needed.discard(target)
                if kind == "types" and path in dependencies and name != member:
                    selected[path].discard(member)
        else:
            local[name] = kind, target
    _local(src, directives, local, imports)
    # Delegates need the original definition, including its type arguments.
    # Use the same lexical qualifier as other imports and avoid introducing
    # a second binding for the authored wrapper or resource alias.
    # The draft's physical call set also includes delegates of imported modules.
    needed.difference_update(p["callee"].partition("<")[0] for p in src.provider_plans.values())
    references = []
    for plan, role, member in providers.references(src):
        name, opening, args = member.partition("<")
        needed.discard(name)
        if path := provider(name):
            target = collections.renamed(src, path, name) + opening + args
            references.append((plan, role, target, path))
    # An opaque selection can hide the tags even on a public import.
    for name in sorted(needed - (published - tags.keys()) - bindings.keys()):
        if src.collection_locals.get(name) in needed:
            continue  # The selected worker already has its own import.
        if path := provider(name):
            select(path, name, name)

    # A new qualifier must leave the draft's byte writes on their original views.
    for start, name in src.trace("byte_writers"):
        if aliases.setdefault(name, None):
            src.review(start, f"The draft writes bytes through {name}. Rename the import "
                       f"qualifier {name} and update its module references.")

    # A default module qualifier would capture dotted calls through a local place.
    for proc in src.procedures:
        if proc["origin"] == str(src.path):
            for slot in (*proc["args"], *proc["locals"]):
                aliases.setdefault(slot["name"], None)

    for carrier in collections.result_imports(src, selected, types, public, dependency_exports):
        extra[carrier["path"]] = carrier

    def item(row):
        path = row["path"]
        label, default = _provider(src, row)
        alias = row.get("alias") or default
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", alias):
            alias = "lib"
        if aliases.get(alias, path) != path and "module" in row:
            alias = row["module"].removeprefix("std.").replace(".", "_")
        while aliases.get(alias, path) != path:
            alias += "_"
        aliases[alias] = path
        if alias != default:
            label += " as " + alias

        def emit(names, prefix=""):
            items = " (" + ", ".join(sorted(names)) + ")" if names else ""
            return prefix + "import " + label + items

        if path in written:
            return emit(())
        written[path] = alias
        names = {spelling(path, n, n) for n in public[path] - types[path].keys()}
        names.update(dependency_exports.get(path, ()))
        result = emit(names, "pub ") if names else emit(selected[path])
        if names and (private := selected[path] - names):
            result += "\n" + emit(private)
        for name, (local, type_) in types[path].items():
            scope = "pub " if name in public[path] else ""
            result += f"\n{scope}type {local} = {alias}.{type_}"
        for name, members in ordinals[path].items():
            result += f"\ncodes {name} = {' '.join(members)}"
        return result

    for tokens, rows in groups:
        rewritten = [item(row) for row in rows]
        if extra:
            rewritten.extend(map(item, extra.values()))
            extra.clear()
        end = tokens[-1].start if src.braced else tokens[-1].end
        src.replace(tokens[0].start, end, "\n".join(rewritten))

    # Keep authored aliases. Implicit package imports share the same pool of
    # qualifiers, even when two selected modules have the same short name.
    missing = sorted(dependencies.keys() - written.keys())
    if missing:
        # A new module qualifier must not capture a type or interface.
        for name in own | info["syntax"].keys() | src.type_aliases.keys():
            aliases.setdefault(name, None)
    if missing or extra:
        rows = [item(row) for row in extra.values()]
        rows.extend(item({"path": module, "module": module}) for module in missing)
        _insert(src, "\n".join(rows))
    for plan, role, member, path in references:
        plan[role] = written[path] + "." + member
        if role == "qualified":
            plan["bundled"] = bool(src.bundled(path))
