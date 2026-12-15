"""Resolve package sources, including selected dependencies, with the draft tools."""
from collections import Counter, defaultdict
import json
import os
import re
from pathlib import Path
import subprocess
import sys


class SDK:
    """Physical paths of the libraries installed with the draft reader."""
    def __init__(self, root):
        self.root = root
        self.core_std = (root / "core/std").resolve()
        self.surface_std = (root / "surface/std").resolve()
        self.packages = (root / "core/packages").resolve()
        self.links = {}

    def record(self, redirects):
        """Recover the installed name of a linked module. Failed lookups
        also occur in the reader's redirects, so require the actual file."""
        roots = {self.root / "core/std": self.core_std, self.root / "surface/std": self.surface_std,
                 self.core_std: self.core_std, self.surface_std: self.surface_std}
        for requested, selected in redirects:
            path, target = Path(os.path.normpath(requested)), Path(selected)
            for prefix, home in roots.items():
                if path.is_relative_to(prefix) and path.resolve() == target:
                    self.links[target] = home / path.relative_to(prefix)
                    break

    def origin(self, path):
        return self.links.get(path, path)

    def includes(self, path):
        path = self.origin(path)
        return any(path.is_relative_to(home) for home in (self.root, self.core_std, self.surface_std, self.packages))


def plan(draft, root, features):
    # The two editions' Python modules have the same names. Keep their imports separate.
    args = [sys.executable, "-I", __file__, draft, root, *features]
    p = subprocess.run(args, text=True, capture_output=True)
    if p.returncode:
        raise ValueError(p.stderr.strip())
    return json.loads(p.stdout)


def locate_sources(package, fields=("sources",)):
    """Use the same package-relative names as the reader's physical file origins."""
    directory = package.path.parent

    def relative(name):
        return os.path.relpath((directory / name).resolve(), directory)

    package.sources = list(map(relative, package.sources))
    for unit in package.modules:
        for key in fields:
            if key in unit:
                unit[key] = list(map(relative, unit[key]))
        if unit.get("interface"):
            unit["interface"] = relative(unit["interface"])


def requests(draft, root, features):
    sys.path.insert(0, str(draft / "core"))
    from tools.packages.manifest import SDK_ROOT, closure, resolve

    sdk = SDK(draft)
    installed = {p.parent.name: p.resolve() for p in (SDK_ROOT / "packages").glob("*/vive.toml")}
    for package in resolve(root, features):
        if package.binary:
            raise ValueError(f"migrate {package.path} from source and repack it")
        sdk_package = installed.get(package.name) == package.path
        bundled = sdk_package or sdk.includes(package.path.parent)
        if not bundled:
            locate_sources(package, ("core", "surface"))
        deps = [p.identity for p in closure(package)]
        yield dict(package.source_request(), bundled=bundled, sdkPackage=sdk_package,
                   imports=deps, manifest=str(package.path),
                   name=package.name, version=package.version, direct=[p.identity for p in package.dependencies],
                   features=package.features, exports=list(package.exports))


def dependency_keys(package, packages):
    """Choose an import key for each dependency identity in this caller's scope."""
    from .packages import dependency_alias

    keys = {key: packages[key]["name"] for key in package["imports"]}
    counts = Counter(keys.values())
    local = {unit["name"] for unit in package["logicalModules"]}
    taken = {name.partition(".")[0] for name in local | counts.keys()}
    for key, name in keys.items():
        shadowed = name in local or any(
            name + "." + unit["name"] in local for unit in packages[key]["logicalModules"])
        if shadowed or (counts[name] > 1 and key not in package["direct"]):
            alias = f"{name}_v{packages[key]['version']}"
        elif name.startswith("std.") or not all(
                part.isascii() and part.isidentifier() for part in name.split(".")):
            alias = name
        else:
            continue
        keys[key] = dependency_alias(taken, alias)
    keys[package["identity"]] = package["name"]
    return keys


class Selections:
    """Make the used members of a draft dependency closure direct imports."""

    def __init__(self, sdk, package, routes, keys, native, selectors):
        self.sdk, self.directory = sdk, package["directory"]
        self.package = package
        self.routes, self.keys = routes, keys
        self.relocated = set()
        self.lexical_roots = set()
        self.modules = set()
        self.dependencies = {}
        records, workers = native
        self.exports = set(package["exports"]) | workers.keys()
        self.published = {}
        self.frames = {}
        self.selectors = dict(selectors)
        self.native = records | workers
        self.shared_types = {n: p for n, p in records.items() if n in workers}

    def use(self, provider, module):
        root = Path(provider["directory"])
        if root == self.sdk.core_std:
            self.modules.add(module.removeprefix("std."))
            return
        name = provider["name"]
        if provider["sdkPackage"]:
            edge = {"sdk": True}
        else:
            manifest = Path(provider["manifest"])
            path = root if manifest.name == "vive.toml" else manifest
            edge = {"path": os.path.relpath(path, self.directory)}
        if provider["features"]:
            edge["features"] = provider["features"]
        key = self.keys[provider["identity"]]
        if key != name:
            edge["package"] = name
        self.dependencies[key] = edge


def _standard_module(file):
    return "std." + ".".join(file.with_suffix("").parts)


def providers(catalogs, packages, sdk, modules, keys, sources):
    """Find each dependency declaration's source and public module routes."""
    from .imports import _visible

    result = defaultdict(dict)
    for key, catalog in catalogs.items():
        package = packages[key]
        root = Path(package["directory"])
        exports = {path: set(names) for path, names in catalog["exports"]}
        for path, name in catalog["members"]:
            exports.setdefault(path, set()).add(name)
        # A named unit owns its draft workers and catalogs even when an
        # optional root happens to re-export them. Only std selects modules
        # by file, so a standard re-export can choose the module to add.
        if root == sdk.core_std:
            edges = dict(catalog["edges"])
            for file in package["sources"] + package["templates"]:
                path = str(root / file)
                module = _standard_module(Path(file))
                for name, origins in _visible(path, exports, edges).items():
                    for origin in origins:
                        if origin == path or origin not in result[name]:
                            result[name][origin] = module, package
        # An indirectly loaded file contributes public types and catalogs as well as workers.
        for path, names in exports.items():
            names.update(getattr(sources.get(Path(path)), "package_members", {}).values())
            if root == sdk.core_std:
                module = _standard_module(Path(path).relative_to(root))
            else:
                module = (keys[key] + "." + modules.get(Path(path), "")).rstrip(".")
            for name in names:
                result[name].setdefault(path, (module, package))
    return result


def import_dependencies(src, manifests):
    """Spell dependency names that were available without an import."""
    from .collections import renamed
    from .imports import used_names

    selection = manifests[src.manifest]
    if src.braced:
        for decl in src.request({"operation": "migration"})["tree"]["declarations"]:
            if decl["kind"] == "domain" and (not decl["public"] or hasattr(src, "package_members")):
                name = decl["name"]["text"]
                src.dependency_names.setdefault(name, src.private_prefix + name)
    selected = defaultdict(set)
    public = src.dependency_exports = defaultdict(set)
    explicit = {row["path"] for row in src.imports}
    local = {name for _, names in src.bindings["exports"] for name in names}
    owners = dict(src.bindings["origins"]) | dict.fromkeys(src.local_exports, str(src.path))
    owners.update((n, p) for n, (p, _) in src.local_types.items())
    # A native export can refer directly to a dependency. Its public type
    # names also determine the declarations in the caller's C header.
    exported = set()
    for sig in src.signatures:
        name = sig["name"]
        if src.module_prefix + name not in selection.exports:
            continue
        if sig["scope"] == "imported" and name not in local:
            exported.add(name)
            owners.setdefault(name, sig["declaration"]["file"])
        for field in ("parameters", "success", "failure"):
            for slot in sig[field]:
                exported.update(re.findall(r"[A-Za-z_][\w.]*", slot["type"].partition("@")[0]))
    # Package-level expansions run before the draft builds the file's call scope.
    used = used_names(src) | src.catalog_aliases.keys()
    methods = {target.partition("<")[0]: protocol
               for _, (_, target, _, _, _, protocol) in src.trace("methods") if protocol}
    methods.update((key, protocol) for (key, _), (protocol, _) in src.method_imports.items())
    used.update(methods.values())
    for sig in src.signatures:
        if protocol := methods.get(sig["name"]):
            owners.setdefault(protocol, sig["declaration"]["file"])
    used.update(token.text for begin, token in zip(src.tokens, src.tokens[1:])
                if begin.text in ("expand", "instantiate") and begin.line == token.line)
    implicit = {src.offset(line, col) for line, col, expand in src.trace("templates") if expand}
    used.update(t.text for t in src.tokens if t.start in implicit)
    # A named frame comes from a slot grant, outside the type syntax table.
    frames = {src.frame_aliases.get(name, name): file for name, file in src.frame_issuers.items()}
    owners.update(frames)
    for name, file in (_role_owners(src) | frames).items():
        owner = src.files.get(Path(file))
        if not owner:
            if file in selection.routes.get(name, {}):
                owners.setdefault(name, file)
            continue
        package = manifests[owner.manifest].package
        route = selection.keys[package["identity"]]
        if owner.manifest != src.manifest:
            # Type-only dependencies may have an empty draft catalog.
            # The caller still records the original declaration site.
            module = (route + "." + owner.module_prefix).rstrip(".")
            owners.setdefault(name, file)
            selection.routes[name].setdefault(file, (module, package))
        elif owner is src:
            owners[name] = file
            if name in src.private_types:
                src.dependency_names.setdefault(name, src.private_prefix + name)
        elif src.module_prefix != owner.module_prefix:
            target = name
            if name in frames:
                target, _ = src.catalog_aliases.setdefault(name, (name, file))
            # Sibling types are qualified by module or by package for a flat export.
            src.dependency_names.setdefault(name, (owner.module_prefix or route + ".") + target)
    for name in sorted((used | exported) - src.type_aliases.keys()):
        target, origin = src.catalog_aliases.get(name, (name, owners.get(name)))
        choices = selection.routes.get(target, {})
        if not choices:
            continue
        if not origin:
            if name in local:
                continue
            if len({(m, renamed(src, p, target)) for p, (m, _) in choices.items()}) != 1:
                src.review(0, f"select the package providing {name}")
                continue
            origin = next(iter(choices))
        if origin in choices:
            member = renamed(src, origin, target)
            module, package = choices[origin]
            spelling = member if member == name else f"{member} as {name}"
            if origin not in explicit:
                selection.use(package, module)
                src.catalog_aliases.pop(name, None)
                src.dependency_names[name] = module + "." + member
                # A sibling can publish codes under the dependency's type name.
                if name in local and name in src.bindings["typeHeads"]:
                    # A selected alias already imports this type.
                    if name in src.selected_types.values():
                        continue
                    src.local_types.setdefault(name, (origin, False))
                selected[module].add(spelling)
            key = src.module_prefix + name
            if name in exported and key not in selection.published and selection.native.get(key, origin) == origin:
                public[origin if origin in explicit else module].add(spelling)
                selection.published[key] = module + "." + member
    src.dependency_imports = selected
    src.native_exports = selection.published


def qualify_imports(src, report, packages, selection):
    for row in report["tree"]["imports"]:
        target = report["modules"].get(row["alias"]["text"])
        if not target:
            unit = row["path"]["text"]
            if any(u["name"] == unit for u in selection.package["logicalModules"]):
                src.dependency_names[row["alias"]["text"] + "."] = unit + "."
                src.dependency_names[selection.package["name"] + "." + unit + "."] = unit + "."
            continue
        identity, module = target
        package = selection.keys[identity]
        provider = packages[identity]
        if Path(provider["directory"]) == src.sdk.surface_std:
            src.value_modules[row["path"]["text"]] = module
            continue
        name = module if package == "std" else package + "." + module
        selection.use(provider, name)
        src.dependency_names[row["alias"]["text"] + "."] = name + "."
        src.module_routes[row["path"]["text"]] = name


def _type_exports(src, types):
    """Keep a short name private when only its generated spelling was public."""
    from .braced import declarations
    from .templates import parameter_tokens

    for row in declarations(src.tokens):
        head = int(row[0].text == "private")
        if row[head].text not in {"type", "record", "struct", "resource", "variant"}:
            continue
        name = row[head + 1].text
        if symbol := types.pop(name, None):
            params = [t.text for t, _ in parameter_tokens([t.text for t in row], row)]
            args = "<" + ",".join(params) + ">" if params else ""
            src.replace(len(src.text), len(src.text), f"\npub type {symbol}{args} = {name}{args}\n")
            types[symbol] = symbol


def _lexical_imports(selection, sources, symbols):
    """A dotted brace import is relative to the original file graph's root."""
    loose = {p: s for p, s in sources.items() if s.braced and not s.module_prefix}
    scopes = {path: s.labels for p, s in loose.items() for path in s.labels.values() if path != p}
    if not scopes:
        return
    roots = set(selection.package["sources"])
    for path, src in loose.items():
        if path not in scopes:
            continue
        disk = src.path.relative_to(selection.directory).as_posix()
        workers = {p["sourceName"]: p["name"] for p in src.procedures if not p["private"]}
        types = {name: sym for sym, name in symbols.get(path, {}).items() if sym in src.local_exports}
        if disk in roots:
            if not types and all(name == worker for name, worker in workers.items()):
                continue
            # The first import already loaded it under generated names.
            selection.lexical_roots.add(disk)
        src.labels = scopes[path]
        buffers = {label: sources[p].text for label, p in src.labels.items() if p in sources}
        tree = src.request({"operation": "migration", "files": buffers})["tree"]
        src.module_prefix = tree["module"]["text"] + "."
        if types:
            src.dependency_names.update(types)
            _type_exports(src, types)
        src.package_members = workers | types
    for src in loose.values():
        src.lexical_imports = set()
        for row in src.request({"operation": "migration"})["tree"]["imports"]:
            key, alias = row["path"]["text"], row["alias"]["text"]
            if target := loose.get(src.labels.get(key.replace(".", "/") + ".vive")):
                src.lexical_imports.add(key)
                src.dependency_names[alias + "."] = target.private_prefix if target.module_prefix else ""
                for name, symbol in getattr(target, "package_members", {}).items():
                    src.dependency_names[alias + "." + name] = symbol


def _role_owners(src):
    """An imported input group can use types that its caller never spells."""
    types = src.bindings["syntax"].copy()
    for file, fields in src.bindings["publishedInputs"].values():
        provider = src.files.get(Path(file))
        if not provider:
            continue
        names = {term for _, ty, *_ in fields for term in re.findall(r"[\w.]+", ty)}
        syntax = provider.bindings["syntax"]
        for name in names & syntax.keys():
            types.setdefault(name, syntax[name])
    for name, target in src.type_aliases.items():
        if name in types:
            types.setdefault(target, types[name])
    owners = {name: site.rpartition(":")[0] for name, site in types.items() if isinstance(site, str)}
    return owners | dict.fromkeys(src.private_types, str(src.path))


def _file_roles(src, roles):
    from .imports import _visible

    owners = _role_owners(src)
    exports, edges = dict(src.bindings["exports"]), dict(src.bindings["reexports"])
    terms = {word for role in roles for word in re.findall(r"[\w.]+", role["type"].partition("@")[0])}
    for term in sorted(terms):
        *aliases, name = term.split(".")
        if aliases and (issuer := getattr(src, "native_exports", {}).get(term)):
            if issuer == src.dependency_names.get(name):
                yield term, name
                continue
        if not aliases and name not in src.type_aliases:
            continue
        # Follow exactly the displayed import chain. A public import
        # can expose the name without showing the final qualifier.
        provider, path = src, str(src.path)
        for alias in aliases:
            path = next((p for p, label in provider.qualifiers.items() if label == alias), "")
            provider = src.files.get(Path(path))
            if not provider:
                break
        else:
            symbol = provider.type_aliases.get(name, name)
            owner = owners.get(symbol)
            if owner and (path == owner or _visible(path, exports, edges).get(symbol) == {owner}):
                yield term, symbol


def same_roles(roles, actual, src, binders):
    """Render imported types through their owning file or package route."""
    routes = getattr(src, "dependency_names", {})
    if packages := getattr(src, "package_aliases", {}):
        # Checked signatures use the issuer's package name even when a
        # version has a different manifest key in this caller.
        def display(target):
            key, dot, member = target.partition(".")
            return packages.get(key, key) + dot + member

        routes = {name: display(target) for name, target in routes.items()}
    aliases = {name: routes.get(target, target) for name, target in src.type_aliases.items()}
    names = aliases | routes
    # One origin can appear under different aliases in the same signature.
    spellings = {term: names.get(symbol, symbol) for term, symbol in _file_roles(src, actual)
                 if term not in binders and symbol not in binders}

    # Use the issuer chosen for a type even when an independent catalog
    # has the same short name. Package-local aliases can have a file prefix.
    selected = {n: names.get(t, t) for n, t in src.selected_types.items() if n not in binders and t not in binders}
    # A native export can display the full name even in a sibling that
    # uses an abbreviation. Both spellings must denote the same issuer.
    if public := getattr(src, "native_exports", {}):
        for term in src.selected_types.values():
            if term not in binders and term in routes and public.get(src.module_prefix + term) == src.dependency_names[term]:
                spellings[term] = routes[term]
    spellings.update(selected)
    names.update(selected)
    prefix = getattr(src, "private_prefix", "")
    private = {n: key for n, key in routes.items() if key == prefix + n} | selected

    def member(match):
        name = match.group()
        if name in binders:
            return name
        prefix, dot, label = name.rpartition(".")
        return names.get(name, names.get(prefix + dot, prefix + dot) + label if dot else name)

    def qualify(role, render):
        ty = role["type"]
        if private and prefix and prefix in ty:
            # A private name includes the module when its file is still a root.
            ty = re.sub(re.escape(prefix) + r"([\w.]+)",
                        lambda m: private.get(m[1].removeprefix(src.module_prefix), m[0]), ty)
        value, marker, anchor = ty.partition("@")
        return dict(role, type=re.sub(r"[A-Za-z_][\w.]*", render, value) + marker + anchor)

    def matches(old, new):
        if old == new:
            return True
        if old["name"].startswith("%"):
            # A mask names the frame itself, optionally followed by one state.
            key = old["name"][1:]
            complete = key in src.frame_issuers or key in routes
            frame, dot, state = (key, "", "") if complete else key.rpartition(".")
            alias = src.frame_aliases.get(frame, frame)
            issuer = src.frame_issuers.get(frame)
            prefix = src.qualifiers.get(issuer)
            target = routes.get(alias) or routes.get(frame) or (prefix + "." + frame if prefix else frame)
            return dict(old, name="%" + target + dot + state) == new
        return qualify(old, member) == qualify(new, lambda m: spellings.get(m[0], m[0]))

    return len(roles) == len(actual) and all(matches(old, new) for old, new in zip(roles, actual))


def observe_project(path: Path, draft: Path, features=()):
    from .draft import Draft, _run, collect, locate_site
    from .mixed import bind

    draft = draft.resolve()
    inputs = plan(draft, path.resolve(), features)
    packages = {r["identity"]: r for r in inputs}
    roots = {key: Path(pkg["directory"]) for key, pkg in packages.items()}
    sdk = SDK(draft)
    local = [r for r in inputs if not r["bundled"]]
    reports, events = _run(draft, "observe491", "--packages", request=json.dumps(inputs, ensure_ascii=False))

    def locate(label, home=None):
        package, _, rest = label.partition("/")
        if package in roots:
            return str(roots[package] / rest)
        return str(home / label) if home else label

    def catalog_owner(routes, name, file):
        if file:
            return locate(file)
        choices = routes.get(name, ())
        if len(choices) > 1:
            # A linked worker can have the catalog's name. Only local
            # packages have reports. An SDK provider keeps its original route.
            catalogs = [p for p in choices if (src := sources.get(Path(p))) and
                        src.bindings["syntax"].get(name) == [p, name]]
            choices = catalogs or [p for p in choices if Path(p) not in sources]
        return next(iter(choices)) if len(choices) == 1 else None

    # Dotted module names have an explicit import and a distinct checked symbol.
    modules = {(Path(p["directory"]) / file).resolve(): unit["name"] + "."
               for p in inputs for unit in p["logicalModules"]
               for file in [*unit.get("core", []), *unit.get("surface", []), unit.get("interface")] if file}
    sources = {}
    manifests = {}
    for package, report in zip(local, reports, strict=True):
        manifest = Path(package["manifest"])
        catalogs = report.pop("dependencies")
        report["columns"][:0] = [entry for dep in catalogs.values() for entry in dep["columns"]]
        keys = dependency_keys(package, packages)
        aliases = {name: issuer for key, name in keys.items()
                   if name != (issuer := key.partition("@")[0])}
        routes = providers(catalogs, packages, sdk, modules, keys, sources)
        native = [{n: locate(p) for n, p in group} for group in report.pop("nativeExports")]
        manifests[manifest] = Selections(sdk, package, routes, keys, native, report.pop("nativeSelectors"))
        units = {}
        for dep in package["imports"]:
            for unit in packages[dep]["logicalModules"]:
                name = unit["name"]
                units[name] = name if name.startswith("std.") else keys[dep] + "." + name
        units.update((u["name"], u["name"]) for u in package["logicalModules"])
        sdk.record(report.pop("redirects"))
        files = report.pop("files")
        for _, decl in report["callGraph"][0]:
            decl[0] = locate(decl[0])
        report["spawn"] = list(map(locate, report["spawn"]))
        for rows in report["origins"].values():
            for row in rows:
                if row[0] is not None:
                    row[0] = locate(row[0])
        for _, (_, site) in report["arguments"]:
            site[0] = locate(site[0])
        for _, calls in report["invocations"]:
            for site, _ in calls:
                site[0] = locate(site[0])
        for name, info in files.items():
            for proc in info["procedures"]:
                proc["location"] = locate(proc["location"])
                proc["origin"] = locate(proc["origin"])
                for slot in proc["args"] + proc["locals"]:
                    if slot["at"]:
                        slot["at"] = locate(slot["at"])
                for op in proc["body"]:
                    op["location"] = locate(op["location"])
            for _, callee in info["bindings"]["callees"]:
                callee[0] = locate(callee[0])
            for origin in info["bindings"]["origins"] + info["bindings"]["localTypes"]:
                origin[1] = locate(origin[1])
            for pair in info["bindings"]["aliasCatalogs"]:
                pair[1] = catalog_owner(routes, *pair)
            for group in info["bindings"]["publishedInputs"].values():
                group[0] = locate(group[0])
            syntax = info["bindings"]["syntax"]
            for key, owner in syntax.items():
                if isinstance(owner, str):
                    syntax[key] = locate(owner)
                else:
                    owner[0] = catalog_owner(routes, key, owner[0])
            for sig in info["signatures"]:
                site = sig["declaration"]
                site["file"] = locate(site["file"])
            file = Path(name)
            src = sources[file] = Draft(file, sdk, {**report, **info})
            src.manifest = manifest
            src.frame_issuers = {name: locate(owner) for name, owner in src.frame_issuers.items()}
            src.private_prefix = f"{package['identity']}/{file.relative_to(manifest.parent)}::"
            src.features = package["features"]
            src.dependency_names = {}
            src.package_aliases = aliases
            src.module_routes = units.copy()
            src.dependency_routes = manifests[manifest].routes
            if (tree := info.get("migration")) and "api" in tree:
                api = tree.pop("api")
                # A value declaration can also appear as its generated slot
                # bridge in the frame index. Use its authored public roles.
                values = {s["name"]: s["declaration"] for s in api if s["kind"] == "function"}
                src.signatures = [s for s in src.signatures if s["kind"] != "physical"
                                  or s["declaration"] != values.get(s["name"])] + api
                tree["exports"] = package["exports"]
                qualify_imports(src, tree, packages, manifests[manifest])
            src.module_prefix = modules.get(file, "")
        members = {p: sources[Path(p)] for p in files}
        _lexical_imports(manifests[manifest], members, report["moduleSymbols"])
        # Siblings in one module share public types, including aliases of variants.
        siblings = [src for name, src in members.items() if name in src.sources]
        types = defaultdict(dict)
        for src in siblings:
            visible = types[src.module_prefix]
            visible.update((n, src.case_tags(n)) for n in src.local_exports.intersection(src.bindings["typeHeads"]))
            src.package_types = visible
        flat = [src for src in siblings if not src.module_prefix]
        published = {n for src in flat for n in src.local_exports}
        # A native export behind a different root declaration goes in header_workers.
        workers = {n: file for n, file in native[1].items() if n not in published}
        for src in flat:
            workers.update((s["name"], str(src.path)) for s in src.signatures
                           if s["scope"] == "local" and s["name"] in src.local_exports)
            src.package_workers = workers

    # Relative filenames in a mixed module refer to the active package's root.
    traces = []
    for name, site, payload in events:
        if name == "package":
            home = Path(site)
            bundled = packages[payload]["bundled"]
            continue
        if bundled:
            continue
        if name in ("fragment_use", "family_use"):
            scope = payload[0][1]
            scope[0] = locate(scope[0], home)
            scope[1][1] = locate(scope[1][1], home)
            payload[1][0] = locate(payload[1][0], home)
        if name == "frame_operands":
            scope = payload[1]
            scope[0] = locate(scope[0], home)
            for _, use in scope[1]:
                use[1] = locate(use[1], home)
        if name == "fragment_read":
            payload[2] = locate(payload[2], home)
        if name == "collection_reads" and (origin := payload[1][1]):
            origin[0] = locate(origin[0], home)
        if name == "selector_rows":
            calls, (_, (_, context)) = payload[1]
            if context:
                at, _ = context
                at[0] = locate(at[0], home)
            for call, _ in calls:
                call[0] = locate(call[0], home)
        if name in ("selector_use", "range_columns", "signature_read", "fragment_read") or name == "all_fields" and payload:
            payload[0] = locate(payload[0], home)
        site = locate_site(site, lambda label: locate(label, home))
        traces.append((name, site, payload))
    collect(sources, traces)
    for selection in manifests.values():
        bind(selection, sources)
    return manifests, sources


if __name__ == "__main__":
    try:
        print(json.dumps(list(requests(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3:]))))
    except (OSError, ValueError) as err:
        sys.exit(str(err))
