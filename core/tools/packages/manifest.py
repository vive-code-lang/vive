"""Resolve local packages, explicit feature choices and provider bindings."""
from dataclasses import dataclass, field
from functools import cache, cached_property
import json
import os
import re
from pathlib import Path
import subprocess
import tomllib

SDK_ROOT = Path(__file__).resolve().parents[2]
STDLIB = SDK_ROOT / "std" / "vive.toml"
# A declaration's origin is one package component followed by its resolved file.
IDENTITY_ESCAPES = str.maketrans({"%": "%25", "@": "%40", "/": "%2F", "\\": "%5C"})

# Package rows refer to other declarations by name, so the serialized data is acyclic.
encode = json.JSONEncoder(sort_keys=True, separators=(",", ":"), ensure_ascii=False, check_circular=False).encode


def manifest_path(path):
    return path / "vive.toml" if path.is_dir() else path


@cache
def compiler_release():
    # min_compiler compares numeric compiler releases, not Python distributions.
    installed = SDK_ROOT / "compiler-release"
    if installed.is_file():
        return installed.read_text().strip()
    return tomllib.loads((SDK_ROOT / "lakefile.toml").read_text())["version"]


def check_language(path, package):
    if "language" not in package:
        raise ValueError(f'{path}: missing package.language. Migrate draft sources before setting language = "1".')
    if package["language"] != "1":
        raise ValueError(f'{path}: unsupported package.language {package["language"]!r}. This compiler reads "1".')
    if "min_compiler" in package:
        minimum = package["min_compiler"]
        if not isinstance(minimum, str) or not re.fullmatch(r"1\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)", minimum):
            raise ValueError(f'{path}: package.min_compiler must name a 1.x release, for example "1.0.0".')
        release = compiler_release()
        if tuple(map(int, minimum.split("."))) > tuple(map(int, release.split("."))):
            raise ValueError(f"{path} requires Vive {minimum} or later, found {release}.")


def public_names(identity, logical, field):
    """Pair each public spelling with its defining symbol, including reexports."""
    for m in logical.values():
        if m["package"] == identity:
            prefix = m["module"] + "." if m["module"] else ""
            for label, symbol in m[field].items():
                yield prefix + label.removeprefix(".."), symbol


def selected_member(pkg, image, name, *, bodies=None):
    logical = image.get("logical", {})
    module, _, label = name.rpartition(".")
    column = None
    if bodies and module:
        unit, _, table = module.rpartition(".")
        owner = logical.get(pkg.identity + "/" + unit)
        if owner and (parent := owner["tables"].get(table)):
            symbol = parent + "." + label
            if symbol in bodies.calls and symbol not in bodies.private:
                column = symbol, owner
    if api := logical.get(pkg.identity + "/" + module):
        for field in ("core", "tables"):
            if label in api[field]:
                symbol = api[field][label]
                if column and symbol != column[0]:
                    raise ValueError(f"{pkg.path}: ambiguous --body {name}. Rename the table or module member.")
                return symbol, api
    if column:
        return column
    raise ValueError(f"{pkg.path}: unknown or private export {name}")


def exported_member(pkg, image, name):
    return selected_member(pkg, image, name)[0]


def provider_headers(native):
    headers = native.get("headers", {})
    if not isinstance(headers, dict):
        raise ValueError("native.headers maps provider origins to relative include names")
    for origin, name in headers.items():
        if (not isinstance(name, str) or not re.fullmatch(r"[a-zA-Z0-9._+/-]+", name)
                or name.startswith("/") or ".." in name.split("/")):
            raise ValueError(f"{origin}: expected a relative native header name")
    return headers


def selection_table(native, option, keys, values):
    inputs = native.get(option, {})
    if not isinstance(inputs, dict):
        raise ValueError(f"native.{option} maps {keys} to lists of {values}")
    for symbol, names in inputs.items():
        if not isinstance(names, list) or not all(isinstance(name, str) for name in names):
            raise ValueError(f"native.{option}.{symbol} must be a list of {values}")
    return inputs


def name_list(entries):
    """Split a whitespace-delimited name list while preserving array entries verbatim."""
    return entries.split() if isinstance(entries, str) else entries


def source_files(entries):
    """Arrays contain literal paths. A name in a string can omit the .vive suffix."""
    if not isinstance(entries, str):
        return list(entries)
    return [s if Path(s).suffix else s + ".vive" for s in entries.split()]


def grant_origins(trust):
    """Keep one exact origin per grant, independent of manifest grouping and order."""
    if isinstance(trust, dict):
        grants = []
        for provider, files in trust.items():
            if provider.count("@") != 1 or "/" in provider:
                raise ValueError(f"{provider!r}: native.trust expects a versioned package identity")
            if not isinstance(files, str) and not (isinstance(files, list) and all(isinstance(f, str) for f in files)):
                raise ValueError(f"{provider!r}: native.trust expects a source list")
            grants.extend(provider + "/" + path for path in source_files(files))
    else:
        if not isinstance(trust, list) or not all(isinstance(g, str) for g in trust):
            raise ValueError("native.trust expects an array of origins or a table of source lists")
        grants = trust
    return sorted(set(grants))


def worker_selectors(entries):
    """Expand worker lists after #. Keep paths and public C symbols literal."""
    for entry in entries:
        source, sep, tail = entry.rpartition("#")
        if sep and (names := tail.split()):
            for name in names:
                yield f"{source}#{name}"
        else:
            yield entry


def worker_groups(path, entries):
    if not isinstance(entries, list) or not all(isinstance(e, str) for e in entries):
        raise ValueError(f"{path}: native.together expects an array of source worker groups")
    groups, used = [], set()
    for entry in entries:
        group = list(worker_selectors([entry]))
        if len(group) < 2:
            raise ValueError(f"{path}: native.together expects file#first second")
        for worker in group:
            if worker in used:
                raise ValueError(f"{path}: repeated native.together worker {worker}")
            used.add(worker)
        groups.append(group)
    return groups


EXPORT_OPTIONS = ("inline", "local", "value_roots", "call_sites", "bound_calls")


def export_groups(path, entries, native):
    """Expand named procedures and aliases into the ordinary public symbol plan."""
    placement = {k: list(native.get(k, [])) for k in EXPORT_OPTIONS}
    if isinstance(entries, dict):
        if any("::*" in n for n in entries):
            raise ValueError(f"{path}: catalog selectors belong in [[exports]].procedures")
        return entries, placement
    if not isinstance(entries, list):
        raise ValueError(f"{path}: expected [exports] or [[exports]]")
    exports = {}
    for i, group in enumerate(entries, 1):
        where = f"{path}: [[exports]] group {i}"
        if not isinstance(group, dict):
            raise ValueError(f"{where} must be a table")
        if unknown := group.keys() - {"prefix", "procedures", "aliases"} - placement.keys():
            raise ValueError(f"{where}: unknown option {min(unknown)!r}")
        prefix = group.get("prefix", "vive_")
        names = name_list(group.get("procedures", []))
        aliases = group.get("aliases", {})
        if not isinstance(prefix, str):
            raise ValueError(f"{where}: prefix must be a string")
        if not isinstance(names, list) or not all(isinstance(n, str) for n in names):
            raise ValueError(f"{where}: procedures must be an array of names or a whitespace-separated string")
        if not isinstance(aliases, dict) or not all(isinstance(s, str) for s in aliases.values()):
            raise ValueError(f"{where}: aliases must map procedures to C symbols")
        if any("::*" in n for n in aliases):
            raise ValueError(f"{where}: put catalog selectors in procedures")
        if not names and not aliases:
            raise ValueError(f"{where}: specify procedures or aliases")
        batch = [(name, prefix + (name if "::*" in name else name.rpartition(".")[2])) for name in names]
        batch.extend(aliases.items())
        for name, symbol in batch:
            if name in exports:
                raise ValueError(f"{where}: duplicate exported procedure {name!r}")
            exports[name] = symbol
        for key, symbols in placement.items():
            if not isinstance(group.get(key, False), bool):
                raise ValueError(f"{where}: {key} must be a boolean")
            if group.get(key):
                symbols.extend(symbol for _, symbol in batch)
    return exports, placement


def data_symbol(symbol):
    if not isinstance(symbol, str) or not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", symbol) or symbol.startswith("vv_"):
        raise ValueError(f"{symbol!r} is not a public data symbol")
    return symbol


def data_exports(declarations):
    if not isinstance(declarations, dict):
        raise ValueError("[data] maps native symbols to byte initializers")
    for symbol, row in declarations.items():
        data_symbol(symbol)
        if not isinstance(row, dict) or set(row) != {"size", "init"} or not isinstance(row["init"], str):
            raise ValueError(f"data.{symbol} needs a byte size and an init procedure")
        if type(row["size"]) is not int or row["size"] <= 0:
            raise ValueError(f"data.{symbol} needs a positive byte size")
    return declarations


@dataclass
class Package:
    path: Path
    manifest_inputs: set[Path]
    name: str
    version: str
    features: tuple
    sources: list
    providers: dict
    dependencies: list
    exports: dict
    trusted: list
    archive: dict | None = None
    modules: list = field(default_factory=list)
    binaries: dict = field(default_factory=dict)
    tests: dict = field(default_factory=dict)
    contract: str | None = None
    value_roots: list = field(default_factory=list)
    call_sites: list = field(default_factory=list)
    bound_calls: list = field(default_factory=list)
    reborrow: dict = field(default_factory=dict)
    inline: list = field(default_factory=list)
    inline_in: dict = field(default_factory=dict)
    local: list = field(default_factory=list)
    separate: list = field(default_factory=list)
    together: list = field(default_factory=list)
    headers: dict = field(default_factory=dict)
    split_headers: bool = False
    source_members: list = field(default_factory=list)
    data: dict = field(default_factory=dict)
    signatures: str | None = None
    c_abi: dict = field(default_factory=dict)
    dependency_names: dict = field(default_factory=dict)

    @property
    def binary(self):
        return self.archive is not None

    @property
    def sdk_manifest(self):
        """Keep the installed path for locks and emitted provider headers."""
        if STDLIB in self.manifest_inputs:
            return STDLIB
        home = SDK_ROOT / "packages"
        for path in self.manifest_inputs:
            if path.parent.parent == home and path.parent.name == self.name:
                return path
        return self.path if self.path.is_relative_to(home) else None

    def source_request(self):
        return dict(identity=self.identity, directory=str(self.path.parent), sources=self.sources,
                    dependencyNames=sorted(self.dependency_names.items()), contract=self.contract,
                    logicalModules=self.modules, providers=sorted(self.providers.items()),
                    dataSymbols=self.data_symbols)

    @property
    def data_symbols(self):
        return sorted([n, row["size"]] for p in (self, *self.dependencies) for n, row in p.data.items())

    @cached_property
    def identity(self):
        return "@".join(str(s).translate(IDENTITY_ESCAPES) for s in (self.name, self.version))

    @cached_property
    def key(self):
        # Resolution admits one path per identity. Physical inputs belong to
        # admission so a moved package can still compare frames and recipes.
        return encode([self.identity, self.features, self.providers, self.binary])


def standard_module(name):
    """The same dotted module name selects the same source in every installation."""
    parts = name.split(".")
    source = "/".join(parts) + ".vive"
    if not all(part.isidentifier() for part in parts) or not (STDLIB.parent / source).is_file():
        raise ValueError(f"unknown standard module {name!r}")
    return dict(name=name, sources=[source])


def source_selection(path, data, choices):
    """Select the root's sources without opening any dependency."""
    modules = [dict(m, sources=source_files(m["sources"])) for m in data.get("module", [])]
    sources = source_files(data["package"].get("sources", [] if modules else ["lib.vive"]))
    providers = dict(data.get("providers", {}))
    if choices:
        seen = set(sources)
        for feature in choices:
            if feature not in data.get("features", {}):
                raise ValueError(f"{path} has no feature {feature!r}")
            configuration = data["features"][feature]
            selected = source_files(configuration.get("sources", ()))
            sources.extend(file for file in selected if file not in seen)
            seen.update(selected)
            providers.update(configuration.get("providers", {}))
    return modules, sources, providers


def dependency_path(directory, name, item):
    if name == "std":
        return STDLIB
    if "sdk" in item:
        if item["sdk"] is not True or {"modules", "path", "artifact"} & item.keys():
            raise ValueError(f"{name}: sdk = true selects the dependency location")
        package = item.get("package", name)
        if not isinstance(package, str) or Path(package).name != package or package in ("", ".", ".."):
            raise ValueError(f"expected an SDK package name, found {package!r}")
        return SDK_ROOT / "packages" / package
    return directory / (item.get("artifact") or item["path"])


def resolve(root, requested, *, manifests=None):
    """Read proposed manifests, if supplied, using the original dependency locations."""
    ordered, by_path, identities = [], {}, {}
    active = set()
    standard = set()

    def load(path, features):
        manifest = manifest_path(path).absolute()
        path = manifest.resolve(strict=True)
        if path in active:
            raise ValueError("package dependency cycle through " + str(path))
        binary = path.suffix == ".vpkg"
        if binary:
            from .distribution import metadata

            info = by_path[path].archive if path in by_path else metadata(path)
            if features and sorted(features) != sorted(info["features"]):
                raise ValueError(f"{path} was built with features {info['features']}")
            features = info["features"]
            data = {"package": {"name": info["name"], "version": info["version"], "sources": []}}
        choices = tuple(sorted(set(features)))
        if path in by_path:
            previous = by_path[path]
            if previous.features != choices:
                raise ValueError(f"{path} selected with conflicting features {previous.features} and {choices}")
            previous.manifest_inputs.add(manifest)
            return previous, None
        if not binary:
            source = manifests.get(path, path) if manifests else path
            data = tomllib.loads(source.read_text())
            check_language(path, data["package"])
        decl = data["package"]
        modules, sources, providers = source_selection(path, data, () if binary else choices)
        native = data.get("native", {})
        for key in ("inline", "local", "separate"):
            if key in native:
                native[key] = list(worker_selectors(native[key]))
        members = native.get("members", "qualified")
        if members not in ("source", "qualified"):
            raise ValueError(f"{path}: native.members expects source or qualified")
        exports, placement = export_groups(path, data.get("exports", {}), native)
        pkg = Package(path, {path, manifest}, decl["name"], decl["version"], choices, sources, providers, [],
                      exports, grant_origins(native.get("trust", [])), archive=info if binary else None,
                      modules=modules, binaries=data.get("bin", {}), tests=data.get("test", {}),
                      contract=decl.get("contract"),
                      **placement, reborrow=selection_table(native, "reborrow", "export symbols", "input names"),
                      inline_in=selection_table(native, "inline_in", "source procedures", "worker names"),
                      separate=native.get("separate", []),
                      together=worker_groups(path, native.get("together", [])),
                      headers=provider_headers(native),
                      split_headers=native.get("split_headers", False),
                      source_members=info.get("sourceMembers", []) if binary else [],
                      c_abi=native.get("c_abi", {}),
                      signatures=data_symbol(native["signatures"]) if "signatures" in native else None,
                      data=data_exports((info if binary else data).get("data", {})))
        if members == "source":
            pkg.source_members = [pkg.identity]
        active.add(path)
        return pkg, iter(sorted(data.get("dependencies", {}).items()))

    first, edges = load(root, requested)
    stack = [(first, edges, None)]
    while stack:
        pkg, edges, incoming = stack[-1]
        child = next(edges, None) if edges is not None else None
        if child is not None:
            name, item = child
            item = {"path": item} if isinstance(item, str) else item
            path = dependency_path(pkg.path.parent, name, item)
            dep, more = load(path, item.get("features", []))
            stack.append((dep, more, (name, item)))
            continue
        stack.pop()
        if edges is not None:
            active.remove(pkg.path)
            if pkg.identity in identities:
                raise ValueError(f"{pkg.identity} resolves to both {identities[pkg.identity]} and {pkg.path}")
            identities[pkg.identity] = pkg.path
            by_path[pkg.path] = pkg
            ordered.append(pkg)
        if incoming is not None:
            parent = stack[-1][0]
            name, item = incoming
            expected = item.get("package", name)
            if pkg.name != expected or ("version" in item and pkg.version != item["version"]):
                raise ValueError(f"{parent.path} expects {expected} {item.get('version', '')}, found {pkg.identity}")
            if "revision" in item and revision(pkg) != item["revision"]:
                raise ValueError(f"{pkg.identity} does not match the pinned Git revision {item['revision']}")
            parent.dependencies.append(pkg)
            if name == "std":
                std = pkg
                for module in name_list(item["modules"]):
                    standard.add(module)
                    parent.dependency_names["std." + module] = pkg.identity + "/" + module
            else:
                parent.dependency_names[name] = pkg.identity
    if standard:
        std.features = tuple(sorted(standard))
        std.modules = [standard_module(n) for n in std.features]
    return ordered


def closure(pkg):
    seen, deps = set(), []
    pending = [(d, False) for d in reversed(pkg.dependencies)]
    while pending:
        node, leaving = pending.pop()
        if leaving:
            deps.append(node)
        elif node.key not in seen:
            seen.add(node.key)
            pending.append((node, True))
            pending.extend((child, False) for child in reversed(node.dependencies))
    return deps


def revision(pkg):
    if pkg.binary:
        return pkg.archive["revision"]
    installed_revision = SDK_ROOT / "revision"
    if pkg.sdk_manifest and installed_revision.is_file():
        return installed_revision.read_text().strip()
    result = subprocess.run(["git", "-C", str(pkg.path.parent), "rev-parse", "--verify", "HEAD"],
                            text=True, capture_output=True)
    return result.stdout.strip() if result.returncode == 0 else None


def lock(packages):
    root = packages[-1].path.parent
    rows = []
    for pkg in packages:
        location = {"sdk": True} if pkg.sdk_manifest else {"path": os.path.relpath(pkg.path, root)}
        rows.append(dict(package=pkg.identity, **location,
                         revision=revision(pkg),
                         features=pkg.features, providers=pkg.providers,
                         dependencies=[d.identity for d in pkg.dependencies]))
    return json.loads(encode(rows))
