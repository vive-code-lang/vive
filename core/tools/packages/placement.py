"""Resolve manifest exports and worker placement against checked package headers."""
from collections import Counter
from dataclasses import dataclass, replace
from functools import cached_property

from . import c_abi
from .images import code_declarations, code_rows
from .manifest import EXPORT_OPTIONS, exported_member, public_names


@dataclass
class Exports:
    """Public names, physical entry points and their C ABI adapters."""
    symbols: dict[str, str]
    roots: list[dict]
    inline: set[str]
    signatures: str | None
    raw: dict[str, str]
    adapters: dict[str, list[c_abi.Entry]]
    product_aliases: dict[str, list[str]]
    provider_aliases: dict[str, dict[str, list[str]]]

    @cached_property
    def declarations(self):
        return c_abi.declarations(self.adapters)

    def public_symbols(self, units, rows, data):
        """Include companions needed by inline, prepared and bound host calls."""
        yield from self.raw
        yield from data.versions
        yield from data.owner_tables
        yield from (e["symbol"] for e in self.roots)
        yield from ("vv_link_" + e["symbol"] for e in self.roots
                    if e["headerInline"] and units[e["symbol"]]["states"])
        yield from rows
        yield from ("vv_site_" + e["symbol"] for e in self.roots if e["callSite"])
        for e in self.roots:
            if e["boundCall"] is not None:
                yield "vv_bind_" + e["symbol"]
                yield "vv_run_" + e["symbol"]

    def mark_exclusive_frames(self, workers, project):
        """Use the complete source index, even when the next plan selects a slice."""
        local = {e["name"] for e in workers.roots if e["localBodies"]}
        hosts = Counter(e["name"] for e in self.roots)
        roots = {e["name"] for e in self.roots if e["boundCall"] and not e["headerInline"] and e["valueLabels"] is None and
                 (e["localBodies"] or e["name"] in local) and hosts[e["name"]] == 1}
        if not roots:
            return
        roots.difference_update(project.callees())
        for names in workers.separate.values():
            roots.difference_update(names)
        for e in self.roots:
            if e["name"] in roots:
                e["frameOnly"] = True


@dataclass
class Workers:
    """Placement requests rebased from source locations to worker symbols."""
    roots: list[dict]
    separate: dict[str, list[str]]
    inline: set[str]
    inline_in: dict[str, set[str]]
    together: list[list[str]]

    def local_definitions(self, members, units):
        """Select per recipe, even when several hosts share one physical object."""
        if not self.inline and not self.inline_in:
            return []
        requests = []
        for name in members:
            entry = units[name]
            root = entry["root"]
            scoped = self.inline_in.get(root, ())
            if not self.inline and not scoped:
                continue
            bodies = {n for n in entry["uses"]["bodies"]
                      if n in scoped or (n != root and n in self.inline)}
            if bodies:
                requests.append((name, sorted(bodies)))
        return requests


def expand_exports(packages, images):
    """Select catalog members in the namespace that publishes the catalog."""
    root = packages[-1]
    wanted = {name.partition("::*")[0] for name in root.exports if "::*" in name}
    if not wanted:
        return root
    logical = images.header(root)["logical"]
    public = {name for name, _ in public_names(root.identity, logical, "core")}
    targets = dict(public_names(root.identity, logical, "codes"))
    if missing := wanted - targets.keys():
        raise ValueError(f"{root.path}: unknown export catalog {min(missing)!r}")
    needed = {targets[n] for n in wanted}
    catalogs = {}
    for pkg in reversed(packages):
        for decl in code_declarations(images.header(pkg)):
            symbol = decl["header"]["words"][1]
            if symbol in needed:
                catalogs[symbol] = [row[0] for row in code_rows(decl["body"])]
                needed.remove(symbol)
        if not needed:
            break
    exports, expanded = {}, {}
    for name, symbol in root.exports.items():
        family, select, suffix = name.partition("::*")
        if select:
            prefix = symbol.removesuffix(name)
            module = family[:family.rfind(".") + 1]
            names = (key + suffix for key in catalogs[targets[family]])
            batch = [(module + n, prefix + n) for n in names if not suffix or module + n in public]
            expanded[symbol] = [s for _, s in batch]
        else:
            batch = [(name, symbol)]
        for n, s in batch:
            if n in exports:
                raise ValueError(f"{root.path}: duplicate exported procedure {n!r}")
            exports[n] = s
    placement = {k: [name for s in getattr(root, k) for name in expanded.get(s, (s,))]
                 for k in EXPORT_OPTIONS}
    return replace(root, exports=exports, **placement)


def product_aliases(root, logical):
    """Expose a short name when the package publishes one nominal identity for it."""
    carriers = {symbol: target for m in logical.values()
                for symbol, target in m.get("nominalAliases", {}).items()}
    targets, declared = {}, set()
    for name, symbol in public_names(root.identity, logical, "nominals"):
        short = name.rpartition(".")[2]
        targets.setdefault(short, set()).add(carriers.get(symbol, symbol))
        if symbol not in carriers:
            declared.add(short)
    aliases = {}
    # Give applications the public declaration even when an alias sorts first.
    for name, symbols in sorted(targets.items(), key=lambda row: (row[0] not in declared, row[0])):
        if len(symbols) == 1 and name not in symbols:
            aliases.setdefault(next(iter(symbols)), []).append(name)
    return aliases


def resolve_formals(exports, headers):
    """Match public labels to positional workers for struct returns and bound calls."""
    pending = {e["name"] for e in exports if e["boundCall"] or e["valueLabels"] is not None}
    if not pending:
        return
    formals = {}
    # Resolve the last (nearest) declaration first and stop once all
    # carriers are accounted for. Most belong to the exporting package.
    for image in headers:
        for member in image["members"]:
            sig = member["signature"]
            name = sig["name"]
            if name not in pending:
                continue
            source = dict(sig["sourceSlots"])
            labels = [source.get(s["name"], s["name"]) for s in sig["args"]]
            formals[name] = labels, sig["args"]
        pending.difference_update(formals)
        if not pending:
            break
    for e in exports:
        if e["valueLabels"] is not None:
            e["valueLabels"] = formals[e["name"]][0]
        if names := e["boundCall"]:
            labels, args = formals[e["name"]]
            inputs = {label: i for i, label in enumerate(labels) if args[i]["live"]}
            if unknown := set(names) - inputs.keys():
                raise ValueError(f"{e['symbol']}: unknown reborrow input {min(unknown)!r}")
            e["boundCall"] = sorted({inputs[name] for name in names})


def worker_entry(member, *, local=True):
    return dict(name=member["signature"]["name"], symbol=member["abi"]["symbol"], host=False,
                localBodies=local, valueLabels=None, callSite=False, boundCall=None, headerInline=False)


def resolve_workers(root, images, local, inline, packages):
    """Resolve file and worker boundaries against this build's physical sources."""
    shared = {key for key in root.separate if "#" in key}
    sources = {root.identity + "/" + path: [] for path in root.separate if "#" not in path}
    units = local | shared
    scoped = {key: [n if "#" in n else key.partition("#")[0] + "#" + n for n in names]
              for key, names in root.inline_in.items()}
    grouped = {key for group in root.together for key in group}
    local_keys = units | inline | scoped.keys() | grouped
    callees = {target for names in scoped.values() for target in names}
    selectors = local_keys | callees
    if not selectors and not sources:
        return Workers([], {}, set(), {}, [])
    found = {}

    def resolve(pkg, wanted):
        for member in images.header(pkg)["members"]:
            sig = member["signature"]
            if sig["origin"] in sources:
                sources[sig["origin"]].append(sig["name"])
            if not wanted:
                continue
            path = sig["origin"].removeprefix(root.identity + "/")
            key = path + "#" + (sig["sourceName"] or sig["name"])
            if key not in wanted:
                continue
            if key in found or sig["params"] or sig["isMethod"] or sig["nativeLeaf"]:
                raise ValueError(f"{root.path}: native placement needs one concrete procedure for {key}")
            found[key] = worker_entry(member)

    resolve(root, selectors)
    # A scoped hint can name a worker in a dependency by its complete
    # origin. The root and placement boundaries still resolve locally.
    imported = callees - local_keys - found.keys()
    providers = {key.partition("/")[0] for key in imported}
    for pkg in packages:
        if pkg.identity in providers:
            resolve(pkg, imported)
    if missing := selectors - found.keys():
        key = min(missing)
        for option, keys in (("inline_in", scoped.keys() | callees), ("inline", inline), ("separate", shared), ("local", local), ("together", grouped)):
            if key in keys:
                raise ValueError(f"{root.path}: unknown native.{option} worker {key}")
    for origin, names in sources.items():
        if not names:
            raise ValueError(f"{root.path}: unknown native.separate source {origin}")
        names.sort()
    # The planner sees rebased worker symbols. The cache also needs the
    # corresponding logical name if a body moves between source files.
    for key in sorted(shared):
        worker = found[key]
        sources[worker["symbol"]] = [worker["name"]]

    def symbols(keys):
        return {found[k]["symbol"] for k in keys}

    by_root = {found[k]["symbol"]: symbols(names) for k, names in scoped.items()}
    together = [[found[k]["symbol"] for k in group] for group in root.together]
    return Workers([found[key] for key in sorted(units)], sources, symbols(inline), by_root, together)


def archive_relocations(packages, images, installed):
    """Resolve native imports against live workers before using embedded objects."""
    if not installed:
        return []

    def collect():
        missing = {n for worker in installed.values() for n in worker.calls} - installed.keys()
        roots, carried, paired = {}, {}, set()
        for pkg in packages:
            for m in images.header(pkg)["members"]:
                symbol = m["abi"]["symbol"]
                if symbol in missing or symbol in installed and not pkg.binary:
                    roots[symbol] = m
                elif symbol in installed and m["hasBody"]:
                    if symbol in pkg.archive["objects"]:
                        paired.add(symbol)
                    else:
                        carried[symbol] = m
        # Otherwise a dormant checked body can be lost when repacking an
        # opaque object, or selected only when a second export calls it.
        for symbol, m in carried.items():
            if symbol not in paired:
                roots.setdefault(symbol, m)
        return [worker_entry(m) for m in roots.values()]

    return images.store.derive("archive-relocations", packages[-1].key, "admission-graph", collect)


def split_selectors(names):
    workers = {name for name in names if "#" in name}
    return set(names) - workers, workers


def select(args, packages, images, installed, data):
    """Resolve the host and worker roots for a program, library or archive."""
    root = expand_exports(packages, images)
    entries = {args.program: "vive_program"} if args.program else root.exports
    local, local_workers = split_selectors(root.local)
    inline, inline_workers = split_selectors(root.inline)
    if args.program or args.action == "pack":
        local_workers.clear()
    workers = resolve_workers(root, images, local_workers, inline_workers, packages)
    if args.profile != "release":
        workers.inline.clear()
        workers.inline_in.clear()
    if args.program or args.action in ("pack", "loops") or args.profile != "release":
        workers.together.clear()

    public = set(root.exports.values())
    value_roots = set(root.value_roots)
    call_sites = set(root.call_sites)
    bound_calls = {symbol: [] for symbol in root.bound_calls}
    for option, symbols in (("inline", inline), ("local", local), ("value_roots", value_roots), ("call_sites", call_sites),
                            ("bound_calls", set(bound_calls)), ("reborrow", set(root.reborrow))):
        if unknown := symbols - public:
            raise ValueError(f"{root.path}: unknown native.{option} export {min(unknown)}")
    bound_calls.update(root.reborrow)
    exports = [{"name": exported_member(root, images.header(root), name), "symbol": symbol, "host": True,
                "valueLabels": [] if not args.program and symbol in value_roots else None,
                "callSite": not args.program and symbol in call_sites,
                "boundCall": None if args.program else bound_calls.get(symbol),
                "headerInline": not args.program and symbol in inline,
                "localBodies": not args.program and symbol in local}
               for name, symbol in sorted(entries.items())]
    if args.action == "pack":
        exports = [worker_entry(m, local=False) for m in images.header(root)["members"]
                   if not m["signature"]["isPrivate"] and not m["signature"]["params"] and not m["signature"]["isMethod"]]
    for entry in archive_relocations(packages, images, installed):
        # Repacking a module of reexports may have no local call roots.
        if args.action == "pack" and entry["symbol"] in installed:
            exports.append(dict(entry, localBodies=False))
        else:
            workers.roots.append(entry)
    resolve_formals(exports, (images.header(p) for p in reversed(packages)))
    if not exports and not data.versions and args.action != "pack":
        raise ValueError(f"{root.path} needs [exports] mapping Core procedures to public C symbols")
    symbols = {e["symbol"] for e in exports}
    if len(symbols) != len(exports):
        raise ValueError("duplicate host export symbol")
    if overlap := data.versions.keys() & symbols:
        raise ValueError(f"data and procedure share the symbol {min(overlap)!r}")
    library = not args.program and args.action in ("build", "emit")
    table = root.signatures if library else None
    if table and (table in data.versions or table in public):
        raise ValueError(f"native.signatures needs a distinct symbol, got {table!r}")
    raw = root.c_abi if library else {}
    adapters = c_abi.entries(raw, entries.values(), {*data.versions, table})
    names = product_aliases(root, images.header(root)["logical"])
    owners = {origin.partition("/")[0] for origin in root.headers}
    providers = {p.identity: product_aliases(p, images.header(p)["logical"])
                 for p in packages[:-1] if p.identity in owners}
    return Exports(entries, exports, inline, table, raw, adapters, names, providers), workers
